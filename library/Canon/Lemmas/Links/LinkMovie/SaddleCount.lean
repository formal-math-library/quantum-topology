import Canon.Lemmas.Diagram.BranchMatch
import Canon.Published.LinkMovie.PlaneMovie

/-!
# A saddle changes the number of curves by one

Let the plane diagrams `D` and `D'` differ by a saddle in a disc.  Outside the disc they have the
same branches, so a curve of `D` that does not meet the disc is a curve of `D'`.  A curve of `D`
that leaves the disc comes back to it along a common arc of the two diagrams.  If the two arcs of
`D` in the disc lie on different curves, it comes back where the arc it has left begins, and then
the two arcs of `D'` lie on the same curve; if they lie on the same curve, it comes back where the
other arc begins, and the two arcs of `D'` lie on different curves.  So `D` has one curve more or
one curve less than `D'` (`Published.LinkMovie.eq_add_one_or_eq_add_one_of_isSaddleIn`).
-/

open Diagram Diagram.PlaneDiagram Metric Set

namespace Published.LinkMovie

variable {n m : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {D : PlaneDiagram n}
  {D' : PlaneDiagram m}

/-- Outside the disc every branch of the first diagram is a branch of the second. -/
theorem exists_sameBranch_of_runsAlongOutside (h : RunsAlongOutside c r D D') {i : Fin n} {s : ℝ}
    (hs : D i s ∉ ball c r) : ∃ j t, D.SameBranch D' i s j t := by
  obtain ⟨j, t, h1, h2, -⟩ := h i s hs
  obtain ⟨k, hk, h3⟩ :=
    (exists_pos_left_iff_sameRay (D.deriv_ne_zero i s) (D'.deriv_ne_zero j t)).2 h2.symm
  exact ⟨j, t, h1, k, hk, h3.symm⟩

/-- A branch of `D` is at most one branch of `D'`. -/
theorem sameParam_of_sameBranch {i : Fin n} {s : ℝ} {j j' : Fin m} {t t' : ℝ}
    (h : D.SameBranch D' i s j t) (h' : D.SameBranch D' i s j' t') : SameParam j j' t t' := by
  obtain ⟨h1, k, hk, h2⟩ := h
  obtain ⟨h1', k', hk', h2'⟩ := h'
  refine D'.sameParam_of_deriv_eq_smul (h1.trans h1'.symm) (div_pos hk hk') ?_
  rw [h2, h2', smul_smul, div_mul_cancel₀ _ hk'.ne']

/-- A curve of `D` that does not meet the open disc is run through by a curve of `D'`: every branch
of the latter is a branch of the former. -/
theorem exists_forall_exists_sameBranch (h : RunsAlongOutside c r D D') {i : Fin n}
    (hi : ∀ s, D i s ∉ ball c r) : ∃ j, ∀ t, ∃ s, D.SameBranch D' i s j t := by
  have hpi := Real.two_pi_pos
  obtain ⟨j, t₀, h0⟩ := exists_sameBranch_of_runsAlongOutside h (hi 0)
  obtain ⟨ψ, -, hψc, hψm, hψ⟩ := exists_strictMonoOn_sameBranch D D' hpi.le
    (fun s _ => exists_sameBranch_of_runsAlongOutside h (hi s)) h0
  rw [zero_add] at hψc hψm hψ
  have h1 := hψ _ (left_mem_Icc.2 hpi.le)
  have h2 := hψ _ (right_mem_Icc.2 hpi.le)
  rw [sameBranch_iff_unitBranch_eq, ← zero_add (2 * Real.pi), D.periodic_unitBranch,
    ← sameBranch_iff_unitBranch_eq, zero_add] at h2
  -- after one turn along the curve of `D` at least one turn along the curve of `D'` is done
  obtain ⟨-, k, hk⟩ := sameParam_of_sameBranch h2 h1
  have hlt := hψm (left_mem_Icc.2 hpi.le) (right_mem_Icc.2 hpi.le) hpi
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℝ) < k := pos_of_mul_pos_left (hk ▸ sub_pos.2 hlt) hpi.le
    exact_mod_cast this
  refine ⟨j, fun t => ?_⟩
  obtain ⟨l, ⟨hl1, hl2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico hpi t (ψ 0)
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hpi.le hψc ⟨hl1, by nlinarith⟩
  have h3 := hψ s hs
  rw [sameBranch_iff_unitBranch_eq, hst, (D'.periodic_unitBranch j).zsmul,
    ← sameBranch_iff_unitBranch_eq] at h3
  exact ⟨s, h3⟩

/-- Outside the open disc let `D` run along `D'`.  If `s` contains all curves of `D` that meet the
closed disc and all curves of `D'` in `t` meet it, then `D'` has at least as many curves outside `t`
as `D` has outside `s`. -/
theorem add_card_le_add_card (h : RunsAlongOutside c r D D') {s : Finset (Fin n)}
    {t : Finset (Fin m)} (hs : ∀ i ∉ s, ∀ u, D i u ∉ closedBall c r)
    (ht : ∀ j ∈ t, ∃ u, D' j u ∈ closedBall c r) : n + t.card ≤ m + s.card := by
  choose f hf using fun i : {i // i ∉ s} => exists_forall_exists_sameBranch h
    fun u hu => hs i.1 i.2 u (ball_subset_closedBall hu)
  have hft : ∀ i, f i ∉ t := by
    intro i hi
    obtain ⟨u, hu⟩ := ht _ hi
    obtain ⟨v, hv⟩ := hf i u
    exact hs i.1 i.2 v (hv.1 ▸ hu)
  have hinj : Function.Injective fun i => (⟨f i, hft i⟩ : {j // j ∉ t}) := by
    intro i i' hii
    have hff : f i = f i' := congrArg Subtype.val hii
    obtain ⟨v, hv⟩ := hf i 0
    obtain ⟨v', hv'⟩ := hf i' 0
    rw [← hff] at hv'
    exact Subtype.ext (sameParam_of_sameBranch hv.symm hv'.symm).1
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at hcard
  have h1 := card_finset_fin_le s
  have h2 := card_finset_fin_le t
  omega

/-- Two disjoint arcs of one circle follow each other. -/
theorem exists_lt_of_meetsInTwoArcs {i : Fin n} {a₁ b₁ a₂ b₂ : ℝ}
    (h : D.MeetsInTwoArcs c r i i a₁ b₁ a₂ b₂) :
    ∃ k : ℤ, b₁ < a₂ + k * (2 * Real.pi) ∧ b₂ + k * (2 * Real.pi) < a₁ + 2 * Real.pi := by
  obtain ⟨h1, -, h2, -, h3, -⟩ := h
  obtain ⟨k, ⟨hk1, hk2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos a₂ a₁
  rw [zsmul_eq_mul] at hk1 hk2
  refine ⟨k, lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
  · exact h3 i a₂ ⟨rfl, k, hk1, hle⟩ ⟨rfl, 0, by simpa using h2.le⟩
  · refine h3 i a₁ ⟨rfl, 0, by simpa using h1.le⟩ ⟨rfl, 1 - k, ?_, ?_⟩ <;> push_cast <;> linarith

/-- If one translate of `s` lies in the arc complementary to `(x, y)`, no translate lies in
`(x, y)`. -/
theorem add_mul_notMem_Ioo {x y s : ℝ} {k : ℤ}
    (hs : s + k * (2 * Real.pi) ∈ Icc (y - 2 * Real.pi) x) (l : ℤ) :
    s + l * (2 * Real.pi) ∉ Ioo x y := by
  have hpi := Real.two_pi_pos
  rintro ⟨h1, h2⟩
  rcases le_or_gt l k with hl | hl
  · have hl' : (l : ℝ) ≤ k := by exact_mod_cast hl
    nlinarith [hs.2]
  · have hl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hl
    nlinarith [hs.1]

/-- A curve that leaves the disc at the end of the first arc comes back to it at the start of the
first arc, if the two arcs lie on different curves, and at the start of the second arc, if they lie
on the same curve. -/
theorem exists_return_of_meetsInTwoArcs {i₁ i₂ : Fin n} {a₁ b₁ a₂ b₂ : ℝ}
    (h : D.MeetsInTwoArcs c r i₁ i₂ a₁ b₁ a₂ b₂) :
    ∃ e > b₁, (∀ s ∈ Icc b₁ e, D i₁ s ∉ ball c r) ∧
      (i₁ ≠ i₂ ∧ D i₁ e = D i₁ a₁ ∨ i₁ = i₂ ∧ D i₁ e = D i₂ a₂) := by
  by_cases hi : i₁ = i₂
  · subst hi
    obtain ⟨k, hk1, hk2⟩ := exists_lt_of_meetsInTwoArcs h
    obtain ⟨h1, -, h2, -, -, -, h3⟩ := h
    refine ⟨_, hk1, fun s hs hmem => ?_, Or.inr ⟨rfl, ?_⟩⟩
    · rcases (h3 i₁ s).1 hmem with ⟨-, l, hl⟩ | ⟨-, l, hl⟩
      · refine add_mul_notMem_Ioo (k := -1) ⟨?_, ?_⟩ l hl <;> push_cast <;> linarith [hs.1, hs.2]
      · refine add_mul_notMem_Ioo (k := -k) ⟨?_, ?_⟩ l hl <;> push_cast <;> linarith [hs.1, hs.2]
    · rw [← zsmul_eq_mul, (D.periodic i₁).zsmul]
  · obtain ⟨-, h1, -, -, -, -, h3⟩ := h
    refine ⟨a₁ + 2 * Real.pi, h1, fun s hs hmem => ?_, Or.inl ⟨hi, D.periodic i₁ a₁⟩⟩
    rcases (h3 i₁ s).1 hmem with ⟨-, l, hl⟩ | ⟨h4, -⟩
    · refine add_mul_notMem_Ioo (k := -1) ⟨?_, ?_⟩ l hl <;> push_cast <;> linarith [hs.1, hs.2]
    · exact hi h4

/-- A curve with both arcs in the disc passes through the disc between the end of the second arc
and the next start of the second arc. -/
theorem exists_mem_ball_of_meetsInTwoArcs {i : Fin n} {a₁ b₁ a₂ b₂ x y : ℝ}
    (h : D.MeetsInTwoArcs c r i i a₁ b₁ a₂ b₂) (hx : SameParam i i x b₂) (hy : SameParam i i y a₂)
    (hxy : x < y) : ∃ s ∈ Icc x y, D i s ∈ ball c r := by
  have hpi := Real.two_pi_pos
  obtain ⟨k, hk1, hk2⟩ := exists_lt_of_meetsInTwoArcs h
  obtain ⟨h1, -, h2, -, -, -, h3⟩ := h
  obtain ⟨-, l, hl⟩ := hx
  obtain ⟨-, l', hl'⟩ := hy
  have hlt : (l : ℝ) + 1 ≤ l' := by
    have : (l : ℝ) < l' := by nlinarith
    exact_mod_cast this
  refine ⟨(a₁ + b₁) / 2 + (l + 1 - k : ℤ) * (2 * Real.pi), ⟨?_, ?_⟩,
    (h3 i _).2 (Or.inl ⟨rfl, -(l + 1 - k), ?_, ?_⟩)⟩ <;> push_cast <;> nlinarith

/-- If two diagrams differ by a saddle, the arcs in the disc lie on the same curve of the first
diagram exactly if they lie on different curves of the second. -/
theorem eq_iff_ne_of_meetsInTwoArcs {i₁ i₂ : Fin n} {a₁ b₁ a₂ b₂ : ℝ} {j₁ j₂ : Fin m}
    {s₁ t₁ s₂ t₂ : ℝ} (hcr : Disjoint D'.crossings (closedBall c r))
    (hD : D.MeetsInTwoArcs c r i₁ i₂ a₁ b₁ a₂ b₂) (hD' : D'.MeetsInTwoArcs c r j₁ j₂ s₁ t₁ s₂ t₂)
    (h₁ : D' j₁ s₁ = D i₁ a₁) (h₂ : D' j₂ s₂ = D i₂ a₂) (h₃ : D' j₂ t₂ = D i₁ b₁)
    (h : RunsAlongOutside c r D D') : i₁ = i₂ ↔ j₁ ≠ j₂ := by
  -- a point of the disc is passed only once
  have hone : ∀ {j j' : Fin m} {s t : ℝ}, D' j s = D' j' t → D' j' t ∈ closedBall c r →
      SameParam j j' s t := fun h hb => by
    by_contra hne
    exact disjoint_left.1 hcr ⟨_, _, _, _, h, rfl, hne⟩ hb
  have hmem := hD'.2.2.2.2.2.1
  obtain ⟨e, he, hout, hret⟩ := exists_return_of_meetsInTwoArcs hD
  have hbr : ∀ s ∈ Icc b₁ e, ∃ j t, D.SameBranch D' i₁ s j t := fun s hs =>
    exists_sameBranch_of_runsAlongOutside h (hout s hs)
  obtain ⟨j, t, h0⟩ := hbr b₁ (left_mem_Icc.2 he.le)
  -- the arc of the first curve of `D` from `b₁` to `e` is an arc of the curve `j₂` of `D'`
  obtain ⟨ψ, rfl, hψc, hψm, hψ⟩ := exists_strictMonoOn_sameBranch D D' (sub_nonneg.2 he.le)
    (by rwa [add_sub_cancel]) h0
  rw [add_sub_cancel] at hψc hψm hψ
  have ht := hone (h0.1.trans h₃.symm) ((hmem _ _).2 (Or.inr ⟨rfl, 0, by simpa using hD'.2.2.1.le⟩))
  obtain rfl := ht.1
  have he' := (hψ e (right_mem_Icc.2 he.le)).1
  rcases hret with ⟨hi, h4⟩ | ⟨hi, h4⟩
  · refine iff_of_false hi (not_not.2 (hone (he'.trans (h4.trans h₁.symm)) ?_).1.symm)
    exact (hmem _ _).2 (Or.inl ⟨rfl, 0, by simpa using hD'.1.le⟩)
  · refine iff_of_true hi ?_
    rintro rfl
    have hs := hone (he'.trans (h4.trans h₂.symm))
      ((hmem _ _).2 (Or.inr ⟨rfl, 0, by simpa using hD'.2.2.1.le⟩))
    obtain ⟨x, hx, hxb⟩ := exists_mem_ball_of_meetsInTwoArcs hD' ht hs
      (hψm (left_mem_Icc.2 he.le) (right_mem_Icc.2 he.le) he)
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc he.le hψc hx
    exact hout u hu ((hψ u hu).1 ▸ hxb)

/-- **A saddle changes the number of curves by one**: it joins two curves or cuts one into two. -/
theorem eq_add_one_or_eq_add_one_of_isSaddleIn (h : IsSaddleIn c r D D') :
    n = m + 1 ∨ m = n + 1 := by
  obtain ⟨h1, ⟨i₁, i₂, a₁, b₁, a₂, b₂, j₁, j₂, s₁, t₁, s₂, t₂, hD, hD', h2, -, h3, h4⟩, h5⟩ := h
  have hiff := eq_iff_ne_of_meetsInTwoArcs (h1.mono_left subset_union_right) hD hD' h2 h3 h4 h5.1
  have hout : ∀ {k : ℕ} {E : PlaneDiagram k} {i i' : Fin k} {a b a' b' : ℝ},
      E.MeetsInTwoArcs c r i i' a b a' b' →
        (∀ l ∉ ({i, i'} : Finset (Fin k)), ∀ u, E l u ∉ closedBall c r) ∧
          ∀ l ∈ ({i, i'} : Finset (Fin k)), ∃ u, E l u ∈ closedBall c r := by
    rintro k E i i' a b a' b' ⟨h6, -, h7, -, -, h8, -⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun l hl u hu => hl (((h8 l u).1 hu).imp And.left And.left), ?_⟩
    rintro l (rfl | rfl)
    · exact ⟨a, (h8 _ _).2 (Or.inl ⟨rfl, 0, by simpa using h6.le⟩)⟩
    · exact ⟨a', (h8 _ _).2 (Or.inr ⟨rfl, 0, by simpa using h7.le⟩)⟩
  have hle := add_card_le_add_card h5.1 (hout hD).1 (hout hD').2
  have hge := add_card_le_add_card h5.2 (hout hD').1 (hout hD).2
  by_cases hi : i₁ = i₂
  · have hj := hiff.1 hi
    rw [hi, Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hj] at hle hge
    omega
  · have hj := not_not.1 (mt hiff.2 hi)
    rw [hj, Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hi] at hle hge
    omega

end Published.LinkMovie
