/-
Calculus of arcs: sub-arcs, first points, unions, arcs in open connected sets, infinite chains.
-/
import Canon.Lemmas.Jordan.Arc

/-!
# Calculus of arcs

Arcs, in the sense of `Jordan.IsArc`, can be cut and joined: two points of an arc bound a sub-arc,
an arc has a first point on a closed set that it meets, and two arcs with only a common end point
in common form an arc.  From this, open connected subsets of a real normed space are arcwise
connected, an infinite chain of arcs that converges to a point forms an arc together with that
point, and a point in the closure of an open set at which the set is uniformly locally connected
is the end point of an arc that otherwise stays in the set.

## Main statements

* `Jordan.IsArc.exists_subarc`, `Jordan.IsArc.exists_first_mem`, `Jordan.IsArc.union`: cutting
  and joining.
* `Jordan.IsArc.exists_subset_union`: the union of an arc from `x` to `y` and an arc from `y` to
  `z` contains an arc from `x` to `z`.
* `Jordan.exists_isArc_subset_of_isOpen`: open connected sets are arcwise connected.
* `Jordan.IsArc.of_Ici`: a convergent injective ray and its limit form an arc.
* `Jordan.isArc_iUnion_union_singleton`: an infinite chain of arcs and its limit form an arc.
* `Jordan.exists_isArc_of_forall_mem_connectedComponentIn`: accessibility of a boundary point at
  which an open set is uniformly locally connected.
-/

open Set Metric Filter Topology

namespace Jordan

section Arc

variable {X : Type*} [TopologicalSpace X]

/-- An arc in a Hausdorff space is closed. -/
theorem IsArc.isClosed [T2Space X] {A : Set X} {p q : X} (h : IsArc A p q) : IsClosed A :=
  h.isCompact.isClosed

/-- Two distinct points of an arc are the end points of an arc contained in it. -/
theorem IsArc.exists_subarc {A : Set X} {x y a b : X} (h : IsArc A x y) (ha : a ∈ A)
    (hb : b ∈ A) (hab : a ≠ b) : ∃ A' ⊆ A, IsArc A' a b := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have key : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s < t →
      ∃ A' ⊆ γ '' Icc 0 1, IsArc A' (γ s) (γ t) := by
    intro s t hs ht hst
    have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 ht.2
    exact ⟨γ '' Icc s t, image_mono hsub, IsArc.of_Icc hst (hγ.mono hsub) (hinj.mono hsub)⟩
  rcases lt_trichotomy s t with hst | hst | hst
  · exact key s t hs ht hst
  · exact absurd (congrArg γ hst) hab
  · obtain ⟨A', hA', harc⟩ := key t s ht hs hst
    exact ⟨A', hA', harc.symm⟩

/-- Walking along an arc from its first end point, there is a first point in a given closed set
that the arc meets: either it is the first end point, or the part of the arc up to it is an arc
that meets the closed set in that point only. -/
theorem IsArc.exists_first_mem {A F : Set X} {x y : X} (h : IsArc A x y) (hF : IsClosed F)
    (hne : (A ∩ F).Nonempty) :
    ∃ a ∈ A ∩ F, a = x ∨ ∃ A' ⊆ A, IsArc A' x a ∧ A' ∩ F = {a} := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  have hS : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F) := hγ.preimage_isClosed_of_isClosed isClosed_Icc hF
  have hSne : (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F).Nonempty := by
    obtain ⟨_, ⟨t, ht, rfl⟩, htF⟩ := hne
    exact ⟨t, ht, htF⟩
  have hbdd : BddBelow (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F) := ⟨0, fun t ht => ht.1.1⟩
  have hmem := hS.csInf_mem hSne hbdd
  set t₀ := sInf (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F) with ht₀
  refine ⟨γ t₀, ⟨mem_image_of_mem γ hmem.1, hmem.2⟩, ?_⟩
  rcases eq_or_lt_of_le hmem.1.1 with h0 | h0
  · left
    rw [← h0]
  · right
    have hsub : Icc 0 t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hmem.1.2
    refine ⟨γ '' Icc 0 t₀, image_mono hsub, IsArc.of_Icc h0 (hγ.mono hsub) (hinj.mono hsub), ?_⟩
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, htF⟩
      have h1 : t₀ ≤ t := csInf_le hbdd ⟨hsub ht, htF⟩
      rw [mem_singleton_iff, le_antisymm ht.2 h1]
    · rintro rfl
      exact ⟨mem_image_of_mem γ (right_mem_Icc.2 h0.le), hmem.2⟩

/-- Two arcs, the second starting where the first ends, that have only this point in common
form an arc. -/
theorem IsArc.union {A B : Set X} {x y z : X} (hA : IsArc A x y) (hB : IsArc B y z)
    (hAB : A ∩ B = {y}) : IsArc (A ∪ B) x z := by
  obtain ⟨γ, hγ, hγinj, rfl, rfl, rfl⟩ := hA
  obtain ⟨δ, hδ, hδinj, rfl, hδ0, rfl⟩ := hB
  have hm : MapsTo (fun t : ℝ => t - 1) (Icc 1 2) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hη1 : ∀ t ∈ Icc (0 : ℝ) 1, (fun t : ℝ => if t ≤ 1 then γ t else δ (t - 1)) t = γ t :=
    fun t ht => if_pos ht.2
  have hη2 : ∀ t ∈ Icc (1 : ℝ) 2,
      (fun t : ℝ => if t ≤ 1 then γ t else δ (t - 1)) t = δ (t - 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp only [← h, le_refl, if_true, sub_self, hδ0]
    · exact if_neg (not_le.2 h)
  have hcont : ContinuousOn (fun t : ℝ => if t ≤ 1 then γ t else δ (t - 1)) (Icc 0 2) := by
    have hu : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 :=
      (Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm
    rw [hu]
    refine ContinuousOn.union_of_isClosed (hγ.congr hη1) ?_ isClosed_Icc isClosed_Icc
    exact (hδ.comp (by fun_prop) hm).congr hη2
  have hinj : InjOn (fun t : ℝ => if t ≤ 1 then γ t else δ (t - 1)) (Icc 0 2) := by
    have key : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Ioc (1 : ℝ) 2 → γ s ≠ δ (t - 1) := by
      intro s t hs ht heq
      have ht' : t - 1 ∈ Icc (0 : ℝ) 1 := hm ⟨ht.1.le, ht.2⟩
      have hy : δ (t - 1) ∈ γ '' Icc 0 1 ∩ δ '' Icc 0 1 :=
        ⟨heq ▸ mem_image_of_mem γ hs, mem_image_of_mem δ ht'⟩
      rw [hAB, mem_singleton_iff, ← hδ0] at hy
      have := hδinj ht' (left_mem_Icc.2 zero_le_one) hy
      linarith [ht.1]
    intro s hs t ht hst
    simp only at hst
    by_cases h1 : s ≤ 1 <;> by_cases h2 : t ≤ 1
    · rw [if_pos h1, if_pos h2] at hst
      exact hγinj ⟨hs.1, h1⟩ ⟨ht.1, h2⟩ hst
    · rw [if_pos h1, if_neg h2] at hst
      exact absurd hst (key s t ⟨hs.1, h1⟩ ⟨not_le.1 h2, ht.2⟩)
    · rw [if_neg h1, if_pos h2] at hst
      exact absurd hst.symm (key t s ⟨ht.1, h2⟩ ⟨not_le.1 h1, hs.2⟩)
    · rw [if_neg h1, if_neg h2] at hst
      have := hδinj (hm ⟨(not_le.1 h1).le, hs.2⟩) (hm ⟨(not_le.1 h2).le, ht.2⟩) hst
      linarith
  have himg : (fun t : ℝ => if t ≤ 1 then γ t else δ (t - 1)) '' Icc 0 2 =
      γ '' Icc 0 1 ∪ δ '' Icc 0 1 := by
    have hu : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 :=
      (Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm
    rw [hu, image_union]
    congr 1
    · exact image_congr hη1
    · rw [image_congr hη2]
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t - 1, hm ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩
  have harc := IsArc.of_Icc (by norm_num : (0 : ℝ) < 2) hcont hinj
  rw [himg] at harc
  have e0 : (if (0 : ℝ) ≤ 1 then γ 0 else δ (0 - 1)) = γ 0 := by simp
  have e2 : (if (2 : ℝ) ≤ 1 then γ 2 else δ (2 - 1)) = δ 1 := by norm_num
  rw [e0, e2] at harc
  exact harc

/-- If an arc ends where a second arc starts, their union contains an arc from the start of the
first to the end of the second, provided these points differ: follow the first arc up to its
first point on the second, then the second arc. -/
theorem IsArc.exists_subset_union [T2Space X] {A B : Set X} {x y z : X} (hA : IsArc A x y)
    (hB : IsArc B y z) (hxz : x ≠ z) : ∃ C ⊆ A ∪ B, IsArc C x z := by
  obtain ⟨a, ⟨-, haB⟩, h⟩ := hA.exists_first_mem hB.isClosed ⟨y, hA.right_mem, hB.left_mem⟩
  rcases h with rfl | ⟨A', hA'A, hA', hA'B⟩
  · obtain ⟨C, hC, hCarc⟩ := hB.exists_subarc haB hB.right_mem hxz
    exact ⟨C, hC.trans subset_union_right, hCarc⟩
  · by_cases haz : a = z
    · subst haz
      exact ⟨A', hA'A.trans subset_union_left, hA'⟩
    · obtain ⟨B', hB'B, hB'⟩ := hB.exists_subarc haB hB.right_mem haz
      refine ⟨A' ∪ B', union_subset_union hA'A hB'B, hA'.union hB' ?_⟩
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hA'.right_mem, hB'.left_mem⟩)
      rw [← hA'B]
      exact inter_subset_inter_right _ hB'B

end Arc

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The segment between two distinct points of a real normed space is an arc. -/
theorem isArc_segment {x y : E} (hxy : x ≠ y) : IsArc (segment ℝ x y) x y := by
  refine ⟨fun t => AffineMap.lineMap x y t, AffineMap.lineMap_continuous.continuousOn, ?_,
    (segment_eq_image_lineMap ℝ x y).symm, AffineMap.lineMap_apply_zero x y,
    AffineMap.lineMap_apply_one x y⟩
  intro s _ t _ hst
  rcases AffineMap.lineMap_eq_lineMap_iff.1 hst with h | h
  · exact absurd h hxy
  · exact h

/-- **Open connected sets are arcwise connected.** Two distinct points of an open connected
subset of a real normed space are the end points of an arc in that subset. -/
theorem exists_isArc_subset_of_isOpen {W : Set E} (hW : IsOpen W) (hc : IsPreconnected W)
    {x y : E} (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) : ∃ A ⊆ W, IsArc A x y := by
  have key : x = y ∨ ∃ A ⊆ W, IsArc A x y := by
    refine hc.induction₂' (fun x y => x = y ∨ ∃ A ⊆ W, IsArc A x y) ?_ ?_ hx hy
    · intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW x hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
      by_cases hxy : x = y
      · exact ⟨Or.inl hxy, Or.inl hxy.symm⟩
      · have hseg : segment ℝ x y ⊆ W :=
          ((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans hball
        exact ⟨Or.inr ⟨_, hseg, isArc_segment hxy⟩, Or.inr ⟨_, hseg, (isArc_segment hxy).symm⟩⟩
    · intro x y z _ _ _ hxy hyz
      rcases hxy with rfl | ⟨A, hA, hAarc⟩
      · exact hyz
      rcases hyz with rfl | ⟨B, hB, hBarc⟩
      · exact Or.inr ⟨A, hA, hAarc⟩
      by_cases hxz : x = z
      · exact Or.inl hxz
      · obtain ⟨C, hC, hCarc⟩ := hAarc.exists_subset_union hBarc hxz
        exact Or.inr ⟨C, hC.trans (union_subset hA hB), hCarc⟩
  exact key.resolve_left hxy

end Normed

section Chain

variable {X : Type*} [TopologicalSpace X]

/-- Dependent choice along the natural numbers: if every `a` with `P n a` has a successor `b`
with `P (n + 1) b` and `R n a b`, then there is a sequence all of whose members satisfy `P` and
all of whose consecutive members are related by `R`. -/
theorem exists_seq_of_forall_exists_succ {α : Type*} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    (h0 : ∃ a, P 0 a) (hstep : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ R n a b) :
    ∃ f : ℕ → α, (∀ n, P n (f n)) ∧ ∀ n, R n (f n) (f (n + 1)) := by
  obtain ⟨a0, ha0⟩ := h0
  have : Nonempty α := ⟨a0⟩
  choose! g hg using hstep
  have hP : ∀ n, P n (Nat.rec a0 (fun n a => g n a) n : α) := by
    intro n
    induction n with
    | zero => exact ha0
    | succ n ih => exact (hg n _ ih).1
  exact ⟨fun n => Nat.rec a0 (fun n a => g n a) n, hP, fun n => (hg n _ (hP n)).2⟩

/-- A ray that is continuous and injective on `[0, ∞)` and converges at infinity to a point `p`
that it does not meet is, together with `p`, an arc. -/
theorem IsArc.of_Ici {η : ℝ → X} {p : X} (hη : ContinuousOn η (Ici 0)) (hinj : InjOn η (Ici 0))
    (hp : ∀ t ∈ Ici (0 : ℝ), η t ≠ p) (hlim : Tendsto η atTop (𝓝 p)) :
    IsArc (η '' Ici 0 ∪ {p}) (η 0) p := by
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, s / (1 - s) ∈ Ici (0 : ℝ) := fun s hs =>
    div_nonneg hs.1 (by linarith [hs.2])
  refine ⟨fun s => if s < 1 then η (s / (1 - s)) else p, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]
      intro N hN
      simp only [lt_irrefl, if_false] at hN
      obtain ⟨T, hT⟩ := (Filter.tendsto_atTop'.1 hlim) N hN
      have hpos : (0 : ℝ) < 1 + max T 0 := by positivity
      have hnhd : Ioi (max T 0 / (1 + max T 0)) ∈ 𝓝 (1 : ℝ) :=
        Ioi_mem_nhds (by rw [div_lt_one hpos]; linarith)
      refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset hnhd fun u hu => ?_)
      rw [mem_preimage]
      by_cases h : u < 1
      · rw [if_pos h]
        apply hT
        have h2 : max T 0 ≤ u / (1 - u) := by
          rw [le_div_iff₀ (by linarith)]
          rw [mem_Ioi, div_lt_iff₀ hpos] at hu
          nlinarith [le_max_right T 0]
        exact (le_max_left T 0).trans h2
      · rw [if_neg h]
        exact mem_of_mem_nhds hN
    · have hev : (fun s => if s < 1 then η (s / (1 - s)) else p) =ᶠ[𝓝[Icc 0 1] s]
          fun s => η (s / (1 - s)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with u hu
        exact if_pos hu
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (if_pos h1)
      have hc : ContinuousAt (fun s : ℝ => s / (1 - s)) s :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)
      exact ContinuousWithinAt.comp (hη _ (hφ s hs)) hc.continuousWithinAt hφ
  · have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < 1 → t < 1 →
        η (s / (1 - s)) = η (t / (1 - t)) → s = t := by
      intro s hs t ht hs1 ht1 h
      have h2 := hinj (hφ s hs) (hφ t ht) h
      rw [div_eq_div_iff (by linarith) (by linarith)] at h2
      linarith
    intro s hs t ht hst
    simp only at hst
    by_cases h1 : s < 1 <;> by_cases h2 : t < 1
    · rw [if_pos h1, if_pos h2] at hst
      exact key s hs t ht h1 h2 hst
    · rw [if_pos h1, if_neg h2] at hst
      exact absurd hst (hp _ (hφ s hs))
    · rw [if_neg h1, if_pos h2] at hst
      exact absurd hst.symm (hp _ (hφ t ht))
    · linarith [hs.2, ht.2]
  · ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases h : s < 1
      · left
        exact ⟨s / (1 - s), hφ s hs, (if_pos h).symm⟩
      · right
        simp only [if_neg h, mem_singleton_iff]
    · rintro (⟨t, ht, rfl⟩ | hz)
      · have ht0 : (0 : ℝ) ≤ t := ht
        have hpos : (0 : ℝ) < 1 + t := by linarith
        have h1 : t / (1 + t) < 1 := by rw [div_lt_one hpos]; linarith
        refine ⟨t / (1 + t), ⟨div_nonneg ht0 hpos.le, h1.le⟩, ?_⟩
        simp only [if_pos h1]
        congr 1
        field_simp
        ring
      · rw [mem_singleton_iff] at hz
        exact ⟨1, right_mem_Icc.2 zero_le_one, by simp [hz]⟩
  · simp
  · simp

/-- **An infinite chain of arcs converging to a point is an arc.** Let `D 0, D 1, …` be arcs,
`D k` leading from `a k` to `a (k + 1)`, such that consecutive arcs have only their common end
point in common and other pairs are disjoint, and let the arcs converge to a point `p` on none
of them.  Then their union together with `p` is an arc from `a 0` to `p`. -/
theorem isArc_iUnion_union_singleton {D : ℕ → Set X} {a : ℕ → X} {p : X}
    (hD : ∀ k, IsArc (D k) (a k) (a (k + 1))) (hadj : ∀ k, D k ∩ D (k + 1) = {a (k + 1)})
    (hdisj : ∀ k m, k + 2 ≤ m → Disjoint (D k) (D m)) (hp : ∀ k, p ∉ D k)
    (hlim : ∀ N ∈ 𝓝 p, ∃ K, ∀ k, K ≤ k → D k ⊆ N) :
    IsArc ((⋃ k, D k) ∪ {p}) (a 0) p := by
  choose η hηc hηi hηimg hη0 hη1 using hD
  have hfr : ∀ t : ℝ, 0 ≤ t → t - ⌊t⌋₊ ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 (Nat.floor_le ht), by linarith [Nat.lt_floor_add_one t]⟩
  have hpiece : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (k : ℝ) (k + 1) →
      η ⌊t⌋₊ (t - ⌊t⌋₊) = η k (t - k) := by
    intro k t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · have hfl : ⌊t⌋₊ = k + 1 := by
        rw [h]
        exact_mod_cast Nat.floor_natCast (k + 1)
      rw [hfl, h]
      push_cast
      rw [sub_self, add_sub_cancel_left, hη0, hη1]
    · have hfl : ⌊t⌋₊ = k :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1)).2 ⟨ht.1, h⟩
      rw [hfl]
  have hmemD : ∀ t : ℝ, 0 ≤ t → η ⌊t⌋₊ (t - ⌊t⌋₊) ∈ D ⌊t⌋₊ := by
    intro t ht
    rw [← hηimg]
    exact mem_image_of_mem _ ⟨(hfr t ht).1, (hfr t ht).2.le⟩
  have hcontn : ∀ n : ℕ, ContinuousOn (fun t : ℝ => η ⌊t⌋₊ (t - ⌊t⌋₊)) (Icc 0 n) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, Icc_self]
      exact continuousOn_singleton _ _
    | succ n ih =>
      have hu : Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) = Icc (0 : ℝ) n ∪ Icc (n : ℝ) (n + 1) := by
        push_cast
        exact (Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (by linarith)).symm
      rw [hu]
      refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      have hm : MapsTo (fun t : ℝ => t - n) (Icc (n : ℝ) (n + 1)) (Icc 0 1) := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ((hηc n).comp (by fun_prop) hm).congr (hpiece n)
  have hcont : ContinuousOn (fun t : ℝ => η ⌊t⌋₊ (t - ⌊t⌋₊)) (Ici 0) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ((hcontn n) t ⟨ht, hn.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hn)) fun u hu => ⟨hu.1, hu.2.le⟩
  have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ⌊s⌋₊ ≤ ⌊t⌋₊ →
      η ⌊s⌋₊ (s - ⌊s⌋₊) = η ⌊t⌋₊ (t - ⌊t⌋₊) → s = t := by
    intro s t hs ht hle h
    have hs' := hfr s hs
    have ht' := hfr t ht
    rcases eq_or_lt_of_le hle with he | hlt
    · rw [← he] at h ht'
      have := hηi ⌊s⌋₊ ⟨hs'.1, hs'.2.le⟩ ⟨ht'.1, ht'.2.le⟩ h
      have he' : ((⌊s⌋₊ : ℕ) : ℝ) = ((⌊t⌋₊ : ℕ) : ℝ) := by rw [he]
      linarith
    · exfalso
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with he | hlt2
      · have h1 : η ⌊s⌋₊ (s - ⌊s⌋₊) ∈ D ⌊s⌋₊ ∩ D (⌊s⌋₊ + 1) := by
          refine ⟨hmemD s hs, ?_⟩
          rw [h, show ⌊s⌋₊ + 1 = ⌊t⌋₊ from he]
          exact hmemD t ht
        rw [hadj, mem_singleton_iff, ← hη1] at h1
        have := hηi ⌊s⌋₊ ⟨hs'.1, hs'.2.le⟩ (right_mem_Icc.2 zero_le_one) h1
        linarith [hs'.2]
      · exact (hdisj ⌊s⌋₊ ⌊t⌋₊ hlt2).le_bot ⟨hmemD s hs, h ▸ hmemD t ht⟩
  have hinj : InjOn (fun t : ℝ => η ⌊t⌋₊ (t - ⌊t⌋₊)) (Ici 0) := by
    intro s hs t ht h
    rcases le_total ⌊s⌋₊ ⌊t⌋₊ with hle | hle
    · exact key s t hs ht hle h
    · exact (key t s ht hs hle h.symm).symm
  have htend : Tendsto (fun t : ℝ => η ⌊t⌋₊ (t - ⌊t⌋₊)) atTop (𝓝 p) := by
    rw [Filter.tendsto_atTop']
    intro N hN
    obtain ⟨K, hK⟩ := hlim N hN
    refine ⟨K, fun t ht => ?_⟩
    have ht0 : (0 : ℝ) ≤ t := (Nat.cast_nonneg K).trans ht
    exact hK ⌊t⌋₊ (Nat.le_floor ht) (hmemD t ht0)
  have harc := IsArc.of_Ici hcont hinj
    (fun t ht (h : η ⌊t⌋₊ (t - ⌊t⌋₊) = p) => hp ⌊t⌋₊ (h ▸ hmemD t ht)) htend
  have himg : (fun t : ℝ => η ⌊t⌋₊ (t - ⌊t⌋₊)) '' Ici 0 = ⋃ k, D k := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨⌊t⌋₊, hmemD t ht⟩
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      rw [← hηimg] at hk
      obtain ⟨u, hu, rfl⟩ := hk
      refine ⟨k + u, add_nonneg (Nat.cast_nonneg k) hu.1, ?_⟩
      have := hpiece k (k + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only
      rw [this, add_sub_cancel_left]
  have e0 : η ⌊(0 : ℝ)⌋₊ (0 - ⌊(0 : ℝ)⌋₊) = a 0 := by simp [hη0]
  rw [himg, e0] at harc
  exact harc

/-- A chain of arcs `B k` from `x k` to `x (k + 1)`, of which those that are not consecutive are
disjoint, can be trimmed to a chain of arcs `D k ⊆ B k` of which consecutive ones have only
their common end point in common. -/
theorem exists_chain_of_arcs [T2Space X] {B : ℕ → Set X} {x : ℕ → X}
    (hB : ∀ k, IsArc (B k) (x k) (x (k + 1))) (hdisj : ∀ k m, k + 2 ≤ m → Disjoint (B k) (B m))
    (hx0 : x 0 ∉ B 1) :
    ∃ (D : ℕ → Set X) (a : ℕ → X), a 0 = x 0 ∧ (∀ k, D k ⊆ B k) ∧
      (∀ k, IsArc (D k) (a k) (a (k + 1))) ∧ ∀ k, D k ∩ D (k + 1) = {a (k + 1)} := by
  obtain ⟨a, haP, haR⟩ := exists_seq_of_forall_exists_succ
    (fun k b => (k = 0 → b = x 0) ∧ b ∈ B k ∧ b ∉ B (k + 1))
    (fun k b b' => ∃ D ⊆ B k, IsArc D b b' ∧ D ∩ B (k + 1) = {b'})
    ⟨x 0, fun _ => rfl, (hB 0).left_mem, hx0⟩ (by
      rintro k b ⟨-, hb, hb'⟩
      have hne : b ≠ x (k + 1) := fun h => hb' (h ▸ (hB (k + 1)).left_mem)
      obtain ⟨S, hS, hSarc⟩ := (hB k).exists_subarc hb (hB k).right_mem hne
      obtain ⟨b', ⟨hb'S, hb'B⟩, h⟩ := hSarc.exists_first_mem (hB (k + 1)).isClosed
        ⟨x (k + 1), hSarc.right_mem, (hB (k + 1)).left_mem⟩
      rcases h with rfl | ⟨D, hD, hDarc, hDB⟩
      · exact absurd hb'B hb'
      · refine ⟨b', ⟨fun h => absurd h (Nat.succ_ne_zero k), hb'B, fun h => ?_⟩,
          D, hD.trans hS, hDarc, hDB⟩
        exact (hdisj k (k + 2) le_rfl).le_bot ⟨hS hb'S, h⟩)
  choose D hDB hDarc hDint using haR
  refine ⟨D, a, (haP 0).1 rfl, hDB, hDarc, fun k => ?_⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨(hDarc k).right_mem, (hDarc (k + 1)).left_mem⟩)
  rw [← hDint k]
  exact inter_subset_inter_right _ (hDB (k + 1))

end Chain

section Access

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Accessible boundary points.** Let `W` be an open subset of a real normed space and `p` a
point of its closure outside `W` at which `W` is uniformly locally connected: for every `ε` there
is a `δ` such that any two points of `W` closer to `p` than `δ` lie in one connected component of
the part of `W` closer to `p` than `ε`.  Then for every `ε` there is an arc that ends at `p` and
otherwise stays in the part of `W` closer to `p` than `ε`. -/
theorem exists_isArc_of_forall_mem_connectedComponentIn {W : Set E} (hW : IsOpen W) {p : E}
    (hpW : p ∉ W) (hpcl : p ∈ closure W)
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ W ∩ ball p δ, ∀ y ∈ W ∩ ball p δ,
      y ∈ connectedComponentIn (W ∩ ball p ε) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ W, ∃ A, IsArc A x p ∧ A ⊆ (W ∪ {p}) ∩ ball p ε := by
  choose! δ hδpos hδ using hloc
  -- a sequence of radii, points and distances from `p` to the previous arc
  obtain ⟨f, hfP, hfR⟩ := exists_seq_of_forall_exists_succ (α := ℝ × E × ℝ)
    (fun n s => 0 < s.1 ∧ s.1 ≤ ε / 2 ^ n ∧ 0 < s.2.2 ∧ s.2.1 ∈ W ∧ dist s.2.1 p < δ s.1)
    (fun _ s s' => s'.1 ≤ s.1 ∧ s'.1 ≤ s.2.2 ∧
      ∃ B, IsArc B s.2.1 s'.2.1 ∧ B ⊆ W ∩ ball p s.1 ∧ s'.2.2 ≤ infDist p B)
    (by
      obtain ⟨b, hb, hbδ⟩ := Metric.mem_closure_iff.1 hpcl (δ ε) (hδpos ε hε)
      exact ⟨(ε, b, 1), hε, by simp, one_pos, hb, by rwa [dist_comm]⟩)
    (by
      rintro n ⟨R, x, d⟩ ⟨hR, hRle, hd, hx, hxδ⟩
      simp only at hR hRle hd hx hxδ
      have hR' : 0 < min (R / 2) d := lt_min (half_pos hR) hd
      have hxp : 0 < dist x p := dist_pos.2 fun h => hpW (h ▸ hx)
      have hρ : 0 < min (min (δ R) (δ (min (R / 2) d))) (dist x p) :=
        lt_min (lt_min (hδpos R hR) (hδpos _ hR')) hxp
      obtain ⟨x', hx'W, hx'ρ⟩ := Metric.mem_closure_iff.1 hpcl _ hρ
      rw [dist_comm] at hx'ρ
      have h1 : dist x' p < δ R := hx'ρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : dist x' p < δ (min (R / 2) d) :=
        hx'ρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have h3 : dist x' p < dist x p := hx'ρ.trans_le (min_le_right _ _)
      have hne : x ≠ x' := fun h => by
        rw [h] at h3
        exact lt_irrefl _ h3
      have hmem : x' ∈ connectedComponentIn (W ∩ ball p R) x :=
        hδ R hR x ⟨hx, mem_ball.2 hxδ⟩ x' ⟨hx'W, mem_ball.2 h1⟩
      have hxF : x ∈ W ∩ ball p R := connectedComponentIn_nonempty_iff.1 ⟨x', hmem⟩
      obtain ⟨B, hBsub, hBarc⟩ := exists_isArc_subset_of_isOpen
        (hW.inter isOpen_ball).connectedComponentIn isPreconnected_connectedComponentIn
        (mem_connectedComponentIn hxF) hmem hne
      have hBW : B ⊆ W ∩ ball p R := hBsub.trans (connectedComponentIn_subset _ _)
      have hd' : 0 < infDist p B :=
        (hBarc.isClosed.notMem_iff_infDist_pos ⟨x, hBarc.left_mem⟩).1 fun h => hpW (hBW h).1
      refine ⟨(min (R / 2) d, x', infDist p B), ⟨hR', ?_, hd', hx'W, h2⟩,
        (min_le_left _ _).trans (half_le_self hR.le), min_le_right _ _, B, hBarc, hBW, le_rfl⟩
      calc min (R / 2) d ≤ R / 2 := min_le_left _ _
        _ ≤ ε / 2 ^ n / 2 := by linarith
        _ = ε / 2 ^ (n + 1) := by rw [pow_succ, div_div])
  choose B hBarc hBsub hBd using fun k => (hfR k).2.2
  have hanti : Antitone fun k => (f k).1 := antitone_nat_of_succ_le fun k => (hfR k).1
  have hdisj : ∀ k m, k + 2 ≤ m → Disjoint (B k) (B m) := by
    intro k m hkm
    rw [disjoint_left]
    intro z hzk hzm
    have h1 : dist z p < (f m).1 := mem_ball.1 (hBsub m hzm).2
    have h2 : (f m).1 ≤ (f (k + 2)).1 := hanti hkm
    have h3 : (f (k + 2)).1 ≤ (f (k + 1)).2.2 := (hfR (k + 1)).2.1
    have h4 : (f (k + 1)).2.2 ≤ infDist p (B k) := hBd k
    have h5 : infDist p (B k) ≤ dist p z := infDist_le_dist_of_mem hzk
    rw [dist_comm] at h5
    linarith
  -- trim the chain of arcs from the second arc on, and add the point `p`
  obtain ⟨D, a, ha0, hDB, hDarc, hDadj⟩ := exists_chain_of_arcs (B := fun k => B (k + 1))
    (x := fun k => (f (k + 1)).2.1) (fun k => hBarc (k + 1))
    (fun k m h => hdisj (k + 1) (m + 1) (Nat.succ_le_succ h))
    (fun h => (hdisj 0 2 le_rfl).le_bot ⟨(hBarc 0).right_mem, h⟩)
  have hDball : ∀ k, D k ⊆ W ∩ ball p (f (k + 1)).1 := fun k => (hDB k).trans (hBsub (k + 1))
  have harc := isArc_iUnion_union_singleton hDarc hDadj
    (fun k m h => (hdisj (k + 1) (m + 1) (Nat.succ_le_succ h)).mono (hDB k) (hDB m))
    (fun k h => hpW (hDball k h).1) (by
      intro N hN
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hr hε) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨K, fun k hk z hz => hball (mem_ball.2 ?_)⟩
      have h1 : dist z p < (f (k + 1)).1 := mem_ball.1 (hDball k hz).2
      have h2 : (f (k + 1)).1 ≤ (f K).1 := hanti (Nat.le_succ_of_le hk)
      have h3 : (f K).1 ≤ ε / 2 ^ K := (hfP K).2.1
      have h4 : ε / 2 ^ K < r := by
        rw [lt_div_iff₀ hε] at hK
        rw [div_lt_iff₀ (by positivity)]
        have h5 : (1 / 2 : ℝ) ^ K * 2 ^ K = 1 := by
          rw [← mul_pow]
          norm_num
        nlinarith [hK, h5, pow_pos (by norm_num : (0 : ℝ) < 2) K]
      linarith)
  refine ⟨a 0, ?_, _, harc, ?_⟩
  · rw [ha0]
    exact (hfP 1).2.2.2.1
  · rintro z (hz | hz)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      refine ⟨Or.inl (hDball k hk).1, mem_ball.2 ?_⟩
      have h1 : dist z p < (f (k + 1)).1 := mem_ball.1 (hDball k hk).2
      have h2 : (f (k + 1)).1 ≤ (f 0).1 := hanti (Nat.zero_le _)
      have h3 : (f 0).1 ≤ ε / 2 ^ 0 := (hfP 0).2.1
      rw [pow_zero, div_one] at h3
      linarith
    · rw [mem_singleton_iff] at hz
      rw [hz]
      exact ⟨Or.inr rfl, mem_ball_self hε⟩

end Access

end Jordan
