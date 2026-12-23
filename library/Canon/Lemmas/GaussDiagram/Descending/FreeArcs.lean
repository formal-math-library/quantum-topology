/-
Deforming the free arcs of plane curves of descending diagrams outside the prohibited tree.
-/
import Canon.Lemmas.GaussDiagram.Descending.EdgeMatch
import Canon.Lemmas.Analysis.ArcComplementHomotopy

/-!
# The free arcs

The image of the built parameters is a ray with a tree of arcs on it, so its complement has
relative homotopies.  Two curves of descending diagrams that agree near the prohibited parameters
are therefore joined by a family: the arcs between the prohibited parameters move in the
complement of the tree, and far out on the axis, beyond the reach of this motion, the prohibited
end begins.

## Main results

* `Descending.hasRelHomotopies_compl_built`: the complement of the tree has relative homotopies.
* `Descending.connected_of_eqOn_thick`: curves that agree near the tree are connected.
-/

open Set Filter ArcComplement
open scoped ContDiff Topology

noncomputable section

namespace Descending

variable {k : ℕ} {τ : ChordTimes k} {ε : Fin k → ℝ} {M δ η ρ : ℝ} {p q : ℝ → ℝ × ℝ}

/-- The built parameters lie in their thickening. -/
theorem built_subset_thick (hρ : 0 ≤ ρ) (j : ℕ) : τ.built M ρ j ⊆ τ.thick M ρ j := by
  rintro t (ht | ⟨i, hi, ht | ht⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨i, hi, Or.inl ⟨by linarith [ht.1], ht.2⟩⟩
  · exact Or.inr ⟨i, hi, Or.inr ht⟩

/-- The right end of a chord is far from the parameters built before the chord. -/
theorem le_abs_sub_R_of_mem_built (hgap : τ.IsGap M δ) (hM : τ.Within M) (hρ : 0 ≤ ρ)
    {i : Fin k} {t : ℝ} (ht : t ∈ τ.built M ρ i) : δ - ρ ≤ |t - τ.R i| := by
  have hRend : τ.R i ∈ τ.ends := τ.mem_ends.2 ⟨i, Or.inr rfl⟩
  rcases ht with ht | ⟨j, hj, ht | ht⟩
  · linarith [(hgap.mem_bounds hM hRend).1, neg_le_abs (t - τ.R i)]
  · have h1 := hgap.add_le (τ.mem_ends.2 ⟨j, Or.inl rfl⟩) hRend ((τ.mono hj).trans (τ.lt i))
    linarith [ht.2, neg_le_abs (t - τ.R i)]
  · have hjend : τ.R j ∈ τ.ends := τ.mem_ends.2 ⟨j, Or.inr rfl⟩
    rcases lt_or_gt_of_ne (τ.R_injective.ne (Fin.ne_of_lt hj)) with h | h
    · linarith [ht.2, hgap.add_le hjend hRend h, neg_le_abs (t - τ.R i)]
    · linarith [ht.1, hgap.add_le hRend hjend h, le_abs_self (t - τ.R i)]

/-- The image of a closed set of built parameters is closed. -/
theorem isClosed_image_built (hp : IsDescPlane τ ε M η p) (j : ℕ) :
    IsClosed (p '' τ.built M ρ j) := by
  have h : τ.built M ρ j = Iic (-M) ∪ ⋃ i ∈ {i : Fin k | (i : ℕ) < j},
      (Icc (τ.prev M i) (τ.L i + ρ) ∪ Icc (τ.R i - ρ) (τ.R i + ρ)) := by
    ext t
    simp [ChordTimes.built]
  rw [h, image_union]
  refine IsClosed.union ?_ (IsCompact.isClosed ?_)
  · have hray : p '' Iic (-M) = {x : ℝ × ℝ | x.1 ≤ -M ∧ x.2 = 0} := by
      apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        rw [hp.eq_axis t (le_trans (by linarith [mem_Iic.1 ht]) (neg_le_abs t))]
        exact ⟨ht, rfl⟩
      · rintro x ⟨h1, h2⟩
        refine ⟨x.1, h1, ?_⟩
        rw [hp.eq_axis _ (le_trans (by linarith) (neg_le_abs x.1))]
        exact Prod.ext rfl h2.symm
    rw [hray]
    exact (isClosed_le continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
  · exact ((Set.toFinite _).isCompact_biUnion fun i _ => isCompact_Icc.union isCompact_Icc).image
      hp.contDiff.continuous

/-- A parameter off the built set whose point is that of a built one is the partner of a chord
end. -/
theorem not_mem_image_built (hp : IsDescPlane τ ε M η p) (hρη : ρ ≤ η) {j : ℕ} {t : ℝ}
    (ht : t ∉ τ.built M ρ j) (hpair : ∀ u ∈ τ.built M ρ j, ¬ IsPair τ u t) :
    p t ∉ p '' τ.built M ρ j := by
  rintro ⟨u, hu, he⟩
  rcases hp.unique u (τ.built_subset_prohibited hp.pos.le hρη j hu) t he.symm with h | h
  · exact ht (h ▸ hu)
  · exact hpair u hu h

/-- **The complement of the tree.**  It has relative homotopies. -/
theorem hasRelHomotopies_compl_built (hp : IsDescPlane τ ε M η p) (hgap : τ.IsGap M δ)
    (hηδ : 2 * η < δ) (hρ : 0 < ρ) (hρη : ρ < η) {j : ℕ} (hj : j ≤ k) :
    HasRelHomotopies (p '' τ.built M ρ j)ᶜ := by
  have hM := hp.within
  induction j with
  | zero =>
    have h : p '' τ.built M ρ 0 = {x : ℝ × ℝ | x.1 ≤ -M ∧ x.2 = 0} := by
      rw [τ.built_zero]
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [hp.eq_axis t (le_trans (by linarith [mem_Iic.1 ht]) (neg_le_abs t))]
        exact ⟨ht, rfl⟩
      · rintro ⟨h1, h2⟩
        refine ⟨x.1, h1, ?_⟩
        rw [hp.eq_axis _ (le_trans (by linarith) (neg_le_abs x.1))]
        exact Prod.ext rfl h2.symm
    rw [h]
    exact hasRelHomotopies_compl_ray M
  | succ j ih =>
    obtain ⟨i, hij⟩ : ∃ i : Fin k, (i : ℕ) = j := ⟨⟨j, hj⟩, rfl⟩
    subst hij
    set P := τ.prev M i with hP
    set Li := τ.L i with hLi
    set Ri := τ.R i with hRi
    have hPL := hgap.prev_add_le hM i
    have hLend : Li ∈ τ.ends := τ.mem_ends.2 ⟨i, Or.inl rfl⟩
    have hRend : Ri ∈ τ.ends := τ.mem_ends.2 ⟨i, Or.inr rfl⟩
    have hLR : Li + δ ≤ Ri := hgap.add_le hLend hRend (τ.lt i)
    set T := τ.built M ρ i with hT
    set U := (p '' T)ᶜ with hU
    have hUo : IsOpen U := (isClosed_image_built hp i).isOpen_compl
    -- where the new edge starts
    obtain ⟨A, hA, hAT, hAfar⟩ : ∃ A, P ≤ A ∧ Icc P A ⊆ T ∧ A < Li ∧
        ∀ u ∈ T, u ≤ A ∨ Li + δ - ρ ≤ u := by
      rcases τ.prev_eq_or_exists_lt M i with h | ⟨l, hl, h⟩
      · refine ⟨P, le_rfl, fun t ht => Or.inl (by rw [← h]; exact ht.2), by linarith [hgap.1],
          fun u hu => Or.inl ?_⟩
        rcases hu with hu | ⟨l, hl, -⟩
        · rw [hP, h]; exact hu
        · exfalso
          have := τ.le_prev (M := M) (τ.mem_ends.2 ⟨l, Or.inl rfl⟩) (τ.mono hl)
          rw [h] at this
          linarith [(hM.2 l).1]
      · refine ⟨P + ρ, by linarith, fun t ht => ?_, by linarith, fun u hu => ?_⟩
        · rcases h with h | h
          · exact Or.inr ⟨l, hl, Or.inl ⟨by linarith [ht.1, τ.prev_lt hM l], by linarith [ht.2]⟩⟩
          · exact Or.inr ⟨l, hl, Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
        · rcases (τ.thick_bounds hgap hM (by linarith) (built_subset_thick hρ.le i hu)).1 with
            h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
    obtain ⟨hAL, hAfar⟩ := hAfar
    set B := (ρ + η) / 2 with hB
    have hB1 : ρ < B := by linarith
    have hB2 : B < η := by linarith
    have hprohL : ∀ t ∈ Icc P (Li + B), t ∈ τ.prohibited M η := fun t ht =>
      Or.inr (Or.inr ⟨i, Or.inl ⟨by linarith [ht.1, hp.pos], by linarith [ht.2]⟩⟩)
    have hprohR : ∀ t ∈ Icc (Ri - B) (Ri + B), t ∈ τ.prohibited M η := fun t ht =>
      Or.inr (Or.inr ⟨i, Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    have hRfar : ∀ t, |t - Ri| ≤ B → t ∉ T := fun t ht hu => by
      linarith [le_abs_sub_R_of_mem_built hgap hM hρ.le hu]
    -- the edge
    have h₁ : HasRelHomotopies (U \ p '' Icc A (Li + ρ)) := by
      refine (ih (Nat.le_of_succ_le hj)).diff_arc hUo hp.contDiff (b := Li + ρ) (B := Li + B)
        (by linarith) (by linarith)
        ((injOn_edge hp hgap (i := i) (B := Li + B) (by linarith) (by linarith)).mono
          (Icc_subset_Icc hA le_rfl))
        (fun t ht => hp.deriv_ne_zero t (hprohL t ⟨hA.trans ht.1, ht.2⟩))
        (fun h => h ⟨A, hAT ⟨hA, le_rfl⟩, rfl⟩) fun t ht => ?_
      have htT : t ∉ T := fun hu => by
        rcases hAfar t hu with h | h <;> linarith [ht.1, ht.2]
      refine not_mem_image_built hp hρη.le htT ?_
      rintro u hu ⟨l, hl⟩
      by_cases htL : t = Li
      · rcases hl with ⟨-, h2⟩ | ⟨h1, h2⟩
        · exact τ.R_ne_L l i (h2 ▸ htL)
        · obtain rfl := τ.mono.injective (htL ▸ h2 : Li = τ.L l)
          exact hRfar u (by rw [h1, ← hRi, sub_self, abs_zero]; linarith) hu
      · refine not_mem_ends_of_mem_edge hgap (i := i) (by linarith [ht.1]) (by linarith [ht.2])
          htL ?_
        rcases hl with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact τ.mem_ends.2 ⟨l, Or.inr h2⟩
        · exact τ.mem_ends.2 ⟨l, Or.inl h2⟩
    have hUo₁ : IsOpen (U \ p '' Icc A (Li + ρ)) :=
      hUo.sdiff (isCompact_Icc.image hp.contDiff.continuous).isClosed
    -- a stub at the right end
    have hstub : ∀ t, t ≠ Ri → |t - Ri| ≤ B → t ∈ τ.prohibited M η ∧ t ∉ τ.ends := by
      intro t hne ht
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      refine ⟨hprohR t ⟨by linarith, by linarith⟩, fun he => ?_⟩
      rcases lt_or_gt_of_ne hne with h | h
      · linarith [hgap.add_le he hRend h]
      · linarith [hgap.add_le hRend he h]
    have hsingle : ∀ t, t ≠ Ri → |t - Ri| ≤ B → ∀ u, p u = p t → u = t := fun t hne ht u he =>
      hp.eq_of_apply_eq (hstub t hne ht).1 (hstub t hne ht).2 he
    have hinjR : InjOn p (Icc (Ri - B) (Ri + B)) := by
      intro t ht s hs he
      have ht' : |t - Ri| ≤ B := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hs' : |s - Ri| ≤ B := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      by_cases htR : t = Ri
      · by_cases hsR : s = Ri
        · rw [htR, hsR]
        · exact hsingle s hsR hs' t he
      · exact (hsingle t htR ht' s he.symm).symm
    have hRpt : p Ri ∈ p '' Icc A (Li + ρ) :=
      ⟨Li, ⟨hAL.le, by linarith⟩, hp.eq_pair i⟩
    have hnotstub : ∀ t, t ≠ Ri → |t - Ri| ≤ B → p t ∈ U \ p '' Icc A (Li + ρ) := by
      intro t hne ht
      constructor
      · rintro ⟨u, hu, he⟩
        exact hRfar t ht (hsingle t hne ht u he ▸ hu)
      · rintro ⟨u, hu, he⟩
        have hut := hsingle t hne ht u he
        linarith [hu.2, (abs_le.1 ht).1]
    have h₂ : HasRelHomotopies ((U \ p '' Icc A (Li + ρ)) \ p '' Icc Ri (Ri + ρ)) := by
      refine h₁.diff_arc hUo₁ hp.contDiff (b := Ri + ρ) (B := Ri + B) (by linarith) (by linarith)
        (hinjR.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun t ht => hp.deriv_ne_zero t (hprohR t ⟨by linarith [ht.1], ht.2⟩))
        (fun h => h.2 hRpt) fun t ht => ?_
      exact hnotstub t (ne_of_gt ht.1) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hUo₂ : IsOpen ((U \ p '' Icc A (Li + ρ)) \ p '' Icc Ri (Ri + ρ)) :=
      hUo₁.sdiff (isCompact_Icc.image hp.contDiff.continuous).isClosed
    set c : ℝ → ℝ × ℝ := fun t => p (2 * Ri - t) with hc
    have hcd : ContDiff ℝ ∞ c := hp.contDiff.comp (by fun_prop)
    have h₃ : HasRelHomotopies
        (((U \ p '' Icc A (Li + ρ)) \ p '' Icc Ri (Ri + ρ)) \ c '' Icc Ri (Ri + ρ)) := by
      refine h₂.diff_arc hUo₂ hcd (b := Ri + ρ) (B := Ri + B) (by linarith) (by linarith)
        (fun s hs t ht he => ?_) (fun t ht h0 => ?_) (fun h => h.2 ⟨Ri, ⟨le_rfl, by linarith⟩,
          by rw [hc]; congr 1; ring⟩) fun t ht => ?_
      · have := hinjR ⟨by linarith [hs.2], by linarith [hs.1]⟩
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ he
        linarith
      · refine hp.deriv_ne_zero (2 * Ri - t) (hprohR _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) ?_
        rw [show c = fun t => p (2 * Ri - t) from rfl, deriv_comp_const_sub] at h0
        exact neg_eq_zero.1 h0
      · have hne : 2 * Ri - t ≠ Ri := by linarith [ht.1]
        have habs : |2 * Ri - t - Ri| ≤ B := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine ⟨hnotstub _ hne habs, ?_⟩
        rintro ⟨u, hu, he⟩
        have := hsingle _ hne habs u he
        linarith [hu.1, ht.1]
    convert h₃ using 1
    rw [τ.built_succ, ← hT, ← hP, ← hLi, ← hRi]
    have hc' : c '' Icc Ri (Ri + ρ) = p '' Icc (Ri - ρ) Ri := by
      rw [show c = p ∘ fun t => 2 * Ri - t from rfl, image_comp, image_const_sub_Icc,
        show 2 * Ri - (Ri + ρ) = Ri - ρ by ring, show 2 * Ri - Ri = Ri by ring]
    have hedge : T ∪ Icc P (Li + ρ) = T ∪ Icc A (Li + ρ) := by
      refine Subset.antisymm (union_subset subset_union_left fun t ht => ?_)
        (union_subset_union_right _ (Icc_subset_Icc hA le_rfl))
      rcases le_or_gt t A with h | h
      · exact Or.inl (hAT ⟨ht.1, h⟩)
      · exact Or.inr ⟨h.le, ht.2⟩
    rw [← union_assoc, hedge, ← Icc_union_Icc_eq_Icc (show Ri - ρ ≤ Ri by linarith)
      (show Ri ≤ Ri + ρ by linarith), image_union, image_union, image_union, hc', hU]
    ext x
    simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
    tauto

/-- The prohibited parameters with infinity moved outwards are built or beyond the new bound. -/
theorem prohibited_subset_built (hgap : τ.IsGap M δ) (hρδ : ρ < δ) (hM : τ.Within M) {M' η' : ℝ}
    (hη' : η' ≤ ρ)
    (hM' : M + η' ≤ M') {t : ℝ} (ht : t ∈ τ.prohibited M' η') :
    t ∈ τ.built M ρ k ∨ M' - η' ≤ t := by
  rcases ht with ht | ht | ⟨i, ht | ht⟩
  · exact Or.inl (Or.inl (by linarith))
  · exact Or.inr ht
  · refine Or.inl ?_
    rcases le_or_gt (τ.prev M i) t with h | h
    · exact Or.inr ⟨i, i.2, Or.inl ⟨h, by linarith [ht.2]⟩⟩
    · rcases τ.prev_eq_or_exists_lt M i with h' | ⟨j, -, h'⟩
      · exact Or.inl (by linarith)
      · -- just below the end of an earlier chord
        have hend : τ.prev M i ∈ τ.ends := τ.mem_ends.2 ⟨j, h'⟩
        have hlt := (τ.prev_eq_or M i).resolve_left (by linarith [(hM.mem_Ioo hend).1])
        have h1 : τ.prev M i ≤ τ.prev M' i := τ.le_prev hlt.1 hlt.2
        have htlow : τ.prev M i - ρ ≤ t := by linarith [ht.1]
        rcases h' with h' | h'
        · rcases le_or_gt (τ.prev M j) t with h'' | h''
          · exact Or.inr ⟨j, j.2, Or.inl ⟨h'', by linarith⟩⟩
          · exfalso
            linarith [hgap.prev_add_le hM j]
        · exact Or.inr ⟨j, j.2, Or.inr ⟨by linarith, by linarith⟩⟩
  · exact Or.inl (Or.inr ⟨i, i.2, Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)

/-- Near a built parameter all parameters are in the thickening. -/
theorem built_subset_interior_thick {ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ < ρ') (j : ℕ) :
    τ.built M ρ j ⊆ interior (τ.thick M ρ' j) := by
  intro t ht
  refine mem_interior.2 ⟨Ioo (t - (ρ' - ρ)) (t + (ρ' - ρ)), fun u hu => ?_, isOpen_Ioo,
    ⟨by linarith, by linarith⟩⟩
  rcases ht with ht | ⟨i, hi, ht | ht⟩
  · exact Or.inl (by linarith [hu.2])
  · exact Or.inr ⟨i, hi, Or.inl ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩⟩
  · exact Or.inr ⟨i, hi, Or.inr ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩⟩

/-- The chord ends are built once all chords are. -/
theorem mem_built_of_mem_ends (hM : τ.Within M) (hρ : 0 ≤ ρ) {t : ℝ} (ht : t ∈ τ.ends) :
    t ∈ τ.built M ρ k := by
  obtain ⟨i, rfl | rfl⟩ := τ.mem_ends.1 ht
  · exact Or.inr ⟨i, i.2, Or.inl ⟨(τ.prev_lt hM i).le, by linarith⟩⟩
  · exact Or.inr ⟨i, i.2, Or.inr ⟨by linarith, by linarith⟩⟩

/-- The point of a parameter off the built set is off the tree. -/
theorem apply_not_mem_tree (hp : IsDescPlane τ ε M η p) (hρ : 0 ≤ ρ) (hρη : ρ ≤ η) {t : ℝ}
    (ht : t ∉ τ.built M ρ k) : p t ∉ p '' τ.built M ρ k := by
  refine not_mem_image_built hp hρη ht fun u _ ⟨l, hl⟩ => ht ?_
  refine mem_built_of_mem_ends hp.within hρ ?_
  rcases hl with ⟨-, h⟩ | ⟨-, h⟩
  · exact τ.mem_ends.2 ⟨l, Or.inr h⟩
  · exact τ.mem_ends.2 ⟨l, Or.inl h⟩

/-- **Moving the free arcs.**  Two curves of descending diagrams that agree near the prohibited
tree are connected. -/
theorem connected_of_eqOn_thick (hp : IsDescPlane τ ε M η p) (hq : IsDescPlane τ ε M η q)
    (hgap : τ.IsGap M δ) (hηδ : 2 * η < δ) (hρ : 0 < ρ) (hρη : ρ ≤ η)
    (h : EqOn p q (τ.thick M ρ k)) : Connected τ ε p q := by
  have hM := hp.within
  set σ := ρ / 2 with hσ
  have hσ0 : 0 < σ := half_pos hρ
  have hση : σ < η := by linarith
  set T := τ.built M σ k with hT
  set U := (p '' T)ᶜ with hU
  have hbt : T ⊆ τ.thick M ρ k :=
    (built_subset_thick hσ0.le k).trans (τ.thick_mono (by linarith) k)
  have hqT : q '' T = p '' T := (EqOn.image_eq (h.mono hbt)).symm
  set F := closure (τ.thick M ρ k)ᶜ ∩ Icc (-M) M with hF
  have hFc : IsCompact F := isCompact_Icc.inter_left isClosed_closure
  have hFT : F ⊆ Tᶜ := fun t ht hT' => by
    have h1 : t ∈ (interior (τ.thick M ρ k))ᶜ := by rw [← closure_compl]; exact ht.1
    exact h1 (built_subset_interior_thick hσ0.le (by linarith) k hT')
  obtain ⟨K, hKc, hFK, hKT⟩ := exists_compact_between hFc (τ.isClosed_built M σ k).isOpen_compl hFT
  have heq : ∀ t, t ∉ F → p t = q t := by
    intro t ht
    by_cases h1 : t ∈ τ.thick M ρ k
    · exact h h1
    · have h2 : M ≤ |t| := by
        by_contra hc
        exact ht ⟨subset_closure h1, abs_le.1 (le_of_not_ge hc)⟩
      rw [hp.eq_axis t h2, hq.eq_axis t h2]
  have hmem : ∀ t ∈ K, p t ∈ U ∧ q t ∈ U := fun t ht =>
    ⟨apply_not_mem_tree hp hσ0.le hση.le (hKT ht),
      by rw [hU, ← hqT]; exact apply_not_mem_tree hq hσ0.le hση.le (hKT ht)⟩
  obtain ⟨H, hH, hH0, hH1, hfix, hHU⟩ := hasRelHomotopies_compl_built hp hgap hηδ hσ0 hση le_rfl
    p q K F hp.contDiff hq.contDiff hKc hFc.isClosed hFK hmem heq
  set G : ℝ → ℝ → ℝ × ℝ := fun s t => H (Real.smoothTransition s) t with hG
  -- the new bound lies beyond the motion
  obtain ⟨B, hB⟩ :=
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hFc).image hH.continuous).isBounded.exists_norm_le
  set M' := max M B + η + 1 with hM'
  have hMM' : M + η + 1 ≤ M' := by linarith [le_max_left M B]
  have hBM' : B + η + 1 ≤ M' := by linarith [le_max_right M B]
  set η' := min σ η with hη'
  have hη'0 : 0 < η' := lt_min hσ0 hp.pos
  have hGsm : ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 x.2 :=
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have houtF : ∀ t, t ∉ F → ∀ s, G s t = p t := fun t ht s => hfix _ t ht
  have hderF : ∀ t, t ∉ F → ∀ s, deriv (G s) t = deriv p t := fun t ht s =>
    Filter.EventuallyEq.deriv_eq ((hFc.isClosed.isOpen_compl.eventually_mem ht).mono
      fun u hu => houtF u hu s)
  have hfar : ∀ t, M < |t| → t ∉ F := fun t ht hF' => by
    linarith [abs_le.2 hF'.2]
  have hTF : ∀ t ∈ T, t ∉ F := fun t ht hF' => hFT hF' ht
  have hfam : IsDescFamily τ ε M' η' G := by
    refine ⟨hGsm, fun s => ⟨contDiff_family_slice hGsm s, hη'0, hM.mono (by linarith [hp.pos]),
      fun t ht => ?_, fun i => ?_, fun i => ?_, fun t ht u hu => ?_, fun t ht => ?_⟩⟩
    · rw [houtF t (hfar t (by linarith [hp.pos])) s]
      exact hp.eq_axis t (by linarith [hp.pos])
    · rw [houtF _ (hTF _ (mem_built_of_mem_ends hM hσ0.le (τ.mem_ends.2 ⟨i, Or.inl rfl⟩))) s,
        houtF _ (hTF _ (mem_built_of_mem_ends hM hσ0.le (τ.mem_ends.2 ⟨i, Or.inr rfl⟩))) s]
      exact hp.eq_pair i
    · rw [hderF _ (hTF _ (mem_built_of_mem_ends hM hσ0.le (τ.mem_ends.2 ⟨i, Or.inl rfl⟩))) s,
        hderF _ (hTF _ (mem_built_of_mem_ends hM hσ0.le (τ.mem_ends.2 ⟨i, Or.inr rfl⟩))) s]
      exact hp.sign_pos i
    · have hst : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
      rcases prohibited_subset_built hgap (by linarith) hM (min_le_left σ η)
        (by linarith [min_le_right σ η]) ht with htT | htM
      · rw [houtF t (hTF t htT) s] at hu
        by_cases huF : u ∈ F
        · exact absurd ⟨t, htT, hu.symm⟩
            (hHU (Real.smoothTransition s) u (interior_subset (hFK huF)))
        · rw [houtF u huF s] at hu
          exact hp.unique t (τ.built_subset_prohibited hp.pos.le hση.le k htT) u hu
      · have htpos : max M B < t := by
          linarith [min_le_right σ η]
        have htM' : M < |t| := (le_max_left M B).trans_lt (htpos.trans_le (le_abs_self t))
        rw [houtF t (hfar t htM') s] at hu
        by_cases huF : u ∈ F
        · exfalso
          have h1 := hB _ ⟨(Real.smoothTransition s, u), ⟨hst, huF⟩, rfl⟩
          change ‖G s u‖ ≤ B at h1
          rw [hu, hp.eq_axis t htM'.le, Prod.norm_def] at h1
          have h2 : |t| ≤ B := (le_max_left _ _).trans h1
          linarith [le_abs_self t, le_max_right M B]
        · rw [houtF u huF s] at hu
          refine hp.unique t (Or.inr (Or.inl ?_)) u hu
          linarith [le_max_left M B, hp.pos]
    · have htF : t ∉ F := by
        rcases prohibited_subset_built hgap (by linarith) hM (min_le_left σ η)
          (by linarith [min_le_right σ η]) ht with htT | htM
        · exact hTF t htT
        · exact hfar t (by linarith [le_abs_self t, min_le_right σ η, le_max_left M B])
      rw [hderF t htF s]
      refine hp.deriv_ne_zero t ?_
      rcases prohibited_subset_built hgap (by linarith) hM (min_le_left σ η)
        (by linarith [min_le_right σ η]) ht with htT | htM
      · exact τ.built_subset_prohibited hp.pos.le hση.le k htT
      · exact Or.inr (Or.inl (by linarith [min_le_right σ η, le_max_left M B, hp.pos]))
  refine Relation.EqvGen.rel _ _ ⟨M', η', G, hfam, fun t => ?_, fun t => ?_⟩
  · simp [hG, Real.smoothTransition.zero_of_nonpos le_rfl, hH0]
  · simp [hG, hH1]

end Descending
