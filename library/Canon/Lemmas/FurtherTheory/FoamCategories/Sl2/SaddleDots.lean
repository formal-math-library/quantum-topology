/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FoamBasis
import Canon.Lemmas.FoamCategories.Sl2.WebHom

/-!
# Dots at a saddle

A saddle between two uprights labelled `1` kills the sum of the dots of the two uprights, and
followed by the opposite saddle it is their difference.  Dots on different uprights are independent,
even if the parameter vanishes, so no multiple of a saddle but `0` is `0`.

* `FurtherTheory.FreeFoam.dots_mul_create_mem`, `FurtherTheory.FreeFoam.annihilate_mul_dots_mem`:
  the sum of the dots.
* `FurtherTheory.FreeFoam.smul_dots_notMem`: dots on two uprights are independent.
* `FurtherTheory.FreeFoam.smul_create_notMem`, `FurtherTheory.FreeFoam.smul_annihilate_notMem`: no
  multiple of a saddle vanishes.
* `FurtherTheory.FreeFoam.eq_zero_of_odd`: the foams from an identity web to itself have even
  degrees.
-/

open CategoryTheory PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {ℓ : Labels m} {n : ℤ}

/-- Below a rung between uprights labelled `1` the sum of the dots of the two uprights vanishes. -/
theorem dots_rung_mem (a : Step m) (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) :
    foamCell (some ℓ) [.single a] (.dot a.source) [] +
        foamCell (some ℓ) [.single a] (.dot a.target) [] ∈
      foamIdeal (some ℓ) [.single a] [.single a] := by
  convert sub_mem
    (mem_foamIdeal (Or.inr (Or.inl (.dot_slide_target a ℓ rfl ht)))
      (add_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))
    (mem_of_isotopy (.dot_source a ℓ rfl hs ·)
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))) using 1
  abel

/-- The same below two opposite rungs. -/
theorem dots_rungs_mem (a : Step m) (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) :
    foamCell (some ℓ) [.single a, .single a.reverse] (.dot a.source) [] +
        foamCell (some ℓ) [.single a, .single a.reverse] (.dot a.target) [] ∈
      foamIdeal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  have h := whisk_mem_ideal (R := relations) [Rung.single a] [] (a := some ℓ)
    (dots_rung_mem (ℓ := ℓ) a.reverse (by rwa [a.source_reverse]) (by rwa [a.target_reverse]))
  have e (j : Fin m) :=
    whisk_foamCell (x := some ℓ) [Rung.single a] [] [.single a.reverse] (.dot j) []
  simp only [wordAct_nil] at e
  rw [a.source_reverse, a.target_reverse, add_comm, map_add, e, e] at h
  exact h

/-- **The saddle that creates two rungs** between uprights labelled `1` kills the sum of the dots of
the two uprights. -/
theorem dots_mul_create_mem (a : Step m) (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) :
    (foamCell (some ℓ) [] (.dot a.source) [] + foamCell (some ℓ) [] (.dot a.target) []) *
        foamCell (some ℓ) [] (.create a) [] ∈
      foamIdeal (some ℓ) [] [.single a, .single a.reverse] := by
  have hc : foamCell (some ℓ) [] (.create a) [] ∈
      foamCells (some ℓ) [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hi (j : Fin m) : foamCell (some ℓ) [] (.create a) [] *
      foamCell (some ℓ) [.single a, .single a.reverse] (.dot j) [] -
        foamCell (some ℓ) [] (.dot j) [] * foamCell (some ℓ) [] (.create a) [] ∈
      foamIdeal (some ℓ) [] [.single a, .single a.reverse] :=
    mem_foamIdeal (Or.inl (.interchange (.create a) (.dot j) []))
      (sub_mem (mul_mem_cells hc (foamCell_mem_of_eq rfl rfl))
        (mul_mem_cells (foamCell_mem_of_eq rfl rfl) hc))
  rw [← Submodule.neg_mem_iff]
  convert sub_mem (add_mem (hi a.source) (hi a.target))
    (mul_mem_ideal_of_mem_cells' hc (dots_rungs_mem a hs ht)) using 1
  noncomm_ring

/-- **The saddle that annihilates two rungs** between uprights labelled `1` is killed by the sum of
the dots of the two uprights. -/
theorem annihilate_mul_dots_mem (a : Step m) (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) :
    foamCell (some ℓ) [] (.annihilate a) [] *
        (foamCell (some ℓ) [] (.dot a.source) [] + foamCell (some ℓ) [] (.dot a.target) []) ∈
      foamIdeal (some ℓ) [.single a, .single a.reverse] [] := by
  have hc : foamCell (some ℓ) [] (.annihilate a) [] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have hi (j : Fin m) : foamCell (some ℓ) [] (.annihilate a) [] * foamCell (some ℓ) [] (.dot j) [] -
      foamCell (some ℓ) [.single a, .single a.reverse] (.dot j) [] *
        foamCell (some ℓ) [] (.annihilate a) [] ∈
      foamIdeal (some ℓ) [.single a, .single a.reverse] [] :=
    mem_foamIdeal (Or.inl (.interchange (.annihilate a) (.dot j) []))
      (sub_mem (mul_mem_cells hc (foamCell_mem_of_eq rfl rfl))
        (mul_mem_cells (foamCell_mem_of_eq rfl rfl) hc))
  convert add_mem (add_mem (hi a.source) (hi a.target))
    (mul_mem_ideal_of_mem_cells (dots_rungs_mem a hs ht) hc) using 1
  noncomm_ring

/-- A dot is the product of the dots on a set with one element. -/
theorem dotProd_singleton (x : Option (Labels m)) (j : Fin m) :
    dotProd x (List.finRange m) {j} = foamCell x [] (.dot j) [] := by
  simp [dotProd, List.filter_eq,
    List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange j)]

/-- **The dots on two uprights** labelled `1` are independent. -/
theorem smul_dots_notMem {i j : Fin m} (hij : i ≠ j) (hi : ℓ i = 1) (hj : ℓ j = 1) (hn : n ≠ 0)
    (k : ℤ) : n • foamCell (some ℓ) [] (.dot i) [] + k • foamCell (some ℓ) [] (.dot j) [] ∉
      zeroIdeal (some ℓ) [] [] := by
  classical
  intro h
  let s (i : Fin m) (hi : ℓ i = 1) : {S : Finset (Fin m) // ∀ j ∈ S, ℓ j = 1} := ⟨{i}, by simp [hi]⟩
  have hne : s i hi ≠ s j hj := fun e => hij (by simpa [s] using e)
  have h0 := (isFoamBasis_dotProd ℓ).eq_zero (Pi.single (s i hi) n + Pi.single (s j hj) k) (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simpa only [s, dotProd_singleton] using h)
  exact hn (by simpa [hne] using congrFun h0 (s i hi))

/-- No multiple of the two saddles between uprights labelled `1`, one after the other, vanishes. -/
theorem smul_create_mul_annihilate_notMem (a : Step m) (hs : ℓ a.source = 1) (ht : ℓ a.target = 1)
    (hn : n ≠ 0) : n • (foamCell (some ℓ) [] (.create a) [] *
      foamCell (some ℓ) [] (.annihilate a) []) ∉ zeroIdeal (some ℓ) [] [] := by
  have hl : ℓ a.left = 1 ∧ ℓ a.right = 1 := by
    unfold Step.source at hs
    unfold Step.target at ht
    split_ifs at hs ht <;> exact ⟨by assumption, by assumption⟩
  intro h
  have hmem : foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [] (.annihilate a) [] -
      (foamCell (some ℓ) [] (.dot a.right) [] - foamCell (some ℓ) [] (.dot a.left) []) ∈
        foamIdeal (some ℓ) [] [] :=
    mem_foamIdeal (Or.inr (Or.inl (.saddle a ℓ rfl hs ht)))
      (sub_mem (mul_mem_cells (foamCell_mem_of_eq (t := [.single a, .single a.reverse]) rfl rfl)
        (foamCell_mem_of_eq rfl rfl))
        (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))
  refine smul_dots_notMem (i := a.right) (j := a.left)
    (by simp [Step.left, Step.right]) hl.2 hl.1 hn (-n) ?_
  have := sub_mem h (Submodule.smul_mem _ n (foamIdeal_le_zeroIdeal hmem))
  rwa [← smul_sub, sub_sub_cancel, smul_sub, sub_eq_add_neg, ← neg_smul] at this

/-- No multiple of the saddle that creates two rungs between uprights labelled `1` vanishes. -/
theorem smul_create_notMem (a : Step m) (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) (hn : n ≠ 0) :
    n • foamCell (some ℓ) [] (.create a) [] ∉
      zeroIdeal (some ℓ) [] [.single a, .single a.reverse] := fun h =>
  smul_create_mul_annihilate_notMem a hs ht hn (by
    rw [← smul_mul_assoc]
    exact mul_mem_ideal_of_mem_cells h (foamCell_mem_of_eq rfl rfl))

/-- No multiple of the saddle that annihilates two rungs between uprights labelled `1` vanishes. -/
theorem smul_annihilate_notMem (a : Step m) (hs : ℓ a.source = 1) (ht : ℓ a.target = 1)
    (hn : n ≠ 0) : n • foamCell (some ℓ) [] (.annihilate a) [] ∉
      zeroIdeal (some ℓ) [.single a, .single a.reverse] [] := fun h =>
  smul_create_mul_annihilate_notMem a hs ht hn (by
    rw [← mul_smul_comm]
    exact mul_mem_ideal_of_mem_cells' (foamCell_mem_of_eq rfl rfl) h)

/-- There are no foams of odd degree from an identity web to itself but `0`. -/
theorem eq_zero_of_odd {t t' : ℤ} (h : Odd (t - t'))
    (g : (FoamZero.web [] t rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
      FoamZero.web [] t' rfl) : g = 0 := by
  funext p q
  obtain ⟨e⟩ := (isFoamBasis_dotProd ℓ).nonempty_deg_equiv
    (f := 𝟙 (PresentedBicategory.mk (some ℓ) : FoamZeroDiagrams m)) (g := 𝟙 _) (t - t')
  have : IsEmpty {S : {S : Finset (Fin m) // ∀ j ∈ S, ℓ j = 1} // 2 * (S.1.card : ℤ) = t - t'} :=
    ⟨fun S => by
      obtain ⟨k, hk⟩ := h
      have := S.2
      omega⟩
  exact e.injective (Subsingleton.elim _ _)

end FurtherTheory.FreeFoam
