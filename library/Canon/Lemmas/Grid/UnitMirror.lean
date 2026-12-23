/-
The grid complex of the reflected diagram with all variables one is the dual complex.
-/
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.UnitQuotient
import Canon.Lemmas.GridConcordance.Mirror.RectReflect
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.Homology.LevelDuality
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# All variables equal to one and the mirror image

With all variables equal to one the chains are combinations of grid states, the weight of a state
is `(t / 2) A - M / 2`, and empty rectangles do not see the markings.  For a knot the reflection
in a vertical line transposes the differential and takes the weight `w` to
`(n - 1) (1 - t) / 2 - w`.  So the least level of a class of the reflected diagram is that constant
less the least level of all classes of the diagram.

## Main results

* `Grid.Diagram.unitDiff_univ_reflectCols`: the differential is transposed.
* `Grid.Diagram.hasClassBelowLevel_reflectCols_iff`: the levels of the mirror image.

This file contains lemmas and auxiliary definitions for them only.
-/

open MvPolynomial Finset Module

namespace Grid.Diagram

variable {n m : ℕ}

instance : IsEmpty {i : Fin n // i ∉ (univ : Finset (Fin n))} :=
  ⟨fun i => i.2 (mem_univ _)⟩

/-- The grid states as a basis over the field of the chains with all variables one. -/
noncomputable def unitBasis (n : ℕ) :
    Basis (Equiv.Perm (Fin n)) (ZMod 2) (UnitChains n univ) :=
  Basis.ofRepr (Finsupp.mapRange.linearEquiv (isEmptyAlgEquiv (ZMod 2) _).toLinearEquiv)

/-- The coordinates are the constant coefficients. -/
theorem unitBasis_repr (v : UnitChains n univ) (x : Equiv.Perm (Fin n)) :
    (unitBasis n).repr v x = constantCoeff (v x) := by
  obtain ⟨r, hr⟩ := (isEmptyAlgEquiv (ZMod 2) _).symm.surjective (v x)
  show isEmptyAlgEquiv (ZMod 2) _ (v x) = _
  rw [← hr, AlgEquiv.apply_symm_apply, isEmptyAlgEquiv_symm_apply, constantCoeff_C]

/-- The basis vectors are the states. -/
theorem unitBasis_apply (x : Equiv.Perm (Fin n)) : unitBasis n x = Finsupp.single x 1 := by
  refine (unitBasis n).repr.injective (Finsupp.ext fun y => ?_)
  rw [Basis.repr_self, unitBasis_repr, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- The levels of the chains with all variables one, by coordinates. -/
theorem mem_weightLevel_univ_iff (G : Diagram n) (t s : ℝ) (v : UnitChains n univ) :
    v ∈ G.weightLevel t univ s ↔ ∀ x, (unitBasis n).repr v x ≠ 0 →
      t / 2 * (G.totalAlexander x : ℝ) - (G.maslov x : ℝ) / 2 ≤ s := by
  refine forall_congr' fun x => ?_
  simp only [unitBasis_repr, MvPolynomial.mem_support_iff, constantCoeff_eq, unitWeight,
    univ_eq_empty, sum_empty, mul_zero, add_zero]
  exact ⟨fun h hx => h 0 hx, fun h a ha => h (by rwa [Subsingleton.elim a 0] at ha)⟩

/-- The coefficient of `y` in the differential of `x` with all variables one is the number of
empty rectangles from `x` to `y`. -/
theorem unitDiff_univ_repr (G : Diagram n) (x y : Equiv.Perm (Fin n)) :
    (unitBasis n).repr (G.unitDiff univ (Finsupp.single x 1)) y =
      ((univ.filter fun r : EmptyRectB n => r.src = x ∧ r.tgt = y).card : ZMod 2) := by
  rw [unitBasis_repr, unitDiff, LinearMap.restrictScalars_apply, coeffsMap,
    Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_apply, differential,
    Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply, map_sum, map_sum,
    ← filter_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp [setOne]

/-- **The differential with all variables one of the reflected diagram is the transpose.** -/
theorem unitDiff_univ_reflectCols (G : Diagram (m + 1)) (x y : Equiv.Perm (Fin (m + 1))) :
    (unitBasis (m + 1)).repr ((GridConcordance.reflectCols G).unitDiff univ
        (Finsupp.single (GridConcordance.reflectState m y) 1)) (GridConcordance.reflectState m x) =
      (unitBasis (m + 1)).repr (G.unitDiff univ (Finsupp.single x 1)) y := by
  rw [unitDiff_univ_repr, unitDiff_univ_repr]
  refine congrArg Nat.cast (card_equiv (GridConcordance.reflectRectEquiv m).symm fun r => ?_)
  simp only [mem_filter, mem_univ, true_and]
  change r.src = _ ∧ r.tgt = _ ↔
    (GridConcordance.reflectRect r).src = x ∧ (GridConcordance.reflectRect r).tgt = y
  rw [← (GridConcordance.reflectState m).symm_apply_eq,
    ← (GridConcordance.reflectState m).symm_apply_eq]
  exact and_comm

/-- **The levels of the mirror image**, all variables equal to one: for a knot diagram the
reflected diagram has a class below `(n - 1) (1 - t) / 2 - s` exactly if the classes of the
diagram are below no level less than `s`. -/
theorem hasClassBelowLevel_reflectCols_iff (G : Diagram n) (hn : 0 < n)
    (hG : ∀ i j, G.comp i = G.comp j) (t s : ℝ) :
    Homology.HasClassBelowLevel ((GridConcordance.reflectCols G).unitDiff univ)
        ((GridConcordance.reflectCols G).weightLevel t univ) (((n : ℝ) - 1) * ((1 - t) / 2) - s) ↔
      ∀ s', s' < s →
        ¬ Homology.SpannedBelowLevel (G.unitDiff univ) (G.weightLevel t univ) s' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set G' := GridConcordance.reflectCols G
  refine Homology.hasClassBelowLevel_transpose_iff (unitBasis _)
    ((unitBasis _).reindex (GridConcordance.reflectState m).symm)
    (fun x y => ?_) (fun v => ?_) (G.mem_weightLevel_univ_iff t) (fun r v => ?_) s
  · rw [Basis.repr_reindex_apply, Basis.reindex_apply, Equiv.symm_symm, unitBasis_apply,
      unitBasis_apply, unitDiff_univ_reflectCols]
  · show coeffsMap _ (G.differential (ZMod 2) fun _ => 1)
      (coeffsMap _ (G.differential (ZMod 2) fun _ => 1) v) = 0
    rw [← LinearMap.comp_apply, ← coeffsMap_comp,
      G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide), coeffsMap_zero,
      LinearMap.zero_apply]
  · rw [mem_weightLevel_univ_iff]
    refine (GridConcordance.reflectState m).symm.forall_congr_left.trans
      (forall_congr' fun x => ?_)
    rw [Basis.repr_reindex_apply, Equiv.symm_symm, GridConcordance.maslov_reflectState G G' rfl,
      GridConcordance.totalAlexander_reflectState G G' rfl rfl hG]
    refine imp_congr_right fun _ => ?_
    push_cast
    constructor <;> intro h <;> linarith

end Grid.Diagram
