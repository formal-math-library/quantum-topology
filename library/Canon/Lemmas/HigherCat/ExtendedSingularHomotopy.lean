import Canon.Lemmas.CobordismLow.PairingHomotopy
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopic maps on extended singular complexes

The edge of the extended singular complex of the unit interval from `0` to `1` turns a homotopy
of maps of spaces into one of the maps of extended singular complexes.

## Main results

* `HigherCat.extSing.homotopyClass_map_eq`: homotopic maps have the same class.
* `HigherCat.extSing.isWeakEquivalence_map`: a homotopy equivalence gives a weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval

namespace HigherCat

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- Homotopic maps induce maps of extended singular complexes with the same homotopy class. -/
theorem extSing.homotopyClass_map_eq {f g : C(A, B)} (h : f.Homotopic g) :
    HomotopyClass.mk (extSing.map f) = HomotopyClass.mk (extSing.map g) := by
  obtain ⟨H⟩ := h
  obtain ⟨ε, hε₀, hε₁⟩ := (extSing.exists_edge_iff_joined (0 : I) 1).2
    ⟨⟨⟨id, continuous_id⟩, rfl, rfl⟩⟩
  have e : SSet.Edge (X := ContinuousMap.yonedaPresheaf extSimplexTop I)
      (ContinuousMap.const _ 0) (ContinuousMap.const _ 1) :=
    SSet.Edge.mk ε ((extSing_δ_one_edge ε).trans (congrArg (ContinuousMap.const _) hε₀))
      ((extSing_δ_zero_edge ε).trans (congrArg (ContinuousMap.const _) hε₁))
  have key := HomotopyClass.mk_comp_congr_left
    (CobordismLow.mk_lift_const_eq_of_edge (X := ContinuousMap.yonedaPresheaf extSimplexTop A) e)
    ((extSing.prodIso A I).inv ≫ extSing.map (H.toContinuousMap.comp ContinuousMap.prodSwap))
  refine (congrArg HomotopyClass.mk ?_).trans (key.trans (congrArg HomotopyClass.mk ?_))
  · ext k x
    exact ContinuousMap.ext fun s => (H.apply_zero _).symm
  · ext k x
    exact ContinuousMap.ext fun s => H.apply_one _

/-- A homotopy equivalence induces a weak homotopy equivalence of extended singular complexes. -/
theorem extSing.isWeakEquivalence_map (e : ContinuousMap.HomotopyEquiv A B) :
    IsWeakEquivalence (extSing.map e.toFun) :=
  isWeakEquivalence_of_homotopyInverse _ (extSing.map e.invFun)
    ((congrArg HomotopyClass.mk (extSing.map_comp _ _).symm).trans
      ((extSing.homotopyClass_map_eq e.left_inv).trans (congrArg HomotopyClass.mk extSing.map_id)))
    ((congrArg HomotopyClass.mk (extSing.map_comp _ _).symm).trans
      ((extSing.homotopyClass_map_eq e.right_inv).trans (congrArg HomotopyClass.mk extSing.map_id)))

end HigherCat
