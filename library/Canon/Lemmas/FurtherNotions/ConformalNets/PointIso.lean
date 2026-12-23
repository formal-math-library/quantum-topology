/-
A defect of functions is isomorphic to the functions on its points.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.PointFusion
import Canon.Lemmas.ConformalNet.Dual.DefectIso

/-!
# Isomorphisms of defects of functions

The points of a defect of functions may be listed in any order.

## Main definitions

* `FurtherNotions.ConformalNets.pointIso`: the isomorphism with the functions on the listed points.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions.ConformalNets

variable {A B : Net} {S T : Type} [DecidableEq S] {D : BicolouredNet A B} {t : T → DefectPoint D}

/-- **A defect of functions is isomorphic to the functions on its points**, listed by a
bijection. -/
def pointIso (ht : IsPointDefect t) (e : S ≃ T) {a : S → NetPoint A} {b : S → NetPoint B}
    (ha : ∀ i, (t (e i)).white = a i) (hb : ∀ i, (t (e i)).black = b i) :
    DefectIso D (functionDefect a b) where
  hom I := restrictDefect (fun i => t (e i)) I
  bijective I := by
    refine ⟨fun x y h => (ht.coordinates I).ext fun i => ?_, fun y => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact (value_restrictDefect _ I x i).symm.trans ((congrArg (SubsetNet.value i) h).trans
        (value_restrictDefect (fun i => t (e i)) I y i))
    · obtain ⟨x, hx⟩ := (ht.coordinates I).exists_eq (fun i => SubsetNet.value (e.symm i) y) ‖y.1‖
        fun i => norm_character_le _ y
      exact ⟨x, isCoordinates_value.ext fun i => (value_restrictDefect _ I x i).trans
        ((hx (e i)).trans (congrArg (fun j => SubsetNet.value j y) (e.symm_apply_apply i)))⟩
  natural f x := restrictDefect_map _ f x
  natural_white g x := restrictDefect_white ha g x
  natural_black g x := restrictDefect_black hb g x

end FurtherNotions.ConformalNets
