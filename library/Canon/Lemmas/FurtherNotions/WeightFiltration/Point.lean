/-
The point as a variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.Extension
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Basic

/-!
# The point as a variety

## Main definitions

* `FurtherNotions.WeightFiltration.pointVariety`: the point as a smooth projective variety.
* `FurtherNotions.WeightFiltration.overPoint S r`: a smooth projective variety in every level, over the
  point.
* `FurtherNotions.WeightFiltration.complexPoint`: the point as a complex variety.
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial Set

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- The point, as a smooth projective variety. -/
def pointVariety : SmoothProjectiveVariety where
  dim := 0
  codimFst := 0
  codimSnd := 0
  points := pointPair
  isZariskiClosed := isZariskiClosedPair_univ
  isNonsingular A hA := ⟨univ, 0, 0, isOpen_univ, mem_univ A, contDiffOn_const,
    fun _ _ => Function.surjective_to_subsingleton _, by
      ext B
      simp [Subsingleton.elim B A, hA]⟩

/-- A smooth projective variety in every level, with identity faces, over the point. -/
def overPoint (S : SmoothProjectiveVariety) (r : ℕ) : SmoothTruncation pointPair r where
  obj _ := S
  face _ _ _ := id
  isRegular_face _ _ _ := isRegularPairMap_inclusion subset_rfl
  continuous_face _ _ _ := continuous_id
  face_face _ _ _ _ _ _ := rfl
  toBase _ _ := point
  isRegular_toBase _ := isRegularPairMap_pointPair _
  continuous_toBase _ := continuous_const
  toBase_face _ _ _ _ := rfl

/-- The point, as a complex variety: all functions on it are regular. -/
def complexPoint : ComplexVariety Unit :=
  .ofRegularAt (R := fun _ _ => True) (by
    refine ⟨{univ}, finite_singleton _, sUnion_singleton _, ?_⟩
    rintro _ rfl
    refine ⟨0, 0, isOpen_univ, .of_subsingleton _, ⟨∅, ?_⟩, fun x _ z => ?_⟩
    · ext v
      simp [Subsingleton.elim v 0]
    · exact iff_of_true trivial ⟨C (z x), 1, by simp, fun y _ => by simp⟩)

end FurtherNotions.WeightFiltration
