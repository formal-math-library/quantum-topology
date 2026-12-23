/-
The ratio of classes of realised extensions and the official twists.
-/
import Canon.Lemmas.TensorCat.GradedExtension.RatioClass

/-!
# The ratio of classes of realised extensions

The proofs attach to two realised extensions `R` and `R'` of one lift the class in `H³(G, k^×)` of
their ratio, `TensorCat.RealisedExtension.ratioClass`.  It depends only on the equivalence classes
of `R` and `R'`, which gives `TensorCat.RealisationClass.ratio`.  Officially `R'` is the twist of
`R` by a class `x`, `TensorCat.RealisedExtension.IsTwist x R R'`.  The theorem
`TensorCat.RealisedExtension.isTwist_iff_ratioClass_eq` says that `x` is then the class of the
ratio, and the theorem here says the same of equivalence classes.

## Main results

* `Published2.Links.GradedExtension.ratio_mk_eq_iff`: the ratio of the classes of `R` and `R'` is
  `x` exactly when `R'` is the twist of `R` by `x`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v₁ u₁

namespace Published2.Links.GradedExtension

variable {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, w, w + 1} k}
  [Simple (𝟙_ C.carrier)] {G : Type w} [Group G] [Finite G]
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- Let `G` be a finite group.  The ratio of the equivalence classes of two realised extensions `R`
and `R'` is the class `x` exactly when `R'` is officially the twist of `R` by `x`. -/
theorem ratio_mk_eq_iff (R R' : RealisedExtension S T) (x : groupCohomology (unitsModule k G) 3) :
    RealisationClass.ratio (RealisationClass.mk R) (RealisationClass.mk R') = x ↔
      RealisedExtension.IsTwist x R R' :=
  RealisedExtension.isTwist_iff_ratioClass_eq.symm

end Published2.Links.GradedExtension
