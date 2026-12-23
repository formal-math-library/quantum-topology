import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint
import Canon.Lemmas.DerivedGeometry.ClassicalStacks
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineScheme
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.AlgebraicPointsLifts
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SmoothAffineComparison
import Canon.Lemmas.LanglandsSpectral.LS.SplitPredicates
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.PicardCoordinates

/-!
# Deformations of points of an extension of the ground field

The derived stack of an affine scheme has an initial point.  So the points of the derived stack of
the spectrum of an algebraic extension `K` of the ground field are corepresented by `K`, and they
have connected deformations.

## Main results

* `LanglandsStatement.exists_isStronglyInitial_spec`: initial points.
* `LanglandsStatement.injectiveOnShift_specOver`: connected deformations.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry InfinityCat DerivedGeometry
open DerivedGeometry.ClassicalPrestack ClassicalLanglands LanglandsSpectral
open SatakeTheory.DerivedFoundations (toClassicalPoints_projection)

noncomputable section

namespace LanglandsStatement

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {G : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- The derived stack of the spectrum of `R` has an initial point, over `R`. -/
theorem exists_isStronglyInitial_spec (R : CommAlgCat.{u} k)
    {γ : (schemePrestack ((algSpec (.of k)).obj (op R))).toPrestack ⟶ G}
    (hγ : IsUniversalMapTo IsDerivedStack γ.hom) :
    ∃ i : G.points _⦋0⦌, IsStronglyInitial i ∧ G.proj.app _ i = discretePoint R := by
  obtain ⟨x, hx, hx'⟩ := exists_isStronglyInitial_of_classicalPointsInclusion
    (isUniversalMapTo_classicalPointsInclusion (isUniversalMapTo_toPrestackUnit_comp_iff.2 hγ))
    (IsEquivalence.isStronglyInitial_app (keepsPoints_schemePrestack hγ)
      (isStronglyInitial_spectrumIdentity R))
  have hR := ConcreteCategory.congr_hom (NatTrans.congr_app (toClassicalPoints_projection
    ((schemePrestack ((algSpec (.of k)).obj (op R))).toPrestackUnit ≫ γ.hom)) (op ⦋0⦌))
    (spectrumIdentity R)
  refine ⟨x, hx, hx'.trans ((congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) hR).trans ?_)⟩
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- **The points of an algebraic extension have connected deformations.** -/
theorem injectiveOnShift_specOver [Algebra.IsAlgebraic k K]
    {γ : (schemePrestack (Picard.specOver k K)).toPrestack ⟶ G}
    (hγ : IsUniversalMapTo IsDerivedStack γ.hom) (n : ℕ) :
    InjectiveOnShift G.obj (n + 1 : ℕ) := fun T _ _ N _ _ _ _ _ _ _ _ _ hx hx' => by
  obtain ⟨i, hi, hi'⟩ := exists_isStronglyInitial_spec (CommAlgCat.of k K) hγ
  exact π₀_mk_eq_of_transports_of_isAlgebraic K K G.property hi hi'
    (fun j hj => squareZeroShift_connective k T N (Int.natCast_nonneg (n + 1)) j hj)
    (fun j hj => splitSquareZero_quotient_discrete k T N ((n + 1 : ℕ) : ℤ) j hj.ne)
    (bijective_homologyZeroMap_splitQuotient T N n) hx hx'

end LanglandsStatement

end
