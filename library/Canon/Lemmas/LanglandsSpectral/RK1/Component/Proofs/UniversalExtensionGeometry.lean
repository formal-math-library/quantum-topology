import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPoints
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSystem
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.Proofs.Cover
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PerfectEquivalences
import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.ComponentNonSplit

/-!
# The geometry of the stack of the universal extension

The stack of a separated scheme of finite type, as the universal extension of the Jacobian, is a
perfect Artin stack with affine diagonal and finitely many affine charts of finite type, and its
product with a perfect stack, taken as a strict pullback along the point, is perfect.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.19.

## Main results

* `LanglandsSpectral.RK1.finiteType_pointRing_of_isAffineOpenPoint`
* `LanglandsSpectral.RK1.exists_finite_charts_schemeStack`: the geometry asked of the component.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat InfinityFoundations
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks

noncomputable section

namespace LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k]

/-- The ring of an affine open of a prestack over a scheme locally of finite type is of finite
type. -/
theorem finiteType_pointRing_of_isAffineOpenPoint {Z : Prestack k}
    {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [LocallyOfFiniteType X₀.hom]
    {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀}
    (he : IsUnderlyingScheme Z.obj X₀ e) {y : Z.points _⦋0⦌} (hy : IsAffineOpenPoint Z y) :
    Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) Z.proj y) := by
  obtain ⟨P, hP, hmem, hinit⟩ := hy
  obtain ⟨q, -, hF⟩ := exists_openImmersion_of_isUnderlyingScheme he
  obtain ⟨F, hopen, -⟩ := hF P y ((vertex_mem_fullSubcomplex_iff y).1 hmem) hP hinit
  have : LocallyOfFiniteType (F.left ≫ X₀.hom) := inferInstance
  rw [Over.w F] at this
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this

variable [CharZero k]

/-- **The geometry of the stack of a separated scheme of finite type**: it is perfect with affine
diagonal, it has finitely many affine charts of finite type, and its product with a perfect stack
along the point is perfect. -/
theorem exists_finite_charts_schemeStack {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    [AlgebraicGeometry.IsSeparated X.hom] [CompactSpace X.left] [LocallyOfFiniteType X.hom]
    {U : Prestack k} {θ : (schemeOrdinaryPoints k).obj X ⟶ U.obj}
    (hθ : SSet.IsUniversalMapTo IsDerivedStack θ) :
    IsPerfectArtinStack U ∧ HasAffineDiagonal U.proj ∧
      (∀ O : Prestack k, IsPerfectArtinStack O → IsPerfectArtinStack (pointProduct U O)) ∧
      ∃ (n : ℕ) (y : Fin n → (dgPoints U : SSet.{u + 1}) _⦋0⦌),
        (∀ i, IsAffineOpenPoint U (y i).1.1) ∧
        (∀ x, IsField (pointRing (animatedAlgebras.piZero k) U.proj x) →
          ∃ i, Nonempty (SSet.Edge (y i).1.1 x)) ∧
        ∀ i, Algebra.FiniteType k (schemeRing (y i)) := by
  have hT := isEquivalence_toAnimated k
  have hcl := isEquivalence_schemeOnClassicalPoints hT θ hθ
  have hU := isPerfectArtinStack_of_schemeOnClassicalPoints hθ hcl
  refine ⟨hU, hasAffineDiagonal_of_schemeOnClassicalPoints hθ hcl, fun O hO => ?_, ?_⟩
  · obtain ⟨ψ, hψ, -⟩ := RankOne.exists_iso_pointProduct U O
    have : IsIso (Hom.points ψ) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map ψ))
    have := animatedAlgebras.quasicategory k
    have : SSet.Quasicategory (Prestack.prod U O).obj.left :=
      quasicategory_of_leftFibrations (Prestack.prod U O).property
    have : SSet.Quasicategory (pointProduct U O).obj.left :=
      quasicategory_of_leftFibrations (pointProduct U O).property
    exact isPerfectArtinStack_of_equivalence ψ (isEquivalence_of_isIso_map (Hom.points ψ))
      (isPerfectArtinStack_prod_of_perfect hU hO)
  obtain ⟨n, y, hy, hyU⟩ := exists_dgPoints_cover hT
    (isQuasiCompactScheme_of_schemeOnClassicalPoints hθ hcl).2
  obtain ⟨e, he, -⟩ := exists_isUnderlyingScheme_of_schemeOnClassicalPoints θ hcl
  exact ⟨n, y, hy, hyU, fun i =>
    (finiteType_pointRing_of_isAffineOpenPoint he (hy i)).equiv (dgPoints.piZeroEquiv (y i)).symm⟩

end LanglandsSpectral.RK1

end
