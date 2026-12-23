import Canon.Bridge.Proofs.DerivedGeometry.FreePolynomialAlgebras
import Canon.DerivedGeometry.AlgebrasAgree.Proofs
import Canon.Lemmas.InfinityCat.Proofs.EquivalenceOnFreeObjects
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundAlgebrasEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionLift
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionPolynomials
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PolynomialUnitArrows

/-!
# Restriction to the ground ring is fully faithful out of polynomial algebras

Restriction of algebras over themselves to the algebra objects of connective complexes is
conservative.  When the variables of a polynomial algebra give a universal arrow to the underlying
complex of its restriction, it is fully faithful out of that algebra, as polynomial algebras are
free.

## Main results

* `LanglandsSpectral.isConservative_lift_groundRestriction`
* `LanglandsSpectral.isHomotopyEquivalence_mapSpaceMap_groundRestriction`
* `LanglandsSpectral.isEquivalence_lift_groundRestriction`: so it is an equivalence.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]
  {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
  {G : DGAlgebra k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}

/-- **Restriction to connective algebra objects is conservative.** -/
theorem isConservative_lift_groundRestriction
    {K : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (hK₀ : ι₀ ≫ K = U ≫ (groundAlgebras k).ι) (hK₁ : ι₁ ≫ K = 𝟙 _)
    (hK : ∀ B, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace K B)))
    (hG : G ≫ connectiveAlgebrasMap k =
      (unitAlgebras k ≫ U) ≫ (algebraFamilyFibreIso (algebraVertex (groundSemifree k))).hom) :
    IsConservative G := by
  let Φ := algebraFamilyFibreIso (algebraVertex (groundSemifree k))
  have h : G ≫ connectiveAlgebrasMap k ≫ Φ.inv = unitAlgebras k ≫ U := by
    rw [← Category.assoc, hG, Category.assoc, Φ.hom_inv_id, Category.comp_id]
  intro A A' e he
  refine isConservative_unitAlgebras_groundRestriction hK₀ hK₁ hK e ?_
  refine InfinityCat.isInvertibleEdge_of_edge_eq
    (f := ((e.map G).map (connectiveAlgebrasMap k)).map Φ.inv) ?_
    (IsInvertibleEdge.map (IsInvertibleEdge.map he _) _)
  exact congrArg (fun φ => φ.app (op ⦋1⦌) e.edge) h

/-- **Restriction is fully faithful out of a polynomial algebra**, when the variables give a
universal arrow to the underlying complexes of restrictions at it. -/
theorem isHomotopyEquivalence_mapSpaceMap_groundRestriction
    (R : PolynomialAlgebraCat k) {a : (DGAlgebra k) _⦋0⦌}
    {t : Edge (polynomialObject R) (G.app _ a)} (ht : InfinityCat.IsInvertibleEdge t)
    {η : Edge ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm (variablesModule R)))
      ((commutativeAlgebraForget (connectiveVectProj k)).app _ (G.app _ a))}
    (hη : InfinityCat.IsUniversalArrow (d := a)
      (G ≫ commutativeAlgebraForget (connectiveVectProj k)) η)
    (h : HomotopyCategory.homMk (variablesEdge R).toTruncated ≫
        HomotopyCategory.homMk
          (t.map (commutativeAlgebraForget (connectiveVectProj k))).toTruncated =
      HomotopyCategory.homMk η.toTruncated) (y : (DGAlgebra k) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G a y) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgAlgebra k
  have hsm := isSymmetricMonoidal_connectiveVectProj k
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_commutativeAlgebras (q := connectiveVectProj k)
  have : Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_connectiveComplexes k
  exact isHomotopyEquivalence_mapSpaceMap_of_universalArrows
    (isUniversalArrow_variablesEdge hsm (isPresentablySymmetricMonoidal_connectiveVect k) R)
    hη ht h y

/-- **Restriction identifies dg algebras with the algebra objects of connective complexes**, when
the variables give universal arrows to the underlying complexes of restrictions and it keeps the
colimits of small sifted diagrams of polynomial algebras. -/
theorem isEquivalence_lift_groundRestriction [Algebra ℚ k]
    {K : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (hK₀ : ι₀ ≫ K = U ≫ (groundAlgebras k).ι) (hK₁ : ι₁ ≫ K = 𝟙 _)
    (hK : ∀ B, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace K B)))
    (hG : G ≫ connectiveAlgebrasMap k =
      (unitAlgebras k ≫ U) ≫ (algebraFamilyFibreIso (algebraVertex (groundSemifree k))).hom)
    (hvar : ∀ R : PolynomialAlgebraCat k, ∃ (t : Edge (polynomialObject R) (G.app _
        ((polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)))))
      (η : Edge ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm (variablesModule R)))
        ((commutativeAlgebraForget (connectiveVectProj k)).app _ (G.app _
          ((polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)))))),
      InfinityCat.IsInvertibleEdge t ∧
      InfinityCat.IsUniversalArrow (d := (polynomialYoneda k).app (op ⦋0⦌)
          (nerveEquiv.symm (AsSmall.up.obj R)))
        (G ≫ commutativeAlgebraForget (connectiveVectProj k)) η ∧
      HomotopyCategory.homMk (variablesEdge R).toTruncated ≫
          HomotopyCategory.homMk
            (t.map (commutativeAlgebraForget (connectiveVectProj k))).toTruncated =
        HomotopyCategory.homMk η.toTruncated)
    (hcol : ∀ (L : SSet.{u + 1}) (_ : ∀ n, Small.{u} (L.obj n)), IsSifted L →
      ∀ (q : L ⟶ InfinityCat.FunctorNerve.smallNerve.{u} (PolynomialAlgebraCat k))
        (h : L ⊗ Δ[1] ⟶ DGAlgebra k) x,
        ι₀ ≫ h = q ≫ polynomialYoneda k → IsColimitCocone h x →
          IsColimitCocone (h ≫ G) (G.app _ x)) :
    IsEquivalence G := by
  obtain ⟨θ, hθt, hθ₀, hθ₁, hθ, -⟩ := exists_polynomialUnitArrows k
  refine isEquivalence_of_polynomialObjects
    (isConservative_lift_groundRestriction hK₀ hK₁ hK hG)
    (areNaturallyEquivalent_polynomial_groundRestriction hK₀ hK₁ hK hθt hθ₀ hθ₁ hθ hG)
    (fun R y => ?_) hcol
  have hP : (polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)) =
      CoherentNerve.vertexOf ((polynomialInclusion k).obj R) :=
    CoherentNerve.eq_vertexOf_obj _
  rw [← hP]
  obtain ⟨t, η, ht, hη, h⟩ := hvar R
  exact isHomotopyEquivalence_mapSpaceMap_groundRestriction R ht hη h y

end LanglandsSpectral

end
