import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.CurveBundle
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.InputsOfModels
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.UniversalExtension

/-!
# The multiplicative bundle on the universal extension times the Picard prestack

The universal extension `V` of the Jacobian of a pointed curve carries the terminal rigidified
local system of rank one.  For every map from the stack of `V` to the local systems classifying
it, a line bundle on `pt/𝔾ₘ` gives a multiplicative line bundle on `V̂ × Pic_dR` whose restriction
along the Abel–Jacobi map is the universal bundle along the map.

See more: Laumon, *Transformation de Fourier généralisée*, §2; Gaitsgory–Raskin, Proof of the
geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.exists_multiplicativeBundle_abelJacobi`: from a formal section.
* `LanglandsSpectral.exists_universalExtension_bundles`: for the universal extension.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat DeRhamCrystal CurveField
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open DerivedGeometry.Prestack (sheafClass pullbackClass)
open AlgebraicSet (functionFieldAlgebra)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open LanglandsStatement LanglandsStatement.RankOne
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open LanglandsStatement.CentralTwistFixtures

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {J V : Over (Spec (CommRingCat.of k))}

open scoped MonObj in
/-- **The bundle of a formal section on `V̂ × Pic_dR`**: for a formal section over the Jacobian
that restricts to a connection on the curve, and a map classifying the connection, a line bundle
on `pt/𝔾ₘ` gives a multiplicative bundle restricting to the universal bundle along the map. -/
theorem exists_multiplicativeBundle_abelJacobi (C : ClassicalLanglands.Picard.TwoChartCover X.hom)
    {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} (r : (picardDegreeFunctor p 0).RepresentableBy
        J) :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety J] [IsCommMonObj J] [Smooth J.hom]
      {E : SchemeTorsor (multiplicativeGroup k) (J ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
      {S : Φ.FormalSection} {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ V)}
      {m₀ : SchemeTorsor.MapOver (Autoduality.curveMap r ▷ V) P E}
      {c : P.ConnectionAlongFst},
      e₀ ≫ E.proj = lift 1 (𝟙 V) → IsCurveConnection S m₀ c →
      ∀ {Q Z : Prestack k} {ζ : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj},
        IsClassifyingStack k (LaurentPolynomial k) ζ →
      ∀ {θ : (schemeOrdinaryPoints k).obj V ⟶ Q.obj}, SSet.IsUniversalMapTo IsDerivedStack θ →
      ∀ {ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj},
        AreNaturallyEquivalentOver Z.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫
            ψ).left ζ.left →
      ∀ {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
        {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)},
        constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          pullback.fst (schemeDeRham X).obj.hom (𝟙 _) →
      ∀ {f₁ : (schemeOrdinaryPoints k).obj V ⟶ (localSystems X Z).obj},
        IsClassifyingFamily (CategoryOfElements.π
          ((Scheme.schemePoints (CommRingCat.of k)).obj V)) (ReductionPoint.forget X) ψ ρ hρ
          (classicalPointsMap X) (familyTorsors P c) f₁ →
      ∀ {a : Q ⟶ localSystems X Z},
        AreNaturallyEquivalentOver (localSystems X Z).obj.hom (θ ≫ a.hom).left f₁.left →
      ∀ {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}, Prestack.IsLineBundle Z L →
      ∀ {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory},
        HasPointValues f →
      ∀ {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory},
        HasTensorValues m →
      ∃ T, Prestack.IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
        pullbackClass (Y := Prestack.prod Q (schemeDeRham X))
            (Prestack.prod.map (𝟙 Q)
              (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ _)) (sheafClass T) =
          pullbackClass (Prestack.prod.map a (𝟙 (schemeDeRham X)))
            (sheafClass (universalBundle L)) := by
  intro _ _ _ E e₀ Φ S P m₀ c he₀ hc Q Z ζ hζ θ hθ ψ hψ ρ hρ hρc f₁ hf₁ a ha L hL f hf m hm
  let := jacobianGrpObj C p r
  obtain ⟨T, hT, hTm, hTc⟩ := exists_multiplicativeBundle_curve (hρ := hρ) he₀ hc hζ hψ hθ hρc
    hf₁ ha hL
  exact exists_multiplicativeBundle_restricting C r hf hm hT hTm hTc

/-- **The universal extension with its bundles**: a group `V` with the terminal rigidified local
system, such that every map classifying it carries multiplicative bundles on `V̂ × Pic_dR`
restricting to the universal bundles. -/
theorem exists_universalExtension_bundles (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ (V : Over (Spec (CommRingCat.of k))) (_ : GrpObj V)
      (P : SchemeTorsor (multiplicativeGroup k) (X ⊗ V)) (c : P.ConnectionAlongFst)
      (σ : V ⟶ P.tot),
      IsCommMonObj V ∧
      (letI := CurveBridge.isIntegral X.hom; letI := functionFieldAlgebra X.hom
        SmoothOfRelativeDimension (2 * genus k X.left.functionField) V.hom) ∧
      ConnectedSpace V.left ∧ σ ≫ P.proj = sectionAlong p V ∧
      (∀ (T : Over (Spec (CommRingCat.of k))) (Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T))
          (c' : Q.ConnectionAlongFst) (σ' : T ⟶ Q.tot), σ' ≫ Q.proj = sectionAlong p T →
          ∃! h : T ⟶ V, ∃! n : SchemeTorsor.MapOver (X ◁ h) Q P,
            n.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
              (whisker_exchange (firstFst X) h) c'.iso c.iso ∧ σ' ≫ n.hom = h ≫ σ) ∧
      ∀ {Q Z : Prestack k} {ζ : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj},
        IsClassifyingStack k (LaurentPolynomial k) ζ →
      ∀ {θ : (schemeOrdinaryPoints k).obj V ⟶ Q.obj}, SSet.IsUniversalMapTo IsDerivedStack θ →
      ∀ {ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj},
        AreNaturallyEquivalentOver Z.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫
            ψ).left ζ.left →
      ∀ {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
        {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)},
        constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          pullback.fst (schemeDeRham X).obj.hom (𝟙 _) →
      ∀ {f₁ : (schemeOrdinaryPoints k).obj V ⟶ (localSystems X Z).obj},
        IsClassifyingFamily (CategoryOfElements.π
          ((Scheme.schemePoints (CommRingCat.of k)).obj V)) (ReductionPoint.forget X) ψ ρ hρ
          (classicalPointsMap X) (familyTorsors P c) f₁ →
      ∀ {a : Q ⟶ localSystems X Z},
        AreNaturallyEquivalentOver (localSystems X Z).obj.hom (θ ≫ a.hom).left f₁.left →
      ∀ {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}, Prestack.IsLineBundle Z L →
      ∀ {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory},
        HasPointValues f →
      ∀ {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory},
        HasTensorValues m →
      ∃ T, Prestack.IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
        pullbackClass (Y := Prestack.prod Q (schemeDeRham X))
            (Prestack.prod.map (𝟙 Q)
              (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ _)) (sheafClass T) =
          pullbackClass (Prestack.prod.map a (𝟙 (schemeDeRham X)))
            (sheafClass (universalBundle L)) := by
  obtain ⟨C, J, r, hJ, hJc, hJs, D, iD, hD, Pd, Fr, V, iV, P₀, e, φ₀, E, e₀, Φ, S, P, m₀, c, σ, -,
    he₀, hc, hcomm, hsm, hconn, hσ, hterm⟩ := exists_universalExtension_curve X p
  refine ⟨(Over.map D.hom).obj V, iV, P, c, σ, hcomm, hsm, hconn, hσ, hterm, ?_⟩
  intro Q Z ζ hζ θ hθ ψ hψ ρ hρ hρc f₁ hf₁ a ha L hL f hf m hm
  exact exists_multiplicativeBundle_abelJacobi C r he₀ hc hζ hθ hψ hρc hf₁ ha hL hf hm

end LanglandsSpectral

end
