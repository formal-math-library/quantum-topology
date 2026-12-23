import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.Proofs.SchemePostnikovLocal
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.Proofs.Cover
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ModuliModel
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.UniversalExtensionBundle

/-!
# The model in degree zero with its bundle

The stack of the universal extension is a perfect Postnikov local stack that maps to the local
systems of rank one rigidified at the point by a weak equivalence over discrete algebras, and it
carries multiplicative bundles with the Picard prestack restricting to the universal bundles
along the map.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13; Laumon,
*Transformation de Fourier généralisée*, §2.

## Main results

* `LanglandsSpectral.isSeparated_and_compactSpace_of_isAffineHom_point`
* `LanglandsSpectral.exists_jacobianModel`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration DeRhamCrystal
open DerivedGeometry.Prestack (sheafClass pullbackClass)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open LanglandsStatement LanglandsStatement.RankOne
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open LanglandsStatement.CentralTwistFixtures
open SSet (overFibreMap)
open scoped MonObj

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

omit [CharZero k] [IsAlgClosed k] in
/-- What is affine over an abelian variety is separated and quasi-compact. -/
theorem isSeparated_and_compactSpace_of_isAffineHom_point {D : Over (Spec (CommRingCat.of k))}
    [GrpObj D] [IsAbelianVariety D] (V : Over D.left) [IsAffineHom (point V).left] :
    IsSeparated ((Over.map D.hom).obj V).hom ∧
      CompactSpace ((Over.map D.hom).obj V).left := by
  have hV : IsAffineHom V.hom := ‹IsAffineHom (point V).left›
  have hs : IsSeparated (V.hom ≫ D.hom) := inferInstance
  have hq : QuasiCompact (V.hom ≫ D.hom) := inferInstance
  exact ⟨hs, QuasiCompact.compactSpace_of_compactSpace (V.hom ≫ D.hom)⟩

attribute [local instance] DivisionRing.toRatAlgebra

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {J V : Over (Spec (CommRingCat.of k))} [IsSeparated V.hom] [CompactSpace V.left]

set_option maxHeartbeats 1000000 in
-- the classifying data are slow to unify
/-- **The model in degree zero**: the stack of the universal extension, with the map to the
rigidified local systems and the bundles on its product with the Picard prestack. -/
theorem exists_jacobianModel (C : ClassicalLanglands.Picard.TwoChartCover X.hom)
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    (r : (picardDegreeFunctor p 0).RepresentableBy J) :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety J] [IsCommMonObj J] [Smooth J.hom]
      {E : SchemeTorsor (multiplicativeGroup k) (J ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
      {S : Φ.FormalSection} {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ V)}
      {m₀ : SchemeTorsor.MapOver (Autoduality.curveMap r ▷ V) P E}
      {c : P.ConnectionAlongFst} {σ : V ⟶ P.tot},
      e₀ ≫ E.proj = lift 1 (𝟙 V) → IsCurveConnection S m₀ c → σ ≫ P.proj = sectionAlong p V →
      (∀ (T : Over (Spec (CommRingCat.of k))) (Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T))
          (c' : Q.ConnectionAlongFst) (σ' : T ⟶ Q.tot), σ' ≫ Q.proj = sectionAlong p T →
          ∃! h : T ⟶ V, ∃! n : SchemeTorsor.MapOver (X ◁ h) Q P,
            n.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
              (whisker_exchange (firstFst X) h) c'.iso c.iso ∧ σ' ≫ n.hom = h ≫ σ) →
      ∀ {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj},
        IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ →
      ∀ (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj),
        e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
            (nerveEquiv.symm (CommAlgCat.of k k))) =
          ζ.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)) →
      ∀ {Q : Prestack k} {θ : (schemeOrdinaryPoints k).obj V ⟶ Q.obj},
        SSet.IsUniversalMapTo IsDerivedStack θ →
      ∃ a : Q.obj ⟶ pathFibreProduct (evalSection (pointSection p) Z.obj) e,
        Prestack.IsPerfectArtinStack Q ∧ IsPostnikovLocal Q.obj ∧
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          HigherCat.IsWeakEquivalence (overFibreMap a (resolvedPoint B))) ∧
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          ∀ z : Δ[0] ⟶ algebraFibre Q.obj B,
            HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) ∧
        ∀ L, Prestack.IsGeneratingLineBundle Z L →
        ∀ f, HasPointValues (X := X) f → ∀ m, HasTensorValues (X := X) m →
          ∃ T, Prestack.IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
            pullbackClass (Y := Prestack.prod Q (schemeDeRham X))
                (Prestack.prod.map (𝟙 Q)
                  (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ _)) (sheafClass T) =
              pullbackClass (Prestack.prod.map
                  (ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e) : Q ⟶ localSystems X Z)
                  (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) := by
  intro _ _ _ E e₀ Φ S P m₀ c σ he₀ hc hσ hterm Z ζ hζ e he Q θ hθ
  have hT := isEquivalence_toAnimated k
  have hcl := isEquivalence_schemeOnClassicalPoints hT θ hθ
  obtain ⟨ψ, ρ, hρ, f₁, a, hψ, -, hρc, hf₁, ha, haw, hd⟩ :=
    exists_moduliModel hσ hterm hζ e he hθ
  exact ⟨a, Prestack.isPerfectArtinStack_of_schemeOnClassicalPoints hθ hcl,
    isPostnikovLocal_of_isQuasiCompactScheme hT
      (Prestack.isQuasiCompactScheme_of_schemeOnClassicalPoints hθ hcl), haw, hd,
    fun L hL f hf m hm => exists_multiplicativeBundle_abelJacobi C r he₀ hc hζ hθ hψ hρc hf₁
      (a := ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e)) ha hL.1 hf hm⟩

end LanglandsSpectral

end
