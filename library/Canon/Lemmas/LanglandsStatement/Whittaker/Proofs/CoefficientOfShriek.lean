import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowShift
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsCompact
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.Assembly
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasCorepresenting
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasDualisable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.BunUnipotentAtlas
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CoefficientCorepresented
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable

/-!
# The coefficient from shriek images on the atlas

Maps out of the untwisted sheaf on the de Rham prestack of `Bun_{N,F}` are computed on an atlas,
an affine space, where it is compact and a shift of a sheaf with the unit as values.  So universal
arrows out of such sheaves on affine spaces to pullbacks from the gerbe of square roots give the
coefficient all its properties.

See more: Gaitsgory and others, *Proof of the geometric Langlands conjecture I*, Section 1.3.

## Main results

* `LanglandsStatement.coefficient_clauses_of_shriek`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra SSet

namespace LanglandsStatement

open DerivedGeometry InfinityCat
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

/-- **A corepresenting object found on an atlas**, from a universal arrow out of a shift of the
sheaf on the atlas. -/
theorem exists_isUniversalArrow_isCardinalCompact_of_isShift {k : Type u} [Field k] [CharZero k]
    {Z N W : ClassicalPrestack k} (h : Z.toBasedCategory ⥤ᵇ N.toBasedCategory)
    (f : N.toBasedCategory ⥤ᵇ W.toBasedCategory) {x : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    {y : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hs : IsShift (Prestack.QCoh Z.deRham : SSet.{u + 1}) n x
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap h)).app _ y))
    (hy : ∀ G : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌,
      InfinityFoundations.IsHomotopyEquivalence
        (mapSpaceMap (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap h)) y G))
    (hc : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap h)).app _ y))
    (hB : ∃ (B : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌)
      (e : Edge x ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (h.comp f))).app _ B)),
      IsUniversalArrow (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (h.comp f))) e) :
    ∃ B : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌,
      (∃ e : Edge y ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap f)).app _ B),
        IsUniversalArrow (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap f)) e) ∧
        SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} B := by
  have := (Prestack.isStableCategory_qcoh W.deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  obtain ⟨B₀, e₀, he₀⟩ := hB
  obtain ⟨B, e, -, he⟩ := IsUniversalArrow.exists_of_isShift (Prestack.isStableCategory_qcoh _)
    (Prestack.isStableCategory_qcoh _) (Prestack.preservesSmallColimits_underlyingPullback_field _)
    he₀ hs
  exact ⟨B, Prestack.exists_isUniversalArrow_isCardinalCompact_of_atlas
    (ClassicalPrestack.deRhamMap h) (ClassicalPrestack.deRhamMap f) hy hc ⟨e, he⟩⟩

/-- **The properties of the coefficient**, given on affine spaces universal arrows out of sheaves
with the unit as values to pullbacks from the gerbe of square roots. -/
theorem coefficient_clauses_of_shriek {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (θ : C.left.Modules)
    (hshriek : ∀ (L : StackLine (bunStack C
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) (n : ℕ),
      let Y := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k)))
      ∀ (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
        (M : (Prestack.QCoh (schemePointsPrestack Y).deRham : SSet.{u + 1}) _⦋0⦌),
        (∀ p : (Prestack.dgPoints (schemePointsPrestack Y).deRham : SSet.{u + 1}) _⦋0⦌,
          Nonempty (hoObj ((InfinityCat.underlyingMap (Prestack.evaluation _ p)
              (Prestack.evaluation_proj _ p)).app _ M) ≅
            hoObj ((InfinityCat.underlyingMap (Prestack.evaluation _ p)
              (Prestack.evaluation_proj _ p)).app _ (Prestack.structureSheaf _)))) →
        ∃ (B : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
          (e : Edge M ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap h)).app _ B)),
          IsUniversalArrow (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap h)) e) :
    ∀ (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
        (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver
          (Spec (CommRingCat.of k))) C),
      IsDetLine L → IsRhoTorsor P.toBorelTorus θ F →
        ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
          (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus C F) V).tensor
              (StackLine.constant (bunUnipotentStack P.toBorelTorus C F) V))
            (L.pullback (bunUnipotentToBunGroup P.toBorelTorus C F)))
          (χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsExtensionCharacter P F χ → IsExponentialCrystal e →
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := C)
            (F := F)).IsSmoothOfDimension d →
          let pStar : (halfTwisted L : SSet.{u + 1}) ⟶
              Prestack.QCoh (bunUnipotentStack P.toBorelTorus C F).deRham :=
            (halfTwisted L).ι ≫ Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
              (rootSection (bunUnipotentToBunGroup P.toBorelTorus C F) i))
          let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e
          (∃ coeff, IsTwistedCohomology pStar expChar (2 * d) coeff) ∧
          ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
            IsTwistedCohomology pStar expChar (2 * d) coeff →
            IsVectLinear coeff ∧ SSet.PreservesSmallColimits.{u} coeff ∧
              IsCompactlyCorepresented coeff := by
  intro L F _ _ V _ i χ e d _ he _ pStar expChar
  have := quasicategory_dgAlgebra k
  refine coefficient_clauses_bunUnipotent (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG C L) hG
    P.toBorelTorus C F _ he _ _ fun x' w y hx hw hy => ?_
  obtain ⟨n, a₀, e₀, _, hHE⟩ := exists_atlasPullback_bunUnipotent hG P.toBorelTorus C F
  let Y := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k)))
  have : LocallyOfFiniteType Y.hom :=
    locallyOfFiniteType_algSpec (CommAlgCat.of k (MvPolynomial (Fin n) k))
  have : IsSeparated Y.hom := isSeparated_algSpec (CommAlgCat.of k (MvPolynomial (Fin n) k))
  let h := ClassicalPrestack.pointFunctor (bunUnipotentStack P.toBorelTorus C F) e₀
  let f := rootSection (bunUnipotentToBunGroup P.toBorelTorus C F) i
  obtain ⟨hshift, -, hdual, hval⟩ := he.1.untwisted_pullback (ClassicalPrestack.deRhamMap h)
    (ClassicalPrestack.deRhamMap χ) hx hw hy
  exact exists_isUniversalArrow_isCardinalCompact_of_isShift h f hshift
    (Prestack.isHomotopyEquivalence_mapSpaceMap_of_isDualisable _ hHE
      (isDualisable_untwist hx hw hy))
    (isCardinalCompact_of_isDualisable_schemeDeRham (X := Y) (𝟙 _) (isEquivalence_toAnimated k)
      hdual) (hshriek L n (h.comp f) _ hval)

end LanglandsStatement

end
