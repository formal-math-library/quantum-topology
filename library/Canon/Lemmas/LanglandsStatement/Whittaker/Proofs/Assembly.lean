import Canon.LanglandsStatement.HalfTwistedModule
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullbackClause
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusRhoTorsor
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.BundleClauses

/-!
# The vacuum coefficient, from the exponential crystal and the properties of the coefficient

Given the exponential crystal and, for every choice of the data, the existence, linearity,
colimit preservation and corepresentability of the coefficient, the whole statement of the vacuum
coefficient follows, the clauses about bundles and about tori being proved.

## Main results

* `LanglandsStatement.vacuum_coefficient_of_coefficient`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra SSet

namespace LanglandsStatement

open DerivedGeometry InfinityCat

/-- The statement of the vacuum coefficient from the exponential crystal and the properties of
the coefficient on `Bun_{N,ρ(ω)}`. -/
theorem vacuum_coefficient_of_coefficient {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (θ : C.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    (hexp : ∃ e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌,
      IsExponentialCrystal e)
    (hcoef : ∀ (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
        (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C),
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
              IsCompactlyCorepresented coeff) :
    (∃ L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
        IsDetLine L) ∧
      (∃ F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C, IsRhoTorsor P.toBorelTorus θ F) ∧
      (∃ e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌,
        IsExponentialCrystal e) ∧
      ∀ (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
        (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C),
        IsDetLine L → IsRhoTorsor P.toBorelTorus θ F →
        let N := bunUnipotentStack P.toBorelTorus C F
        let p : N.toBasedCategory ⥤ᵇ
            (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).toBasedCategory :=
          bunUnipotentToBunGroup P.toBorelTorus C F
        let R : (Spec (CommRingCat.of k)).Modules :=
          (P.toBorelTorus.radicalDet C θ).obj (Bun.ofTorsor F)
        (∃ χ, IsExtensionCharacter P F χ) ∧
        (∃ d : ℤ, (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := C)
          (F := F)).IsSmoothOfDimension d) ∧
        (∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
          (∃ τ : V ≃+ Γ(R, ⊤), ∀ (r : k) (v : V),
            τ (r • v) = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) • τ v) ∧
          Nonempty (StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
            (L.pullback p))) ∧
        ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
          (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
            (L.pullback p))
          (χ : N.toBasedCategory ⥤ᵇ (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsExtensionCharacter P F χ → IsExponentialCrystal e →
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := C)
            (F := F)).IsSmoothOfDimension d →
          let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
            (halfTwisted L).ι ≫
              Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
          let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e
          (∃ coeff, IsTwistedCohomology pStar expChar (2 * d) coeff) ∧
          ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
            IsTwistedCohomology pStar expChar (2 * d) coeff →
            IsVectLinear coeff ∧
            SSet.PreservesSmallColimits.{u} coeff ∧
            IsCompactlyCorepresented coeff ∧
            (Function.Injective P.torus →
              N.p.IsEquivalence ∧
              (∀ a : N.obj,
                let b : BunPoint C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
                  p.obj a
                ∃ σ : C ⊗ (algSpec (CommRingCat.of k)).obj (op b.algebra) ⟶ b.torsor.tot,
                  σ ≫ b.torsor.proj = 𝟙 _) ∧
              IsPullbackToPoint pStar coeff) := by
  obtain ⟨hdet, hrho⟩ := exists_vacuum_bundles P C hθ
  refine ⟨hdet, hrho, hexp, fun L F hL hF => ?_⟩
  intro N p R
  obtain ⟨hchi, hd, hV⟩ := exists_vacuum_root P C hθ hG hθω hL hF
  refine ⟨hchi, hd, hV, fun V _ i χ e d hχ he hsm => ?_⟩
  intro pStar expChar
  obtain ⟨hex, hall⟩ := hcoef L F hL hF V i χ e d hχ he hsm
  refine ⟨hex, fun coeff hc => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hall coeff hc
  refine ⟨h₁, h₂, h₃, fun hinj => ⟨isEquivalence_bunUnipotentStack hinj, fun a => ?_,
    isPullbackToPoint_of_injective_torus hinj he hsm hc⟩⟩
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  obtain ⟨σ, hσ⟩ := IsRhoTorsor.exists_section_of_injective hF hinj
  exact exists_section_groupPoint hinj hσ a

end LanglandsStatement

end
