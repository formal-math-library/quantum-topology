import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Uniqueness
import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.TStructure
import Canon.LanglandsStatement.VacuumCoefficient.Proofs
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.LanglandsStatement.LanglandsLaws
/-!
# The coarse functor from its inputs

The classifying stack, the data of the vacuum coefficient and the coefficient itself exist.  So
the statement on the coarse functor follows from compact generation of half-twisted crystals, one
colimit-preserving Langlands functor that carries compact objects to eventually coconnective ones
and the uniqueness of such functors.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsSpectral.coarseFunctor_of_inputs`
-/

noncomputable section

universe u

open CobordismGeneral.Localisation
open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat LanglandsStatement

namespace LanglandsSpectral

/-- Functors naturally equivalent to one with values of bounded degree on an object have such a
value there. -/
theorem mem_coconnectiveUpTo_of_areEquivalentFunctors {C D : SSet.{u + 1}}
    (hD : SSet.IsStableCategory D) {f g : C ⟶ D} (h : AreEquivalentFunctors f g)
    {Q : Set (D _⦋0⦌)} {n : ℤ} {x : C _⦋0⦌} (hx : f.app _ x ∈ coconnectiveUpTo D Q n) :
    g.app _ x ∈ coconnectiveUpTo D Q n := by
  have := hD.quasicategory
  have := HomInitial.quasicategory_point.{u + 1}
  obtain ⟨a⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_natEquiv (natEquiv_comp_left (SSet.yonedaEquiv.symm x) h))
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have hx' : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x := SSet.yonedaEquiv.apply_symm_apply x
  simp only [NatTrans.comp_app, types_comp_apply, hx'] at a
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, hy, hxy.of_iso hD (Iso.refl _) a⟩

/-- **The coarse functor from its inputs**: compact generation, a bounded Langlands functor and
uniqueness. -/
theorem coarseFunctor_of_inputs (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : X.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ))
    (hgen : ∀ L : StackLine (bunStack X
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
      IsDetLine L → InfinityCat.IsCompactlyGenerated.{u} (halfTwisted L : SSet.{u + 1}))
    (hexists :
      ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      ∀ L : StackLine B, IsDetLine L →
      ∀ (F : SchemeTorsor T X)
        (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
          (ClassicalPrestack.affineLine k).toBasedCategory)
        (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
        (d : ℤ),
        IsRhoTorsor P.toBorelTorus θ F → IsExtensionCharacter P F χN →
        IsExponentialCrystal e →
        (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
          (F := F)).IsSmoothOfDimension d →
        let N := bunUnipotentStack P.toBorelTorus X F
        let p : N.toBasedCategory ⥤ᵇ B.toBasedCategory :=
          bunUnipotentToBunGroup P.toBorelTorus X F
        ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
          (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
            (L.pullback p)),
          let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
            (halfTwisted L).ι ≫
              Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
          let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χN)).app _ e
          ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
            IsTwistedCohomology pStar expChar (2 * d) coeff →
            IsVectLinear coeff → SSet.PreservesSmallColimits.{u} coeff →
            IsCompactlyCorepresented coeff →
            ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
              IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
              ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG),
                SSet.PreservesSmallColimits.{u} c ∧ HasLanglandsLaws η S coeff c ∧
                ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x →
                  ∃ n : ℤ, c.app _ x ∈ coconnectiveUpTo
                    (Prestack.QCoh (localSystems X BG) : SSet.{u + 1})
                    (rightOrthogonal (Prestack.QCoh (localSystems X BG) : SSet.{u + 1})
                      (Prestack.connectiveSheaves (localSystems X BG))) n)
    (hunique :
      ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      ∀ L : StackLine B, IsDetLine L →
      ∀ (F : SchemeTorsor T X)
        (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
          (ClassicalPrestack.affineLine k).toBasedCategory)
        (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
        (d : ℤ),
        IsRhoTorsor P.toBorelTorus θ F → IsExtensionCharacter P F χN →
        IsExponentialCrystal e →
        (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
          (F := F)).IsSmoothOfDimension d →
        let N := bunUnipotentStack P.toBorelTorus X F
        let p : N.toBasedCategory ⥤ᵇ B.toBasedCategory :=
          bunUnipotentToBunGroup P.toBorelTorus X F
        ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
          (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
            (L.pullback p)),
          let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
            (halfTwisted L).ι ≫
              Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
          let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χN)).app _ e
          ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
            IsTwistedCohomology pStar expChar (2 * d) coeff →
            IsVectLinear coeff → SSet.PreservesSmallColimits.{u} coeff →
            IsCompactlyCorepresented coeff →
            ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
              IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
              ∀ c c' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG),
                SSet.PreservesSmallColimits.{u} c → HasLanglandsLaws η S coeff c →
                SSet.PreservesSmallColimits.{u} c' → HasLanglandsLaws η S coeff c' →
                AreEquivalentFunctors c c') :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      (∃ (L : StackLine B) (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
        IsDetLine L ∧ IsRhoTorsor P.toBorelTorus θ F ∧ IsExtensionCharacter P F χN ∧
          IsExponentialCrystal e ∧
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d ∧
          ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
            Nonempty (StackLine.Iso ((StackLine.constant _ V).tensor (StackLine.constant _ V))
              (StackLine.pullback (X := B) (bunUnipotentToBunGroup P.toBorelTorus X F) L))) ∧
      ∀ L : StackLine B,
        IsDetLine L →
        InfinityCat.IsCompactlyGenerated.{u} (halfTwisted L : SSet.{u + 1}) ∧
        ∀ (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsRhoTorsor P.toBorelTorus θ F → IsExtensionCharacter P F χN →
          IsExponentialCrystal e →
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d →
          let N := bunUnipotentStack P.toBorelTorus X F
          let p : N.toBasedCategory ⥤ᵇ B.toBasedCategory :=
            bunUnipotentToBunGroup P.toBorelTorus X F
          ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
            (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
              (L.pullback p)),
            let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
              (halfTwisted L).ι ≫
                Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
            let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χN)).app _ e
            (∃ coeff, IsTwistedCohomology pStar expChar (2 * d) coeff) ∧
            ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
              IsTwistedCohomology pStar expChar (2 * d) coeff →
              ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
                IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
                (∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  SSet.PreservesSmallColimits.{u} c ∧ HasLanglandsLaws η S coeff c) ∧
                (∀ c c' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  SSet.PreservesSmallColimits.{u} c → HasLanglandsLaws η S coeff c →
                  SSet.PreservesSmallColimits.{u} c' → HasLanglandsLaws η S coeff c' →
                  AreEquivalentFunctors c c') ∧
                ∀ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  SSet.PreservesSmallColimits.{u} c → HasLanglandsLaws η S coeff c →
                  ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x →
                    ∃ n : ℤ, c.app _ x ∈ coconnectiveUpTo (Prestack.QCoh LS : SSet.{u + 1})
                      (rightOrthogonal (Prestack.QCoh LS : SSet.{u + 1})
                        (Prestack.connectiveSheaves LS)) n := by
  obtain ⟨BG₀, η₀, -, hBG₀, -⟩ := exists_classifyingStack_point k Hd (isEquivalence_toAnimated k)
  obtain ⟨⟨L₀, hL₀⟩, ⟨F₀, hF₀⟩, ⟨e₀, he₀⟩, hvac⟩ :=
    vacuum_coefficient_proved hG P X θ hθ hθω
  refine ⟨⟨BG₀, η₀, hBG₀⟩, fun BG η hη => ⟨?_, fun L hL => ⟨hgen L hL, ?_⟩⟩⟩
  · obtain ⟨⟨χ, hχ⟩, ⟨d, hd⟩, ⟨V, hV, -, hi⟩, -⟩ := hvac L₀ F₀ hL₀ hF₀
    exact ⟨L₀, F₀, χ, e₀, d, hL₀, hF₀, hχ, he₀, hd, V, hV, hi⟩
  intro F χ e d hF hχ he hd
  dsimp only
  intro V _ i
  obtain ⟨-, -, -, hcoef⟩ := hvac L F hL hF
  obtain ⟨hex, hall⟩ := hcoef V i χ e d hχ he hd
  refine ⟨hex, fun coeff hc S hS => ?_⟩
  obtain ⟨hlin, hcol, hcorep, -⟩ := hall coeff hc
  obtain ⟨c₀, hc₀, hc₀', hb⟩ :=
    hexists BG η hη L hL F χ e d hF hχ he hd V i coeff hc hlin hcol hcorep S hS
  have huniq := hunique BG η hη L hL F χ e d hF hχ he hd V i coeff hc hlin hcol hcorep S hS
  refine ⟨⟨c₀, hc₀, hc₀'⟩, huniq, fun c hp hl x hx => ?_⟩
  obtain ⟨n, hn⟩ := hb x hx
  exact ⟨n, mem_coconnectiveUpTo_of_areEquivalentFunctors
    (Prestack.isStableCategory_qcoh _) (huniq c₀ c hc₀ hc₀' hp hl) hn⟩

end LanglandsSpectral

end
