/-
Drinfeld centres have a boundary with at most two kinds of point particles.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedDual
import Canon.Lemmas.FurtherNotions.FusionTwo.CentrePoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.CentralizerTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.CondensableDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.ConnectedModel
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.StableAlgebra
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Invariance
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Centralizer

/-!
# Small boundaries

The Drinfeld centre of a fusion 2-category is that of a connected one, and also that of one with
more point particles. In these there is a condensable algebra whose condensation leaves at most the
unit and another simple object. Unless the point particles of the centre are those of a fermionic
supergroup, only the unit is left.

* `FurtherProofs.EmergentFermions.exists_small_boundary`: the boundary.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory TensorCat HigherFusion HigherFusion.Reduction FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear ℂ (a ⟶ b)] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {C : Type 1} [Bicategory.{0, 1} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear ℂ (a ⟶ b)] {MC : MonoidalBicategory C}

/-- **The Drinfeld centre of a fusion 2-category is that of one whose point particles have at most
two dimensions**, and only one unless the centre has the point particles of a fermionic
supergroup. -/
theorem exists_small_boundary (hC : IsFusionTwoCategory ℂ MC)
    (hZ : IsLinearDrinfeldCentre Br ℂ MC) :
    ∃ (D : Type 1) (_ : Bicategory.{1, 1} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear ℂ (a ⟶ b)) (_ : LocallyLinear ℂ D) (MD : MonoidalBicategory D)
      (hD : IsFusionTwoCategory ℂ MD), IsLinearDrinfeldCentre Br ℂ MD ∧
      (haveI := isFusion_endUnit hD; FPdimCat ℂ (EndMonoidal MD.tensorUnit.unit) ≤ 2) ∧
      ((∃ T : FiniteSupergroup.{0}, T.IsFermionic ∧ HasPointParticles ℂ MZ T) ∨
        ∀ s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, Simple s → Nonempty (s ≅ 𝟙 _)) := by
  have := hC.isLinear.toLocallyLinear
  obtain ⟨M, _, _, _, _, A₁, _, hM, hind, ⟨R⟩, _, hY, hconn⟩ :=
    exists_connected_dual_of_freeRetraction hC
  obtain ⟨m, hm⟩ := hind.1
  have hZ₁ := (isLinearDrinfeldCentre_dual_iff hC hY hM R hm).1 hZ
  obtain ⟨θ₁⟩ := nonempty_unitorsIso (LinearModuleEnd.monoidal ℂ A₁)
  have := isFusion_endUnit hY
  let _ := UnitBraiding.endSwapBraided (LinearModuleEnd.monoidal ℂ A₁).tensorUnit θ₁
  obtain ⟨B, _, _, _, _, _, hB, Q, iQ, hQ, hQe⟩ := exists_isBraidedEquivalent_small ℂ
    (EndMonoidal (LinearModuleEnd.monoidal ℂ A₁).tensorUnit.unit)
  obtain ⟨P, _, _, _, _, _, _, ι, _, N, _, L, _, _, _, _, _, hN, hNι, hL, hbound⟩ :=
    exists_stable_algebra.{0, 0, 0} (B := B)
  obtain ⟨Y, _, _, _, MY, hY₂, hconn₂, Φ, _, _, hΦ, hΦb⟩ := exists_connected_of_isFusion ℂ P
  have := hY₂.isLinear.toLocallyLinear
  obtain ⟨θ₂⟩ := nonempty_unitorsIso MY
  have := isFusion_endUnit hY₂
  let _ := UnitBraiding.endSwapBraided MY.tensorUnit θ₂
  let _ : Φ.Braided := ⟨hΦb θ₂⟩
  have := hΦ.1
  have := hΦ.2.1
  -- going up to the suspension of `P`
  have hZ₂ : IsLinearDrinfeldCentre Br ℂ MY := by
    obtain ⟨N', _, hN', hι⟩ := exists_centralizer_eq_essImage (k := ℂ) N hN ι hNι Φ
    let E := Q.asEquivalence
    let _ : E.functor.Braided := iQ
    let _ := inverseBraided E
    have : E.functor.Additive := hQ.1
    have : E.functor.Linear ℂ := hQ.2.1
    have : E.inverse.Additive := E.inverse_additive
    have : E.inverse.Linear ℂ := E.inverseLinear ℂ
    refine isLinearDrinfeldCentre_of_isCentralizer θ₂ N' hY₂ hconn₂ hN' hY hconn θ₁
      (E.inverse ⋙ ι ⋙ Φ) ⟨inferInstance⟩ ⟨inferInstance, inferInstance⟩ ?_ hZ₁
    refine le_antisymm ?_ ?_
    · rintro X ⟨W, ⟨e⟩⟩
      exact hι ▸ ⟨E.inverse.obj W, ⟨e⟩⟩
    · rw [← hι]
      rintro X ⟨W, ⟨e⟩⟩
      exact ⟨E.functor.obj W, ⟨(ι ⋙ Φ).mapIso (E.unitIso.app W).symm ≪≫ e⟩⟩
  -- going down along the algebra `L`
  let L' : EndMonoidal MY.tensorUnit.unit := Φ.obj L
  let _ : MonObj L' := Functor.monObjObj (F := Φ) L
  have hL' : IsCondensable ℂ L' := isCondensable_map L ℂ Φ hL
  obtain ⟨_, R', _, hM', hind', -, -, -, hD, E, _, _, _, _, hE, Ψ, _, G, _, hΨa, hΨl, _, _, hGa,
    hGl, hdim, hΨG⟩ := exists_dual_of_isCondensable hY₂ θ₂ L' hL'
  obtain ⟨m', hm'⟩ := hind'.1
  have hZ₃ := (isLinearDrinfeldCentre_dual_iff hY₂ hD hM' R' hm').1 hZ₂
  have := isFusion_endUnit hD
  obtain ⟨θ₃⟩ := nonempty_unitorsIso
    (LinearModuleEnd.monoidal ℂ (algModule MY (monadMul L') (monadUnit L')))
  let _ := UnitBraiding.endSwapBraided (LinearModuleEnd.monoidal ℂ
    (algModule MY (monadMul L') (monadUnit L'))).tensorUnit θ₃
  obtain ⟨W, _, _, _, _, _, hW, F, iF, hF, hFe⟩ := exists_isBraidedEquivalent_small ℂ
    (EndMonoidal (LinearModuleEnd.monoidal ℂ
      (algModule MY (monadMul L') (monadUnit L'))).tensorUnit.unit)
  have h₁ : FPdim L' = FPdim L := FrobeniusPerron.FPdim_map_obj ℂ ℂ Φ L
  rw [h₁, ← FPdimCat_eq_of_isTensorEquivalent ℂ ⟨Φ, inferInstance, hΦ, inferInstance⟩] at hdim
  let F' : W ⥤ EndMonoidal (LinearModuleEnd.tensorUnit ℂ
    (algModule MY (monadMul L') (monadUnit L'))).unit := F
  let _ : F'.Monoidal := iF.toMonoidal
  have : F'.Additive := hF.1
  have : F'.Linear ℂ := hF.2.1
  have : F'.Full := inferInstanceAs F.Full
  have : F'.Faithful := inferInstanceAs F.Faithful
  obtain ⟨h2, h3⟩ := hbound E (Φ ⋙ Ψ) (inferInstanceAs (Φ ⋙ Ψ ⋙ DrinfeldCenter.forget E).Additive)
      (inferInstanceAs ((Φ ⋙ Ψ ⋙ DrinfeldCenter.forget E).Linear ℂ)) hdim W (F' ⋙ G)
      (inferInstanceAs (F' ⋙ G ⋙ DrinfeldCenter.forget E).Additive)
      (inferInstanceAs ((F' ⋙ G ⋙ DrinfeldCenter.forget E).Linear ℂ)) fun _ _ => hΨG _ _
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, _, hD, hZ₃, ?_, ?_⟩
  · rwa [← FPdimCat_eq_of_isTensorEquivalent ℂ ⟨F, inferInstance, hF, hFe⟩]
  by_cases hT : IsTannakian ℂ (mugerCenter B).FullSubcategory
  · refine Or.inr fun s _ => ?_
    obtain ⟨e⟩ := h3 hT (F.asEquivalence.inverse.obj s) (simple_obj F.asEquivalence.inverse s)
    exact ⟨(F.asEquivalence.counitIso.app s).symm ≪≫ F.mapIso e ≪≫
      (Functor.Monoidal.εIso F).symm⟩
  -- the point particles of the centre are the transparent ones of the connected 2-category
  · obtain ⟨θ⟩ := nonempty_unitorsIso MZ
    let _ := UnitBraiding.endSwapBraided MZ.tensorUnit θ
    have hb := (FurtherNotions.FusionTwo.isBraidedEquivalent_mugerCenter hY hconn hZ₁ θ θ₁).trans
      (IsBraidedEquivalent.mugerCenter ⟨Q, iQ, hQ, hQe⟩).symm
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
    have : IsFusion ℂ (mugerCenter B).FullSubcategory :=
      IsThickMonoidal.isFusion_fullSubcategory ℂ (mugerCenter B)
    obtain ⟨G, _, _, u, hu, hu2, e, _, hl, he⟩ := (FurtherTheory.isSupergroupRep_congr ℂ hb).2
      (isSupergroupRep_of_symmetric ℂ fun X Y =>
        ObjectProperty.hom_ext _ (X.property Y.obj trivial))
    exact Or.inl ⟨⟨G, u, hu, (pow_two u).symm.trans hu2⟩, fun h => hT
      ((FurtherTheory.isTannakian_congr ℂ hb).1 ((eq_one_iff_isTannakian hu2 e he).1 h)), θ, e,
      inferInstance, hl, he⟩

end FurtherProofs.EmergentFermions
