/-
Two choices of the operations of the 3-category of conformal nets are isomorphic.
-/
import Canon.FieldTheoryResults.ConformalNets.Operations
import Canon.Lemmas.ConformalNet.Dual.SectorRelabel
import Canon.Lemmas.ConformalNet.IdentitySectorUnique
import Canon.Lemmas.ConformalNet.VerticalUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Halves

/-!
# The operations of the 3-category of conformal nets do not depend on choices

For two choices of operations exactly one isomorphism over the identities of the nets compares the
composites of two defects. Over these isomorphisms the vacuum sectors, vertical composites, whiskers
and identity sectors of the two choices are isomorphic.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.existsUnique_comparison`: composites of defects.
* `FieldTheoryResults.ConformalNets.Operations.exists_vacuum_iso`,
  `FieldTheoryResults.ConformalNets.Operations.exists_vertical_iso`: every vacuum sector and every vertical
  fusion is isomorphic to the chosen one.
* `FieldTheoryResults.ConformalNets.Operations.exists_whiskerRight_iso`,
  `FieldTheoryResults.ConformalNets.Operations.exists_whiskerLeft_iso`,
  `FieldTheoryResults.ConformalNets.Operations.exists_leftUnit_iso`,
  `FieldTheoryResults.ConformalNets.Operations.exists_rightUnit_iso`: whiskers and identity sectors.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (isUpper_standard isLower_standard_reverse)

variable {A B C : FiniteNet}

/-- A unitary of the bimodules of two sectors along isomorphisms of their defects is an isomorphism
of sectors over these. -/
theorem exists_sectorIso_of_bimodule {D E D' E' : Defect A B} {H : DefectSector D E}
    {K : DefectSector D' E'} (δ : DefectIsoOver (NetIso.id A.net) (NetIso.id B.net) D.net D'.net)
    (ε : DefectIsoOver (NetIso.id A.net) (NetIso.id B.net) E.net E'.net)
    (h : ∃ W : H.sector.space ≃ₗᵢ[ℂ] K.sector.space,
      (∀ x v, W (H.sector.toBimodule.left x v) =
        K.sector.toBimodule.left (δ.hom BiInterval.standard x) (W v)) ∧
      ∀ y v, W ((H.sector.toBimodule.right y).unop v) =
        (K.sector.toBimodule.right (ε.hom BiInterval.standard y)).unop (W v)) :
    ∃ e : (⟨A, B, D, E, H⟩ : SectorObj) ≅ ⟨A, B, D', E', K⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id B.net, δ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom =
        (⟨NetIso.id A.net, NetIso.id B.net, ε⟩ : DefectHom _ _) := by
  obtain ⟨W, hl, hr⟩ := h
  obtain ⟨e, he, he', -⟩ := exists_sectorIso_of_halves δ ε W hl fun x v => by
    let back : BiInterval.Emb BiInterval.standard.reverse BiInterval.standard :=
      ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
    have hx : E.net.map BiInterval.standard.flip (E.net.map back x) = x :=
      (E.net.map_comp _ _ x).symm.trans (E.net.map_id _ x)
    rw [← hx]
    refine (hr (E.net.map back x) v).trans
      (congrArg (fun T : K.sector.space →L[ℂ] K.sector.space => T (W v)) ?_)
    show K.sector.lower _ _ (E'.net.map BiInterval.standard.flip (ε.hom _ _)) =
      K.sector.lower _ _ (ε.hom _ _)
    exact congrArg _ (ε.natural _ _).symm
  exact ⟨e, he, he'⟩

namespace Operations

variable (O O' : Operations)

/-- The isomorphism `κ` of the composites of two defects for two choices matches both defects. -/
abbrev IsComparison (D : Defect A B) (E : Defect B C)
    (κ : DefectIsoOver (NetIso.id A.net) (NetIso.id C.net) (O.comp D E).net (O'.comp D E).net) :
    Prop :=
  IsFusedIso (O.fusion D E) (O'.fusion D E) (DefectIsoOver.id D.net) (DefectIsoOver.id E.net) κ

/-- **Composites of defects do not depend on the choice.** -/
theorem existsUnique_comparison (D : Defect A B) (E : Defect B C) :
    ∃! κ, IsComparison O O' D E κ :=
  existsUnique_fusedIso B.isConformal _ _ _ _

/-- The chosen vacuum sector is a vacuum sector. -/
private theorem isVacuum_vacuum (D : Defect A B) : (O.vacuum D).sector.IsVacuum :=
  ⟨O.standard D, O.vacuumIso D, O.isBimoduleUnitary_vacuumIso D⟩

/-- **Every vacuum sector is isomorphic to the chosen one.** -/
theorem exists_vacuum_iso {D : Defect A B} {V : DefectSector D D} (hV : V.sector.IsVacuum) :
    ∃ e : (⟨A, B, D, D, O.vacuum D⟩ : SectorObj) ≅ ⟨A, B, D, D, V⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _ := by
  obtain ⟨W, hu, hl⟩ := (O.isVacuum_vacuum D).exists_unitary_halves hV
  exact exists_sectorIso_of_bimodule (DefectIsoOver.id _) (DefectIsoOver.id _)
    ⟨W, hu, fun y => hl (D.net.map BiInterval.standard.flip y)⟩

/-- **Every vertical fusion is isomorphic to the chosen one.** -/
theorem exists_vertical_iso {D E F : Defect A B} {H : DefectSector D E} {K : DefectSector E F}
    {L : DefectSector D F} (h : Sector.IsVerticalFusion H.sector K.sector L.sector) :
    ∃ e : (⟨A, B, D, F, O.vertical H K⟩ : SectorObj) ≅ ⟨A, B, D, F, L⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _ :=
  exists_sectorIso_of_bimodule (DefectIsoOver.id _) (DefectIsoOver.id _)
    (Sector.IsVerticalFusion.exists_unitary_relabel ⟨_, (O.verticalFusion H K).product,
      (O.verticalFusion H K).iso, (O.verticalFusion H K).isBimoduleUnitary⟩ h
      (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) Function.bijective_id (NormalStarAlgHom.id _)
      (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl) (fun _ _ => rfl)
      (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl) fun _ _ => rfl)

variable {O O'}

/-- Horizontal fusions for the two choices agree over the comparisons of the composites. -/
theorem exists_horizontal_iso {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C}
    {H H' : DefectSector D₁ E₁} {K K' : DefectSector D₂ E₂}
    {L : DefectSector (O.comp D₁ D₂) (O.comp E₁ E₂)}
    {L' : DefectSector (O'.comp D₁ D₂) (O'.comp E₁ E₂)}
    (h : Sector.IsHorizontalFusion (O.fusion D₁ D₂) (O.fusion E₁ E₂) H.sector K.sector L.sector)
    (h' : Sector.IsHorizontalFusion (O'.fusion D₁ D₂) (O'.fusion E₁ E₂) H'.sector K'.sector
      L'.sector)
    (hH : ∃ U : H.sector.space ≃ₗᵢ[ℂ] H'.sector.space,
      (∀ x v, U (H.sector.upper _ isUpper_standard x v) =
        H'.sector.upper _ isUpper_standard x (U v)) ∧
      ∀ y v, U (H.sector.lower _ isLower_standard_reverse y v) =
        H'.sector.lower _ isLower_standard_reverse y (U v))
    (hK : ∃ V : K.sector.space ≃ₗᵢ[ℂ] K'.sector.space,
      (∀ x v, V (K.sector.upper _ isUpper_standard x v) =
        K'.sector.upper _ isUpper_standard x (V v)) ∧
      ∀ y v, V (K.sector.lower _ isLower_standard_reverse y v) =
        K'.sector.lower _ isLower_standard_reverse y (V v)) {κ μ}
    (hκ : IsComparison O O' D₁ D₂ κ) (hμ : IsComparison O O' E₁ E₂ μ) :
    ∃ e : (⟨A, C, _, _, L⟩ : SectorObj) ≅ ⟨A, C, _, _, L'⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom =
        (⟨NetIso.id A.net, NetIso.id C.net, μ⟩ : DefectHom _ _) := by
  obtain ⟨U, hUu, hUl⟩ := hH
  obtain ⟨V, hVu, hVl⟩ := hK
  exact exists_sectorIso_of_bimodule κ μ (h.exists_unitary_relabel B.isConformal h' κ.toIso
    (hκ BiInterval.standard).1 (hκ BiInterval.standard).2 μ.toIso
    (hμ BiInterval.standard.reverse).1 (hμ BiInterval.standard.reverse).2 U hUu hUl V hVu hVl)

/-- **Right whiskers do not depend on the choice.** -/
theorem exists_whiskerRight_iso {D D' : Defect A B} (H : DefectSector D D') (E : Defect B C) {κ μ}
    (hκ : IsComparison O O' D E κ) (hμ : IsComparison O O' D' E μ) :
    ∃ e : (⟨A, C, _, _, O.whiskerRight H E⟩ : SectorObj) ≅ ⟨A, C, _, _, O'.whiskerRight H E⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, μ⟩ : DefectHom _ _) :=
  exists_horizontal_iso
    (O.rightFusion H E).isHorizontalFusionUnitary.isHorizontalFusion
    (O'.rightFusion H E).isHorizontalFusionUnitary.isHorizontalFusion
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩
    ((O.isVacuum_vacuum E).exists_unitary_halves (O'.isVacuum_vacuum E)) hκ hμ

/-- **Left whiskers do not depend on the choice.** -/
theorem exists_whiskerLeft_iso (D : Defect A B) {E E' : Defect B C} (K : DefectSector E E') {κ μ}
    (hκ : IsComparison O O' D E κ) (hμ : IsComparison O O' D E' μ) :
    ∃ e : (⟨A, C, _, _, O.whiskerLeft D K⟩ : SectorObj) ≅ ⟨A, C, _, _, O'.whiskerLeft D K⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id C.net, μ⟩ : DefectHom _ _) :=
  exists_horizontal_iso
    (O.leftFusion D K).isHorizontalFusionUnitary.isHorizontalFusion
    (O'.leftFusion D K).isHorizontalFusionUnitary.isHorizontalFusion
    ((O.isVacuum_vacuum D).exists_unitary_halves (O'.isVacuum_vacuum D))
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩ hκ hμ

/-- **Left identity sectors do not depend on the choice.** -/
theorem exists_leftUnit_iso (D : Defect A B) {κ}
    (hκ : IsComparison O O' (Defect.identity A) D κ) :
    ∃ e : (⟨A, B, _, _, O.leftUnit D⟩ : SectorObj) ≅ ⟨A, B, _, _, O'.leftUnit D⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id B.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 _ := by
  refine exists_sectorIso_of_bimodule κ (DefectIsoOver.id _) ?_
  have h : ((O'.leftUnit D).sector.congrUpper κ.toIso).IsLeftIdentity
      (O.fusion (Defect.identity A) D) := by
    obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := O'.isLeftIdentity_leftUnit D
    refine ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, fun x v => (h₁ x v).trans ?_,
      fun y v => (h₂ y v).trans ?_, h₃⟩
    · exact congrArg (fun z => (O'.leftUnit D).sector.upper _ isUpper_standard z (U v))
        ((hκ BiInterval.standard).1 x).symm
    · exact congrArg (fun z => (O'.leftUnit D).sector.upper _ isUpper_standard z (U v))
        ((hκ BiInterval.standard).2 y).symm
  exact (O.isLeftIdentity_leftUnit D).isUnitarilyEquivalent A.isConformal.1 D.isDefect h

/-- **Right identity sectors do not depend on the choice.** -/
theorem exists_rightUnit_iso (D : Defect A B) {κ}
    (hκ : IsComparison O O' D (Defect.identity B) κ) :
    ∃ e : (⟨A, B, _, _, O.rightUnit D⟩ : SectorObj) ≅ ⟨A, B, _, _, O'.rightUnit D⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id B.net, κ⟩ : DefectHom _ _) ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 _ := by
  refine exists_sectorIso_of_bimodule κ (DefectIsoOver.id _) ?_
  have h : ((O'.rightUnit D).sector.congrUpper κ.toIso).IsRightIdentity
      (O.fusion D (Defect.identity B)) := by
    obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := O'.isRightIdentity_rightUnit D
    refine ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, fun x v => (h₁ x v).trans ?_,
      fun y v => (h₂ y v).trans ?_, h₃⟩
    · exact congrArg (fun z => (O'.rightUnit D).sector.upper _ isUpper_standard z (U v))
        ((hκ BiInterval.standard).1 x).symm
    · exact congrArg (fun z => (O'.rightUnit D).sector.upper _ isUpper_standard z (U v))
        ((hκ BiInterval.standard).2 y).symm
  exact (O.isRightIdentity_rightUnit D).isUnitarilyEquivalent B.isConformal.1 D.isDefect h

end Operations

end FieldTheoryResults.ConformalNets

end
