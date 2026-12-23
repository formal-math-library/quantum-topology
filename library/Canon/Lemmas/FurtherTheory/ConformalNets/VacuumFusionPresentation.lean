/-
The `1 ⊠ 1` isomorphism presents the vacuum sector of a fused defect.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.VacuumFusionObjects
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Pair
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite
import Canon.FieldTheoryResults.ConformalNets.CanonicalMaps

/-!
# The presentation given by the `1 ⊠ 1` isomorphism

The `1 ⊠ 1` isomorphism is an isometric isomorphism of sectors. So it presents the vacuum sector of
a fused defect as the fusion of the two vacuum sectors, and both vertical identity expansions are
the comparisons with this presentation.

## Main results

* `FieldTheoryResults.ConformalNets.VacuumFusion.isIso_hom`: its components are isomorphisms.
* `FieldTheoryResults.ConformalNets.exists_fusion_congrTarget`: a fusion transports along an isomorphism.
* `FieldTheoryResults.ConformalNets.VacuumFusion.exists_presentation`: the presentation.
* `FieldTheoryResults.ConformalNets.VacuumFusion.exists_expansionLeft`: the left expansion exists.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- A morphism equal to an isomorphism of equal objects is an isomorphism. -/
theorem isIso_of_heq {X Y X' Y' : SectorObj} {f : X ⟶ Y} {g : X' ⟶ Y'} [IsIso f]
    (hX : X = X') (hY : Y = Y') (h : HEq f g) : IsIso g := by
  subst hX hY
  obtain rfl := eq_of_heq h
  infer_instance

variable {O : Operations} {A B C : FiniteNet}

/-- **The components of the `1 ⊠ 1` isomorphism are isomorphisms.** -/
theorem VacuumFusion.isIso_hom (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C) :
    IsIso (Ω.hom D E) := by
  obtain ⟨V, K, W, P, c, ⟨hV, hK, hW⟩, ⟨h₁, h₂⟩, h⟩ := Ω.natural
  obtain ⟨hX, hY⟩ := VacuumFusion.obj_eq hV hK hW h₁ h₂ D E
  exact isIso_of_heq hX hY (h D E)

/-- The components of the `1 ⊠ 1` isomorphism lie over the identities. -/
theorem VacuumFusion.hom_boundary (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C) :
    SectorObj.upperFunctor.map (Ω.hom D E) = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map (Ω.hom D E) = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) :=
  (Ω.isPositiveUnitary D E).1

/-- The `1 ⊠ 1` isomorphism is given by a unitary. -/
theorem VacuumFusion.exists_unitary (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C) :
    ∃ W : (O.whiskerRight (O.vacuum D) E).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp D E)).sector.space, ∀ v, (Ω.hom D E).toCLM v = W v :=
  (Ω.isPositiveUnitary D E).2.1

/-- The components of the `1 ⊠ 1` isomorphism preserve norms. -/
theorem VacuumFusion.norm_hom (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C) (v) :
    ‖(Ω.hom D E).toCLM v‖ = ‖v‖ := by
  obtain ⟨W, hW⟩ := Ω.exists_unitary D E
  rw [hW, W.norm_map]

section Transport

variable {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {F₁ F₂ : Defect A C}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L M : DefectSector F₁ F₂}

/-- **A horizontal fusion transports along an isomorphism** of the fused sector. -/
theorem exists_fusion_congrTarget (c : HorizontalFusion S φ ψ H.sector K.sector L.sector)
    {T : (⟨A, C, F₁, F₂, L⟩ : SectorObj) ⟶ ⟨A, C, F₁, F₂, M⟩}
    (hu : SectorObj.upperFunctor.map T = 𝟙 (⟨A, C, F₁⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map T = 𝟙 (⟨A, C, F₂⟩ : DefectObj))
    (W : L.sector.space ≃ₗᵢ[ℂ] M.sector.space) (hW : ∀ v, T.toCLM v = W v) :
    ∃ h, ∀ ξ η, T.toCLM (c.iso (c.product.tmul ξ η)) =
      (⟨c.product, c.iso.trans W, h⟩ : HorizontalFusion S φ ψ H.sector K.sector M.sector).iso
        (c.product.tmul ξ η) := by
  have conj : ∀ {a : L.sector.space →L[ℂ] L.sector.space}
      {b : M.sector.space →L[ℂ] M.sector.space}, T.toCLM ∘L a = b ∘L T.toCLM →
      c.iso.symm.conjStarAlgEquiv a = (c.iso.trans W).symm.conjStarAlgEquiv b := fun {a b} hab =>
    ContinuousLinearMap.ext fun v => congrArg c.iso.symm <| W.injective <| (hW _).symm.trans <|
      (DFunLike.congr_fun hab (c.iso v)).trans <| (congrArg b (hW _)).trans
        (W.apply_symm_apply _).symm
  have upper : ∀ I h x, T.toCLM ∘L L.sector.upper I h x = M.sector.upper I h x ∘L T.toCLM :=
    fun I h x => (T.comm_upper I h x).trans <| congrArg (fun y => M.sector.upper I h y ∘L T.toCLM)
      (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :)
  have lower : ∀ I h x, T.toCLM ∘L L.sector.lower I h x = M.sector.lower I h x ∘L T.toCLM :=
    fun I h x => (T.comm_lower I h x).trans <| congrArg (fun y => M.sector.lower I h y ∘L T.toCLM)
      (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.isHorizontalFusionUnitary.halves
  exact ⟨isHorizontalFusionUnitary_of_halves
    ⟨fun x => conj (upper _ _ _) ▸ h₁ x, fun y => conj (upper _ _ _) ▸ h₂ y,
      fun x => conj (lower _ _ _) ▸ h₃ x, fun y => conj (lower _ _ _) ▸ h₄ y⟩
    A.isConformal C.isConformal D₁.isDefect D₂.isDefect E₁.isDefect E₂.isDefect, fun ξ η => hW _⟩

end Transport

section Identities

variable {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {F₁ F₂ : Defect A C}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L V : DefectSector F₁ F₂}
  {r : HorizontalFusion S φ ψ H.sector K.sector L.sector}
  {c : HorizontalFusion S φ ψ H.sector K.sector V.sector}
  {T : L.sector.space →L[ℂ] V.sector.space}

/-- The value of identities, evaluated on elementary tensors. -/
theorem IsHorizontalValue.id_tmul
    (h : IsHorizontalValue r c (SectorHom.id ⟨A, B, D₁, E₁, H⟩) (SectorHom.id ⟨B, C, D₂, E₂, K⟩) T)
    (ξ ξ' : S.boundedVectors H.sector.firstBimodule) (hξ : ∀ v, ξ'.1 v = ξ.1 v)
    (η : K.sector.space) :
    T (r.iso (r.product.tmul ξ η)) = c.iso (c.product.tmul ξ' η) := by
  obtain ⟨W, hT⟩ := h
  obtain rfl := hT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  exact c.iso.symm_apply_eq.1 (hT.map_tmul ξ ξ' η hξ)

/-- Two presentations that agree on elementary tensors are compared by the identities. -/
theorem isHorizontalValue_id_of_tmul
    (hT : ∀ ξ η, T (r.iso (r.product.tmul ξ η)) = c.iso (c.product.tmul ξ η)) :
    IsHorizontalValue r c (SectorHom.id ⟨A, B, D₁, E₁, H⟩) (SectorHom.id ⟨B, C, D₂, E₂, K⟩) T := by
  obtain ⟨e, -, -, he⟩ := exists_fusionComparison r c
  have h : T = SectorHom.toCLM e.hom := HorizontalFusion.ext_tmul _ fun ξ η =>
    (hT ξ η).trans (he.id_tmul ξ ξ (fun _ => rfl) η).symm
  exact h ▸ he

end Identities

/-- **The `1 ⊠ 1` isomorphism presents the vacuum sector** of a fused defect as the fusion of the
two vacuum sectors, and the vertical identity expansions are the comparisons with it. -/
theorem VacuumFusion.exists_presentation (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C) :
    ∃ c : O.VacuumPresentation D E,
      IsHorizontalValue (O.rightFusion (O.vacuum D) E) c (SectorHom.id _) (SectorHom.id _)
          (Ω.hom D E).toCLM ∧
        ∀ l, IsVacuumExpansion O Ω D E (Ω.hom D E) l →
          IsHorizontalValue (O.leftFusion D (O.vacuum E)) c (SectorHom.id _) (SectorHom.id _)
            l.toCLM := by
  obtain ⟨W, hW⟩ := Ω.exists_unitary D E
  obtain ⟨hu, hl⟩ := Ω.hom_boundary D E
  obtain ⟨h, hT⟩ := exists_fusion_congrTarget (O.rightFusion (O.vacuum D) E) hu hl W hW
  exact ⟨⟨_, _, h⟩, isHorizontalValue_id_of_tmul hT, fun l hl =>
    hl.2 ▸ isHorizontalValue_id_of_tmul hT⟩

/-- **The left vertical identity expansion exists**, and it is an isomorphism. -/
theorem VacuumFusion.exists_expansionLeft (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C) :
    ∃ l : (⟨A, C, _, _, O.whiskerLeft D (O.vacuum E)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vacuum (O.comp D E)⟩, IsVacuumExpansion O Ω D E (Ω.hom D E) l.hom := by
  have := Ω.isIso_hom D E
  exact ⟨asIso (Ω.hom D E), rfl, rfl⟩

/-- There is one left vertical identity expansion. -/
theorem IsVacuumExpansion.eq_left {Ω : VacuumFusion O} {D : Defect A B} {E : Defect B C} {f f' g g'}
    (h : IsVacuumExpansion O Ω D E f g) (h' : IsVacuumExpansion O Ω D E f' g') : g = g' :=
  h.2.trans h'.2.symm

/-- The left vertical identity expansion lies over the identity of the upper defect. -/
theorem IsVacuumExpansion.upper_left {Ω : VacuumFusion O} {D : Defect A B} {E : Defect B C} {f g}
    (h : IsVacuumExpansion O Ω D E f g) :
    SectorObj.upperFunctor.map g = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) :=
  h.2 ▸ (Ω.hom_boundary D E).1

end FieldTheoryResults.ConformalNets

end
