/-
Isomorphisms of fused sectors from isomorphisms of their factors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.InterchangeSlices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit

/-!
# Fused isomorphisms of sectors

Isomorphisms of sectors over the identities of their defects fuse, horizontally and vertically, to
isomorphisms of the fused sectors.

## Main results

* `FurtherTheory.ConformalNets.exists_horizontalIso`: horizontal fusions.
* `FurtherTheory.ConformalNets.exists_verticalEquiv`: vertical fusions.
* `FurtherTheory.ConformalNets.exists_vacuumDoubling`: the vertical fusion of a sector with itself.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

section Horizontal

variable {A B C : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {F₁ F₂ : Defect A C}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
  {H H' : DefectSector D₁ E₁} {K K' : DefectSector D₂ E₂} {L L' : DefectSector F₁ F₂}

/-- An isomorphism of a defect over isomorphisms of nets that are identities. -/
theorem exists_defectIsoOver_of_eq_id {A B : Net} (D : BicolouredNet A B) {s : NetIso A A}
    {t : NetIso B B} (hs : s = NetIso.id A) (ht : t = NetIso.id B) :
    ∃ κ : DefectIsoOver s t D D, ∀ I x, κ.hom I x = x := by
  subst hs ht
  exact ⟨DefectIsoOver.id D, fun _ _ => rfl⟩

/-- The values of the identity of a defect. -/
theorem hom_apply_of_eq_id {X : DefectObj} {q : X ⟶ X} (hq : q = 𝟙 X) (I : BiInterval)
    (x : (X.defect.net.alg I).Elements) : q.iso.hom I x = x := by
  subst hq
  rfl

/-- A map of Connes fusions over the identity of the middle algebra is a fused operator. -/
theorem isFusedOperator_of_eq_id {M M' N P P' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
    {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N.alg}
    {Y' : Bimodule N.alg P'.alg} {L L' : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] {σ : NormalStarAlgHom N.alg N.alg}
    (hσ : σ = NormalStarAlgHom.id N.alg) {R : RelativeTensorProduct S X Y}
    {U : R.toBimodule.space ≃ₗᵢ[ℂ] L} {R' : RelativeTensorProduct S X' Y'}
    {U' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'} {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    {T : L →L[ℂ] L'} (h : IsConnesFusionMap σ R U R' U' f g T) :
    IsFusedOperator (NormalStarAlgHom.id _) R R' (LinearIsometryEquiv.refl ℂ S.space) f g
      ((U'.symm : L' →L[ℂ] R'.toBimodule.space) ∘L T ∘L (U : R.toBimodule.space →L[ℂ] L)) := by
  subst hσ
  obtain ⟨W, hW⟩ := h
  obtain rfl := hW.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  exact hW

/-- Morphisms over the identities fuse to one over the identities. -/
theorem exists_horizontalHom (c : HorizontalFusion S φ ψ H.sector K.sector L.sector)
    (c' : HorizontalFusion S φ ψ H'.sector K'.sector L'.sector)
    {f : (⟨A, B, D₁, E₁, H⟩ : SectorObj) ⟶ ⟨A, B, D₁, E₁, H'⟩}
    {g : (⟨B, C, D₂, E₂, K⟩ : SectorObj) ⟶ ⟨B, C, D₂, E₂, K'⟩}
    (hf : upperFunctor.map f = 𝟙 (⟨A, B, D₁⟩ : DefectObj) ∧
      lowerFunctor.map f = 𝟙 (⟨A, B, E₁⟩ : DefectObj))
    (hg : upperFunctor.map g = 𝟙 (⟨B, C, D₂⟩ : DefectObj) ∧
      lowerFunctor.map g = 𝟙 (⟨B, C, E₂⟩ : DefectObj)) :
    ∃ k : (⟨A, C, F₁, F₂, L⟩ : SectorObj) ⟶ ⟨A, C, F₁, F₂, L'⟩,
      (upperFunctor.map k = 𝟙 (⟨A, C, F₁⟩ : DefectObj) ∧
        lowerFunctor.map k = 𝟙 (⟨A, C, F₂⟩ : DefectObj)) ∧
      IsFusedOperator (NormalStarAlgHom.id _) c.product c'.product
        (LinearIsometryEquiv.refl ℂ S.space) f.toCLM g.toCLM
        ((c'.iso.symm : L'.sector.space →L[ℂ] c'.product.toBimodule.space) ∘L k.toCLM ∘L
          (c.iso : c.product.toBimodule.space →L[ℂ] L.sector.space)) := by
  have hs := congrArg DefectHom.src hf.1
  have ht := congrArg DefectHom.tgt hg.1
  obtain ⟨κ₁, h₁⟩ := exists_defectIsoOver_of_eq_id F₁.net hs ht
  obtain ⟨κ₂, h₂⟩ := exists_defectIsoOver_of_eq_id F₂.net hs ht
  obtain ⟨k, k₁, k₂, k₃, k₄, hk⟩ := exists_horizontalHom_over c c' f g
    ((congrArg DefectHom.tgt hf.1).trans (congrArg DefectHom.src hg.1).symm) κ₁ κ₂
    (fun x => (h₁ _ _).trans (congrArg _ (hom_apply_of_eq_id hf.1 _ x).symm))
    (fun y => (h₁ _ _).trans (congrArg _ (hom_apply_of_eq_id hg.1 _ y).symm))
    (fun x => (h₂ _ _).trans (congrArg _ (hom_apply_of_eq_id hf.2 _ x).symm))
    (fun y => (h₂ _ _).trans (congrArg _ (hom_apply_of_eq_id hg.2 _ y).symm))
  exact ⟨k, ⟨DefectHom.ext (k₁.trans hs) (k₂.trans ht) fun I x => (k₃ I x).trans (h₁ I x),
    DefectHom.ext (k₁.trans hs) (k₂.trans ht) fun I x => (k₄ I x).trans (h₂ I x)⟩,
    isFusedOperator_of_eq_id (congrArg (fun q => q.hom gluingInterval)
      (congrArg DefectHom.src hg.1)) hk⟩

/-- **Isomorphisms over the identities fuse horizontally** to an isomorphism over the identities. -/
theorem exists_horizontalIso (c : HorizontalFusion S φ ψ H.sector K.sector L.sector)
    (c' : HorizontalFusion S φ ψ H'.sector K'.sector L'.sector)
    (f : (⟨A, B, D₁, E₁, H⟩ : SectorObj) ≅ ⟨A, B, D₁, E₁, H'⟩)
    (g : (⟨B, C, D₂, E₂, K⟩ : SectorObj) ≅ ⟨B, C, D₂, E₂, K'⟩)
    (hf : upperFunctor.map f.hom = 𝟙 (⟨A, B, D₁⟩ : DefectObj) ∧
      lowerFunctor.map f.hom = 𝟙 (⟨A, B, E₁⟩ : DefectObj))
    (hg : upperFunctor.map g.hom = 𝟙 (⟨B, C, D₂⟩ : DefectObj) ∧
      lowerFunctor.map g.hom = 𝟙 (⟨B, C, E₂⟩ : DefectObj)) :
    ∃ k : (⟨A, C, F₁, F₂, L⟩ : SectorObj) ≅ ⟨A, C, F₁, F₂, L'⟩,
      (upperFunctor.map k.hom = 𝟙 (⟨A, C, F₁⟩ : DefectObj) ∧
        lowerFunctor.map k.hom = 𝟙 (⟨A, C, F₂⟩ : DefectObj)) ∧
      IsFusedOperator (NormalStarAlgHom.id _) c.product c'.product
        (LinearIsometryEquiv.refl ℂ S.space) f.hom.toCLM g.hom.toCLM
        ((c'.iso.symm : L'.sector.space →L[ℂ] c'.product.toBimodule.space) ∘L k.hom.toCLM ∘L
          (c.iso : c.product.toBimodule.space →L[ℂ] L.sector.space)) := by
  obtain ⟨k, ⟨k₁, k₂⟩, hk⟩ := exists_horizontalHom c c' hf hg
  obtain ⟨l, ⟨l₁, l₂⟩, hl⟩ := exists_horizontalHom c' c (map_inv_boundary f hf.1 hf.2)
    (map_inv_boundary g hg.1 hg.2)
  have pk : IsPairMap c c' f.hom.toCLM g.hom.toCLM k.toCLM := fun ξ ξ' η e =>
    hk.map_tmul ξ ξ' η fun v => DFunLike.congr_fun e v
  have pl : IsPairMap c' c f.inv.toCLM g.inv.toCLM l.toCLM := fun ξ ξ' η e =>
    hl.map_tmul ξ ξ' η fun v => DFunLike.congr_fun e v
  have h₁ := pl.comp hk.first_linear pk
  have h₂ := pk.comp hl.first_linear pl
  rw [show f.inv.toCLM ∘L f.hom.toCLM = ContinuousLinearMap.id ℂ _ from
    congrArg SectorHom.toCLM f.hom_inv_id, show g.inv.toCLM ∘L g.hom.toCLM =
      ContinuousLinearMap.id ℂ _ from congrArg SectorHom.toCLM g.hom_inv_id] at h₁
  rw [show f.hom.toCLM ∘L f.inv.toCLM = ContinuousLinearMap.id ℂ _ from
    congrArg SectorHom.toCLM f.inv_hom_id, show g.hom.toCLM ∘L g.inv.toCLM =
      ContinuousLinearMap.id ℂ _ from congrArg SectorHom.toCLM g.inv_hom_id] at h₂
  refine ⟨⟨k, l, Operations.sectorHom_eq ?_ ?_ (DFunLike.congr_fun
    (h₁.unique (commutesFirst_id _) (isPairMap_id c))), Operations.sectorHom_eq ?_ ?_
      (DFunLike.congr_fun (h₂.unique (commutesFirst_id _) (isPairMap_id c')))⟩, ⟨k₁, k₂⟩, hk⟩
  all_goals rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  · rw [k₁, l₁]; exact Category.id_comp _
  · rw [k₂, l₂]; exact Category.id_comp _
  · rw [k₁, l₁]; exact Category.id_comp _
  · rw [k₂, l₂]; exact Category.id_comp _

end Horizontal

section Vertical

open BiInterval (standard)

variable {A B : Net} {D D' E G G' : BicolouredNet A B} {S : StandardForm (E.alg standard).alg}
  {H : Sector D E} {K : Sector E G} {L : Sector D G} {H' : Sector D' E} {K' : Sector E G'}
  {L' : Sector D' G'} {a : H.space →L[ℂ] H'.space} {b : K.space →L[ℂ] K'.space}

/-- **Two linear maps fuse vertically.** -/
theorem exists_verticalMap (c : VerticalFusion S H K L) (c' : VerticalFusion S H' K' L')
    (ha : ∀ y, a ∘L (H.toBimodule.right y).unop = (H'.toBimodule.right y).unop ∘L a)
    (hb : ∀ x, b ∘L K.toBimodule.left x = K'.toBimodule.left x ∘L b) :
    ∃ V : L.space →L[ℂ] L'.space, IsFusedOperator (NormalStarAlgHom.id _) c.product c'.product
      (LinearIsometryEquiv.refl ℂ S.space) a b
      ((c'.iso.symm : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L V ∘L
        (c.iso : c.product.toBimodule.space →L[ℂ] L.space)) := by
  let R := VonNeumannAlgebra.ConnesFusion.fusion S H'.toBimodule K.toBimodule
  refine ⟨(c'.iso : c'.product.toBimodule.space →L[ℂ] L'.space) ∘L
    R.mapSecond c'.product b hb ∘L c.product.mapFirst R a ha ∘L
      (c.iso.symm : L.space →L[ℂ] c.product.toBimodule.space),
    isFusedOperator_of_linear ha hb fun ξ ξ' η e => ?_⟩
  show c'.iso.symm (c'.iso (R.mapSecond c'.product b hb (c.product.mapFirst R a ha
    (c.iso.symm (c.iso (c.product.tmul ξ η)))))) = _
  rw [c'.iso.symm_apply_apply, c.iso.symm_apply_apply]
  exact ((congrArg (R.mapSecond c'.product b hb) (c.product.mapFirst_tmul R a ha ξ η)).trans
    (R.mapSecond_tmul c'.product b hb _ η)).trans
      (congrArg (fun z => c'.product.tmul z (b η)) (Subtype.ext (ContinuousLinearMap.ext fun v =>
        (e v).symm)))

/-- **Two invertible linear maps fuse vertically to an invertible one.** -/
theorem exists_verticalEquiv (c : VerticalFusion S H K L) (c' : VerticalFusion S H' K' L')
    {a' : H'.space →L[ℂ] H.space} {b' : K'.space →L[ℂ] K.space}
    (ha : ∀ y, a ∘L (H.toBimodule.right y).unop = (H'.toBimodule.right y).unop ∘L a)
    (hb : ∀ x, b ∘L K.toBimodule.left x = K'.toBimodule.left x ∘L b)
    (h₁ : ∀ v, a' (a v) = v) (h₂ : ∀ v, a (a' v) = v) (h₃ : ∀ v, b' (b v) = v)
    (h₄ : ∀ v, b (b' v) = v) :
    ∃ V : L.space ≃L[ℂ] L'.space, IsFusedOperator (NormalStarAlgHom.id _) c.product c'.product
      (LinearIsometryEquiv.refl ℂ S.space) a b
      ((c'.iso.symm : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L (V : L.space →L[ℂ] L'.space) ∘L
        (c.iso : c.product.toBimodule.space →L[ℂ] L.space)) := by
  have ha' : ∀ y, a' ∘L (H'.toBimodule.right y).unop = (H.toBimodule.right y).unop ∘L a' :=
    fun y => ContinuousLinearMap.ext fun v => by
      refine Eq.trans ?_ (h₁ _)
      exact congrArg a' ((congrArg _ (h₂ v).symm).trans (DFunLike.congr_fun (ha y) (a' v)).symm)
  have hb' : ∀ x, b' ∘L K'.toBimodule.left x = K.toBimodule.left x ∘L b' :=
    fun x => ContinuousLinearMap.ext fun v => by
      refine Eq.trans ?_ (h₃ _)
      exact congrArg b' ((congrArg _ (h₄ v).symm).trans (DFunLike.congr_fun (hb x) (b' v)).symm)
  obtain ⟨V, hV⟩ := exists_verticalMap c c' ha hb
  obtain ⟨V', hV'⟩ := exists_verticalMap c' c ha' hb'
  have k₁ : V' ∘L V = ContinuousLinearMap.id ℂ _ := c.ext_tmul fun ξ η => by
    let ξ' := S.boundedVectorsComp (X := H.toBimodule) (X' := H'.toBimodule) a ha ξ
    refine (congrArg V' (c'.iso.symm_apply_eq.1 (hV.map_tmul ξ ξ' η fun _ => rfl))).trans ?_
    refine (c.iso.symm_apply_eq.1 (hV'.map_tmul ξ' ξ (b η) fun v => (h₁ _).symm)).trans ?_
    exact congrArg (fun w => c.iso (c.product.tmul ξ w)) (h₃ η)
  have k₂ : V ∘L V' = ContinuousLinearMap.id ℂ _ := c'.ext_tmul fun ξ η => by
    let ξ' := S.boundedVectorsComp (X := H'.toBimodule) (X' := H.toBimodule) a' ha' ξ
    refine (congrArg V (c.iso.symm_apply_eq.1 (hV'.map_tmul ξ ξ' η fun _ => rfl))).trans ?_
    refine (c'.iso.symm_apply_eq.1 (hV.map_tmul ξ' ξ (b' η) fun v => (h₂ _).symm)).trans ?_
    exact congrArg (fun w => c'.iso (c'.product.tmul ξ w)) (h₄ η)
  exact ⟨ContinuousLinearEquiv.equivOfInverse V V' (DFunLike.congr_fun k₁) (DFunLike.congr_fun k₂),
    hV⟩

end Vertical

section Doubling

variable {O : FieldTheoryResults.ConformalNets.Operations} {A B : FiniteNet}

/-- A morphism over the identity of the upper defect commutes with its algebras. -/
theorem comp_upper_of_map_eq_id {D E E' : Defect A B} {H : DefectSector D E}
    {H' : DefectSector D E'} {r : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E', H'⟩}
    (hr : SectorObj.upperFunctor.map r = 𝟙 (⟨A, B, D⟩ : DefectObj)) (I : BiInterval)
    (hI : I.IsUpper) (x : (D.net.alg I).Elements) :
    r.toCLM ∘L H.sector.upper I hI x = H'.sector.upper I hI x ∘L r.toCLM :=
  (r.comm_upper I hI x).trans (congrArg (fun y => H'.sector.upper I hI y ∘L r.toCLM)
    (congrArg (fun q : DefectHom ⟨A, B, D⟩ ⟨A, B, D⟩ => q.iso.hom I x) hr :))

/-- A morphism over the identity of the lower defect commutes with its algebras. -/
theorem comp_lower_of_map_eq_id {D D' E : Defect A B} {H : DefectSector D E}
    {H' : DefectSector D' E} {r : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D', E, H'⟩}
    (hr : SectorObj.lowerFunctor.map r = 𝟙 (⟨A, B, E⟩ : DefectObj)) (I : BiInterval)
    (hI : I.IsLower) (x : (E.net.alg I).Elements) :
    r.toCLM ∘L H.sector.lower I hI x = H'.sector.lower I hI x ∘L r.toCLM :=
  (r.comm_lower I hI x).trans (congrArg (fun y => H'.sector.lower I hI y ∘L r.toCLM)
    (congrArg (fun q : DefectHom ⟨A, B, E⟩ ⟨A, B, E⟩ => q.iso.hom I x) hr :))

/-- **An isomorphism with a vacuum sector doubles**: both rows of a vertical fusion with itself are
compared with those of the vacuum sector, which has its top identity. -/
theorem exists_vacuumDoubling {F : Defect A B} {W : DefectSector F F}
    (r : (⟨A, B, F, F, W⟩ : SectorObj) ≅ ⟨A, B, F, F, O.vacuum F⟩)
    (hu : upperFunctor.map r.hom = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hl : lowerFunctor.map r.hom = 𝟙 (⟨A, B, F⟩ : DefectObj)) :
    ∃ (j : (⟨A, B, F, F, O.vertical (O.vacuum F) (O.vacuum F)⟩ : SectorObj) ≅
        ⟨A, B, F, F, O.vacuum F⟩)
      (q : (O.vertical W W).sector.space ≃L[ℂ]
        (O.vertical (O.vacuum F) (O.vacuum F)).sector.space),
      O.IsTopUnit (O.vacuum F) j ∧
        IsFusedOperator (NormalStarAlgHom.id _) (O.verticalFusion W W).product
          (O.verticalFusion (O.vacuum F) (O.vacuum F)).product
          (LinearIsometryEquiv.refl ℂ (O.standard F).space) r.hom.toCLM r.hom.toCLM
          (((O.verticalFusion (O.vacuum F) (O.vacuum F)).iso.symm :
              (O.vertical (O.vacuum F) (O.vacuum F)).sector.space →L[ℂ] _) ∘L
            (q : (O.vertical W W).sector.space →L[ℂ] _) ∘L
              ((O.verticalFusion W W).iso : _ →L[ℂ] (O.vertical W W).sector.space)) := by
  obtain ⟨j, hj⟩ := O.exists_isTopUnit (O.vacuum F)
  have h₁ := Operations.toCLM_hom_inv r.symm
  have h₂ := Operations.toCLM_hom_inv r
  obtain ⟨q, hq⟩ := exists_verticalEquiv (O.verticalFusion W W)
    (O.verticalFusion (O.vacuum F) (O.vacuum F)) (fun y => comp_lower_of_map_eq_id hl _ _ _)
    (fun x => comp_upper_of_map_eq_id hu _ _ x) h₁ h₂ h₁ h₂
  exact ⟨j, q, hj, hq⟩

end Doubling

end FurtherTheory.ConformalNets

end
