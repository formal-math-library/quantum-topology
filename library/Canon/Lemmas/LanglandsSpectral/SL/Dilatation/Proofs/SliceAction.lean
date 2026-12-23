import Canon.Bridge.Proofs.InfinityCat.CoherentSliceVertices
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.CoherentSliceArrows

/-!
# Simplices of maps acting on slices of a coherent nerve

A simplex of maps from `B` to `A` carries the slice of the coherent nerve under `A` to the slice
under `B`, by precomposition at the bottom.  This is strictly natural for restriction on either
side, and at the constant simplex of a morphism it is restriction along it.

## Main definitions and results

* `LanglandsSpectral.SliceNerve.act`: the action.
* `LanglandsSpectral.SliceNerve.act_const`, `LanglandsSpectral.SliceNerve.restrictSlice_act`,
  `LanglandsSpectral.SliceNerve.act_restrictSlice`:
  constants and naturality on the two sides.
* `LanglandsSpectral.SliceNerve.lift_sliceVertex_id_act`:
  at the identity it is the family of the maps.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory InfinityCat InfinityCat.KanExtensions

noncomputable section

namespace LanglandsSpectral.SliceNerve

open CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A A' B B' r s : C}

/-- Precomposition with a morphism, on the lifted mapping objects. -/
def preHom (f : B' ⟶ B) (A : C) : liftedHom B A ⟶ liftedHom B' A :=
  SSet.uliftFunctor.{u, v}.map (sPrecomp f A)

/-- Composition with a morphism at the end, on the lifted mapping objects. -/
def postHom (B : C) (q : A ⟶ A') : liftedHom B A ⟶ liftedHom B A' where
  app d := ↾fun y => ULift.up (sComp y.down (constSimplex q d))
  naturality d d' θ := by
    ext y
    refine ULift.ext _ _ ?_
    change sComp ((sHom B A).map θ y.down) (constSimplex q d') =
      (sHom B A').map θ (sComp y.down (constSimplex q d))
    rw [sComp_map, map_constSimplex]

/-- A precomposed cylinder is the cylinder with the bottom composed with the constant simplices
of the morphism. -/
theorem restrictCylinder_eq_nerveMap {K : SSet.{max u v}} (f : r ⟶ s)
    (G : K ⊗ Δ[1] ⟶ SimplicialNerve C) (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf s)) :
    restrictCylinder f G hG =
      BottomAction.nerveMap (SSet.const (mapVertex f)) (isConstantAtZero_of_ι₀ G hG) := by
  refine (BottomAction.nerveMap_eq _ _ _
    (bot_of_ι₀ _ (ι₀_restrictCylinder f G hG)) (fun d x hx => ?_) ?_).symm
  · have hx' : x = SSet.ι₁.app d x.1 :=
      Prod.ext rfl (asOrderHom_injective fun l => hx ⟨l⟩)
    rw [hx']
    exact (congrArg (fun φ : K ⟶ SimplicialNerve C => φ.app d x.1)
      (ι₁_restrictCylinder f G hG)).symm
  · intro d x a b ha hb d' w
    let H := isConstantAtZero_of_ι₀ G hG
    let F : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) (AdjoinBottom.Obj s) :=
      (markedLift G hG).app d x
    have hF : (mapOfEnriched (AdjoinBottom.incl s)).app d F = G.app d x :=
      congrArg (fun φ : K ⊗ Δ[1] ⟶ SimplicialNerve C => φ.app d x) (markedLift_incl G hG)
    have hna : F.obj ⟨a⟩ = none := (isMarked_markedLift G hG d x a).2 ha
    have hnb : F.obj ⟨b⟩ ≠ none := fun hn =>
      absurd (hb.symm.trans ((isMarked_markedLift G hG d x b).1 hn)) (by decide)
    have hleg : (⟨s, (G.app d x).obj ⟨b⟩, (H.isBottomed x).leg ha hb w ⟨⟩⟩ :
        Σ P Q : C, (sHom P Q).obj d') = ⟨(F.obj ⟨a⟩).getD s, (F.obj ⟨b⟩).getD s,
          ((F.map ⟨a⟩ ⟨b⟩).app d' w).1⟩ :=
      (mk_sCast _ _ _).trans (congrArg (fun T : EnrichedFunctor SSet.{v}
          (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C =>
        (⟨T.obj ⟨a⟩, T.obj ⟨b⟩, (T.map ⟨a⟩ ⟨b⟩).app d' w⟩ : Σ P Q : C, (sHom P Q).obj d'))
          hF.symm)
    have hsc : ∀ {Q Q' : C} {z : (sHom s Q).obj d'} {P : C} {z' : (sHom P Q').obj d'}
        (hP : P = s), (⟨s, Q, z⟩ : Σ P Q : C, (sHom P Q).obj d') = ⟨P, Q', z'⟩ →
          (⟨r, Q, sComp (constSimplex f d') z⟩ : Σ P Q : C, (sHom P Q).obj d') =
            ⟨r, Q', sComp (constSimplex f d') (sCast hP rfl z')⟩ := by
      intro Q Q' z P z' hP h
      subst hP
      obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
      rw [eq_of_heq h]
      rfl
    suffices key : ∀ (X Y : Option C) (hX : X = none), Y ≠ none →
        ∀ z : ((AdjoinBottom.subcategory s).hom X Y).obj d',
        (⟨r, Y.getD s, sComp (constSimplex f d')
            (sCast (by rw [hX]; rfl : X.getD s = s) rfl z.1)⟩ : Σ P Q : C, (sHom P Q).obj d') =
          ⟨X.getD r, Y.getD r, (AdjoinBottom.restrictApp f X Y d' z).1⟩ from
      ((congrArg (fun z => (⟨r, (G.app d x).obj ⟨b⟩, sComp z _⟩ : Σ P Q : C, (sHom P Q).obj d'))
        (show _ = constSimplex f d' from ?_)).trans
        (hsc (by rw [hna]; rfl) hleg)).trans (key _ _ hna hnb _)
    · rfl
    intro X Y hX hY z
    subst hX
    match Y with
    | some _ => rfl
    | none => exact absurd rfl hY

/-- The cylinder of the slice under `r` after restriction. -/
theorem restrictSlice_cylinder (f : r ⟶ s) :
    (restrictSlice f ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf r) =
      restrictCylinder f (altSlice.cylinder (vertexOf s)) (altSlice.ι₀_cylinder) := by
  obtain ⟨G, v, h₀, h₁, hG⟩ := altSlice.exists_lift_eq (𝟙 (underSlice.{v, u} s))
  have hc : altSlice.cylinder (vertexOf s) =
      (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 (underSlice.{v, u} s)) ▷ Δ[1]) ≫ G := by
    rw [← altSlice.lift_cylinder G v h₀ h₁, hG, id_whiskerRight, Category.id_comp]
  refine Eq.trans ?_ ((comp_restrictCylinder f _ G (h₀.trans (SSet.comp_const _ _))).trans
    (restrictCylinder_congr f hc.symm _))
  rw [← altSlice.lift_cylinder (restrictCylinder f G (h₀.trans (SSet.comp_const _ _))) v
      ((ι₀_restrictCylinder f G _).trans (SSet.comp_const _ _).symm)
      ((ι₁_restrictCylinder f _ _).trans h₁), ← lift_restrictSlice f G v h₀ h₁, hG,
        Category.id_comp]

/-- The cylinder of the action. -/
def actCylinder (B A : C) :
    (underSlice A ⊗ liftedHom B A) ⊗ Δ[1] ⟶ SimplicialNerve C :=
  BottomAction.nerveMap (fst _ _ ≫ snd _ _) (isConstantAtZero_of_ι₀
    ((fst _ _ ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf A))
    (by rw [SSet.ι₀_comp_assoc, altSlice.ι₀_cylinder, SSet.comp_const]))

theorem ι₀_actCylinder (B A : C) :
    SSet.ι₀ ≫ actCylinder B A = SSet.const (vertexOf B) := by
  ext d x
  exact BottomAction.nerveMap_app_of_zero _ (isConstantAtZero_of_ι₀ _
    (by rw [SSet.ι₀_comp_assoc, altSlice.ι₀_cylinder, SSet.comp_const])) _ fun _ => rfl

theorem ι₁_actCylinder (B A : C) :
    SSet.ι₁ ≫ actCylinder B A = fst _ _ ≫ altSlice.forget _ := by
  ext d x
  refine (BottomAction.nerveMap_app_of_one _ (isConstantAtZero_of_ι₀ _
    (by rw [SSet.ι₀_comp_assoc, altSlice.ι₀_cylinder, SSet.comp_const])) _ fun _ => rfl).trans ?_
  exact congrArg (fun φ : underSlice.{v, u} A ⟶ SimplicialNerve C => φ.app d x.1)
    altSlice.ι₁_cylinder

/-- **The action of simplices of maps on slices.** -/
def act (B A : C) : underSlice A ⊗ liftedHom B A ⟶ underSlice B :=
  altSlice.lift ((snd _ _ ▷ Δ[1]) ≫ actCylinder B A) (fst _ _ ≫ altSlice.forget _)
    (by rw [SSet.ι₀_comp_assoc, ι₀_actCylinder, SSet.comp_const, SSet.comp_const])
    (by rw [SSet.ι₁_comp_assoc, ι₁_actCylinder])

@[reassoc]
theorem act_forget (B A : C) :
    act B A ≫ altSlice.forget _ = fst _ _ ≫ altSlice.forget _ :=
  altSlice.lift_forget' _ _ _ _

variable {Z : SSet.{max u v}}

/-- The cylinder of an acted family. -/
theorem comp_act_cylinder (φ : Z ⟶ underSlice A ⊗ liftedHom B A) :
    ((φ ≫ act B A) ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf B) =
      BottomAction.nerveMap (fst Z Δ[1] ≫ φ ≫ snd _ _) (isConstantAtZero_of_ι₀
        (((φ ≫ fst _ _) ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf A))
        (by rw [SSet.ι₀_comp_assoc, altSlice.ι₀_cylinder, SSet.comp_const])) := by
  have hc : (act B A ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf B) = actCylinder B A := by
    rw [act, altSlice.lift_cylinder, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
      Category.id_comp]
  rw [comp_whiskerRight_assoc, hc]
  refine (BottomAction.comp_nerveMap _ _ _).trans (BottomAction.nerveMap_congr _ _ _ ?_ ?_ ?_)
  · rw [whiskerRight_fst_assoc]
  · rw [comp_whiskerRight_assoc]
  · exact whiskerRight_snd _ _

/-- Maps to a slice agree with the cylinder of an action if their ends agree. -/
theorem eq_comp_act {g : Z ⟶ underSlice B} (φ : Z ⟶ underSlice A ⊗ liftedHom B A)
    (h₁ : g ≫ altSlice.forget _ = φ ≫ fst _ _ ≫ altSlice.forget _)
    (h₂ : (g ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf B) =
      BottomAction.nerveMap (fst Z Δ[1] ≫ φ ≫ snd _ _) (isConstantAtZero_of_ι₀
        (((φ ≫ fst _ _) ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf A))
        (by rw [SSet.ι₀_comp_assoc, altSlice.ι₀_cylinder, SSet.comp_const]))) :
    g = φ ≫ act B A :=
  altSlice.hom_ext_cylinder (h₂.trans (comp_act_cylinder φ).symm)
    (by rw [h₁, Category.assoc, act_forget])

/-- **The action of a constant simplex is restriction.** -/
theorem act_const (z : Z ⟶ underSlice A) (f : B ⟶ A) :
    lift z (SSet.const (mapVertex f)) ≫ act B A = z ≫ restrictSlice f := by
  refine (eq_comp_act _ ?_ ?_).symm
  · rw [lift_fst_assoc, Category.assoc, restrictSlice_forget]
  · rw [comp_whiskerRight_assoc, restrictSlice_cylinder, comp_restrictCylinder,
      restrictCylinder_eq_nerveMap]
    refine BottomAction.nerveMap_congr _ _ _ ?_ ?_ rfl
    · rw [lift_snd, SSet.comp_const]
    · rw [lift_fst]

/-- **Naturality of the action at the end.** -/
theorem restrictSlice_act (B : C) (q : A' ⟶ A) :
    (restrictSlice q ▷ liftedHom B A') ≫ act B A' =
      (underSlice A ◁ postHom B q) ≫ act B A := by
  refine eq_comp_act _ ?_ ?_
  · rw [Category.assoc, act_forget, whiskerRight_fst_assoc, restrictSlice_forget,
      whiskerLeft_fst_assoc]
  · rw [comp_act_cylinder]
    have h : ((restrictSlice q ▷ liftedHom B A' ≫ fst _ _) ▷ Δ[1]) ≫
        altSlice.cylinder (vertexOf A') = BottomAction.nerveMap (SSet.const (mapVertex q))
          (isConstantAtZero_of_ι₀ ((fst (underSlice A) (liftedHom B A') ▷ Δ[1]) ≫
            altSlice.cylinder (vertexOf A))
            (by rw [SSet.ι₀_comp_assoc, altSlice.ι₀_cylinder, SSet.comp_const])) := by
      rw [whiskerRight_fst, comp_whiskerRight_assoc, restrictSlice_cylinder,
        comp_restrictCylinder, restrictCylinder_eq_nerveMap]
    refine (BottomAction.nerveMap_congr _ _ _ rfl h rfl).trans
      ((BottomAction.nerveMap_nerveMap (SSet.const (mapVertex q)) _ _
        (fst _ Δ[1] ≫ (underSlice A ◁ postHom B q) ≫ snd _ _) (fun d x => ?_) ?_).trans ?_)
    · rfl
    · rw [← h]
      exact isConstantAtZero_of_ι₀ _ (by rw [SSet.ι₀_comp_assoc, altSlice.ι₀_cylinder,
        SSet.comp_const])
    · exact BottomAction.nerveMap_congr _ _ _ rfl (by rw [whiskerLeft_fst]) rfl

/-- **Naturality of the action at the start.** -/
theorem act_restrictSlice (f : B' ⟶ B) (A : C) :
    act B A ≫ restrictSlice f = (underSlice A ◁ preHom f A) ≫ act B' A := by
  refine eq_comp_act _ ?_ ?_
  · rw [Category.assoc, restrictSlice_forget, act_forget, whiskerLeft_fst_assoc]
  · have h : (act B A ▷ Δ[1]) ≫ altSlice.cylinder (vertexOf B) = actCylinder B A := by
      rw [act, altSlice.lift_cylinder, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
        Category.id_comp]
    rw [comp_whiskerRight_assoc, restrictSlice_cylinder, comp_restrictCylinder,
      restrictCylinder_eq_nerveMap]
    refine (BottomAction.nerveMap_congr _ _ _ rfl h rfl).trans
      ((BottomAction.nerveMap_nerveMap (fst _ _ ≫ snd _ _) _ _
        (fst _ Δ[1] ≫ (underSlice A ◁ preHom f A) ≫ snd _ _) (fun d x => ?_) ?_).trans ?_)
    · rfl
    · exact isConstantAtZero_of_ι₀ _ (ι₀_actCylinder B A)
    · exact BottomAction.nerveMap_congr _ _ _ rfl (by rw [whiskerLeft_fst]) rfl

/-- **At the identity the action is the family of the maps.** -/
theorem lift_sliceVertex_id_act (B A : C) :
    lift (SSet.const (sliceVertex (𝟙 A))) (𝟙 (liftedHom B A)) ≫ act B A = familyInSlice B A := by
  refine (eq_comp_act _ ?_ ?_).symm
  · rw [familyInSlice_forget, lift_fst_assoc, SSet.const_comp, forget_sliceVertex]
  · rw [familyInSlice, altSlice.lift_cylinder, ← comp_whiskerRight_assoc, lift_snd,
      id_whiskerRight, Category.id_comp]
    refine BottomAction.nerveMap_congr _ _ _ (by rw [lift_snd, Category.comp_id]) ?_ rfl
    have hc : (SSet.yonedaEquiv.symm (sliceVertex (𝟙 A)) ▷ Δ[1]) ≫
        altSlice.cylinder (vertexOf A) = SSet.const (vertexOf A) := by
      rw [altSlice.edgeVertex_cylinder]
      have he : (morphismEdge (𝟙 A)).edge = (SimplicialNerve C).σ 0 (vertexOf A) := by
        refine Eq.trans ?_ (NatTrans.naturality_apply (ofNerve C) (SimplexCategory.σ 0).op _)
        exact congrArg ((ofNerve C).app _) (nerve.σ₀_mk₀_eq A).symm
      rw [show SSet.yonedaEquiv.symm (morphismEdge (𝟙 A)).edge =
          (SSet.const (vertexOf A) : (Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C) from by
        rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_const_one, he], SSet.comp_const]
    rw [lift_fst, show (SSet.const (sliceVertex (𝟙 A)) : liftedHom B A ⟶ underSlice A) =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm (sliceVertex (𝟙 A)) from by
      rw [(Equiv.symm_apply_eq _).2 (SSet.yonedaEquiv_const _).symm, SSet.comp_const],
      comp_whiskerRight_assoc, hc, SSet.comp_const]

end LanglandsSpectral.SliceNerve
