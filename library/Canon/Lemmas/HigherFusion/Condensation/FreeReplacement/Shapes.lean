import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Completeness
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.ShapeSpace

/-!
# The conditions of complete n-fold Segal spaces as lifting properties

Suppose that restriction of a diagram along every subshape of a corepresented shape is a Kan
fibration.  Then its maps along epimorphisms are fibrations, the Segal and constancy conditions
say that restriction along certain subshapes is a trivial fibration, and completeness says the
same of restriction from the shape of two retraction triangles with a common side to a vertex.

## Main definitions

* `HigherFusion.HasFibrantRestrictions H`, `HigherFusion.retractionShape`.

## Main results

* `HigherFusion.rlp_gap_iff`, `HigherFusion.isHomotopyPullback_iff_rlp_gap`.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat

universe u

namespace HigherFusion

variable {D : Type} [SmallCategory D] {H : D ⥤ SSet.{u}}

/-- Restriction along every subshape of a corepresented shape is a Kan fibration. -/
def HasFibrantRestrictions (H : D ⥤ SSet.{u}) : Prop :=
  ∀ (c : D) (U : Subfunctor (corepresented.{u} c)), Fibration (shapeSpace.res U.ι H)

namespace shapeSpace

/-- Restriction along an isomorphism of shapes is an isomorphism. -/
instance isIso_res {P Q : D ⥤ Type u} (α : P ⟶ Q) [IsIso α] : IsIso (res α H) :=
  ⟨res (inv α) H, by rw [← res_comp, IsIso.inv_hom_id, res_id],
    by rw [← res_comp, IsIso.hom_inv_id, res_id]⟩

/-- An arrow acts as restriction along the arrow of corepresented shapes. -/
theorem map_eq {c c' : D} (f : c ⟶ c') :
    H.map f = (evalIso c H).inv ≫ res (corepresented.map.{u} f) H ≫ (evalIso c' H).hom := by
  rw [res_map_evalIso, Iso.inv_hom_id_assoc]

end shapeSpace

/-- An epimorphism induces injections between the corepresented presheaves. -/
theorem injective_corepresented_map {c c' : D} (f : c ⟶ c') [Epi f] (d : D) :
    Function.Injective ((corepresented.map.{u} f).app d) := fun p q h => by
  have e : f ≫ p.down = f ≫ q.down := congrArg ULift.down h
  exact ULift.ext _ _ ((cancel_epi f).1 e)

/-- The action of an arrow whose shape is a subshape is a fibration. -/
theorem HasFibrantRestrictions.fibration_map (hH : HasFibrantRestrictions H) {c c' : D}
    (f : c ⟶ c') [Epi f] : Fibration (H.map f) := by
  let α := corepresented.map.{u} f
  have : ∀ d, IsIso ((Subfunctor.toRange α).app d) := fun d =>
    (isIso_iff_bijective _).2 ⟨fun p q h => injective_corepresented_map f d
      (congrArg Subtype.val h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  have : IsIso (Subfunctor.toRange α) := NatIso.isIso_of_isIso_app _
  have := hH c (Subfunctor.range α)
  rw [shapeSpace.map_eq, show corepresented.map.{u} f =
    Subfunctor.toRange α ≫ (Subfunctor.range α).ι from rfl, shapeSpace.res_comp]
  infer_instance

section Glue

variable {c c₀ c₁ c₂ : D} (f₁ : c ⟶ c₁) (f₂ : c ⟶ c₂) {g₁ : c₁ ⟶ c₀} {g₂ : c₂ ⟶ c₀}

/-- The union of the images of two corepresented shapes. -/
def gluedShape : Subfunctor (corepresented.{u} c) :=
  Subfunctor.range (corepresented.map f₁) ⊔ Subfunctor.range (corepresented.map f₂)

/-- A functor sends a commutative square to a commutative square. -/
theorem map_comp_map_eq (H : D ⥤ SSet.{u}) (w : f₁ ≫ g₁ = f₂ ≫ g₂) :
    H.map f₁ ≫ H.map g₁ = H.map f₂ ≫ H.map g₂ := by
  rw [← H.map_comp, ← H.map_comp, w]

/-- When the two images meet in the image of the common shape, restriction to their union is
restriction to the pullback of the two values. -/
theorem exists_iso_gluedShape [Epi f₁] [Epi f₂] (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (hmeet : ∀ (d : D) (x : c₁ ⟶ d) (y : c₂ ⟶ d), f₁ ≫ x = f₂ ≫ y →
      ∃ z : c₀ ⟶ d, g₁ ≫ z = x ∧ g₂ ≫ z = y) :
    ∃ e : shapeSpace (gluedShape f₁ f₂).toFunctor H ≅ pullback (H.map g₁) (H.map g₂),
      pullback.lift (H.map f₁) (H.map f₂) (map_comp_map_eq f₁ f₂ H w) =
        (shapeSpace.evalIso c H).inv ≫ shapeSpace.res (gluedShape f₁ f₂).ι H ≫ e.hom := by
  let β : corepresented.{u} c₁ ⟶ (gluedShape f₁ f₂).toFunctor :=
    Subfunctor.lift (corepresented.map f₁) le_sup_left
  let γ : corepresented.{u} c₂ ⟶ (gluedShape f₁ f₂).toFunctor :=
    Subfunctor.lift (corepresented.map f₂) le_sup_right
  have hw : corepresented.map.{u} g₁ ≫ β = corepresented.map g₂ ≫ γ :=
    (cancel_mono (gluedShape f₁ f₂).ι).1 (by
      change corepresented.map g₁ ≫ corepresented.map f₁ =
        corepresented.map g₂ ≫ corepresented.map f₂
      rw [← corepresented.map_comp, ← corepresented.map_comp, w])
  have sq := shapeSpace.isPullback_of_glued (H := H) _ _ β γ hw
    (fun d p => p.2.imp (fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩) fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩)
    (fun d p q h => injective_corepresented_map f₁ d (congrArg Subtype.val h))
    (fun d p q h => injective_corepresented_map f₂ d (congrArg Subtype.val h))
    (fun d x y h => by
      obtain ⟨z, hx, hy⟩ := hmeet d x.down y.down (congrArg (fun p => ULift.down p.1) h)
      exact ⟨ULift.up z, ULift.ext _ _ hx, ULift.ext _ _ hy⟩)
  have sq' : IsPullback (shapeSpace.res β H ≫ (shapeSpace.evalIso c₁ H).hom)
      (shapeSpace.res γ H ≫ (shapeSpace.evalIso c₂ H).hom) (H.map g₁) (H.map g₂) :=
    sq.of_iso (Iso.refl _) (shapeSpace.evalIso _ _) (shapeSpace.evalIso _ _)
      (shapeSpace.evalIso _ _) (by simp) (by simp) (shapeSpace.res_map_evalIso _)
      (shapeSpace.res_map_evalIso _)
  refine ⟨sq'.isoPullback, pullback.hom_ext ?_ ?_⟩
  · rw [pullback.lift_fst, Category.assoc, Category.assoc, sq'.isoPullback_hom_fst,
      shapeSpace.map_eq f₁, ← reassoc_of% shapeSpace.res_comp β (gluedShape f₁ f₂).ι]
    rfl
  · rw [pullback.lift_snd, Category.assoc, Category.assoc, sq'.isoPullback_hom_snd,
      shapeSpace.map_eq f₂, ← reassoc_of% shapeSpace.res_comp γ (gluedShape f₁ f₂).ι]
    rfl

variable [Epi f₁] [Epi f₂] (w : f₁ ≫ g₁ = f₂ ≫ g₂)
  (hmeet : ∀ (d : D) (x : c₁ ⟶ d) (y : c₂ ⟶ d), f₁ ≫ x = f₂ ≫ y →
    ∃ z : c₀ ⟶ d, g₁ ≫ z = x ∧ g₂ ≫ z = y)

include hmeet in
/-- With fibrant restrictions the gap map of a square is a fibration. -/
theorem HasFibrantRestrictions.fibration_gap (hH : HasFibrantRestrictions H) :
    Fibration (pullback.lift (H.map f₁) (H.map f₂) (map_comp_map_eq f₁ f₂ H w)) := by
  obtain ⟨e, he⟩ := exists_iso_gluedShape (H := H) f₁ f₂ w hmeet
  have := hH c (gluedShape f₁ f₂)
  rw [he]
  infer_instance

include hmeet in
/-- The gap map lifts against monomorphisms exactly when the restriction to the glued shape does. -/
theorem rlp_gap_iff :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
        (pullback.lift (H.map f₁) (H.map f₂) (map_comp_map_eq f₁ f₂ H w)) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res (gluedShape f₁ f₂).ι H) := by
  obtain ⟨e, he⟩ := exists_iso_gluedShape (H := H) f₁ f₂ w hmeet
  rw [he, MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.monomorphisms SSet.{u}).rlp,
    MorphismProperty.cancel_right_of_respectsIso (MorphismProperty.monomorphisms SSet.{u}).rlp]

include w hmeet in
/-- The square of the two values is a homotopy pullback exactly when restriction to the union of
the two subshapes is a trivial fibration. -/
theorem isHomotopyPullback_iff_rlp_gap (hH : HasFibrantRestrictions H)
    (hK : ∀ d, SSet.KanComplex (H.obj d)) [Epi g₂] :
    IsHomotopyPullback (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res (gluedShape f₁ f₂).ι H) := by
  have := hK c₁
  have := hK c₂
  have := hK c₀
  have := hH.fibration_map g₂
  have := hH.fibration_gap f₁ f₂ w hmeet
  have hsq := isWeakEquivalence_hoPullback_lift_of_isPullback
    (IsPullback.of_hasPullback (H.map g₁) (H.map g₂)).flip
  have e := hoPullback.comp_lift
    (w := pullback.condition (f := H.map g₁) (g := H.map g₂))
    (pullback.lift (H.map f₁) (H.map f₂) (map_comp_map_eq f₁ f₂ H w))
  rw [← rlp_gap_iff f₁ f₂ w hmeet]
  constructor
  · intro h
    refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (hsq.of_comp_right ?_)
    rw [e]
    simpa only [pullback.lift_fst, pullback.lift_snd] using h.isWeakEquivalence_lift
  · intro h
    refine IsHomotopyPullback.of_isWeakEquivalence_lift (map_comp_map_eq f₁ f₂ H w) ?_
    have h' := (isWeakEquivalence_of_rlp_monomorphisms h).comp hsq
    rw [e] at h'
    simpa only [pullback.lift_fst, pullback.lift_snd] using h'

end Glue

/-- The action of an arrow with a section is an equivalence exactly when restriction along the
shape of the section is a trivial fibration. -/
theorem isWeakEquivalence_map_iff_rlp (hH : HasFibrantRestrictions H) {c c₀ : D} (f : c₀ ⟶ c)
    (v : c ⟶ c₀) (hv : f ≫ v = 𝟙 c₀) :
    IsWeakEquivalence (H.map f) ↔ (MorphismProperty.monomorphisms SSet.{u}).rlp
      (shapeSpace.res (Subfunctor.range (corepresented.map.{u} v)).ι H) := by
  have : Epi v := epi_of_epi_fac hv
  have := hH.fibration_map v
  have hid : IsWeakEquivalence (H.map f ≫ H.map v) := by
    rw [← H.map_comp, hv, H.map_id]
    exact isWeakEquivalence_id _
  let α := corepresented.map.{u} v
  have : ∀ d, IsIso ((Subfunctor.toRange α).app d) := fun d =>
    (isIso_iff_bijective _).2 ⟨fun p q h => injective_corepresented_map v d
      (congrArg Subtype.val h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  have : IsIso (Subfunctor.toRange α) := NatIso.isIso_of_isIso_app _
  have key : (MorphismProperty.monomorphisms SSet.{u}).rlp (H.map v) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp
        (shapeSpace.res (Subfunctor.range α).ι H) := by
    rw [shapeSpace.map_eq, show corepresented.map.{u} v =
      Subfunctor.toRange α ≫ (Subfunctor.range α).ι from rfl, shapeSpace.res_comp,
      Category.assoc, MorphismProperty.cancel_left_of_respectsIso
        (MorphismProperty.monomorphisms SSet.{u}).rlp,
      MorphismProperty.cancel_right_of_respectsIso (MorphismProperty.monomorphisms SSet.{u}).rlp]
  rw [← key]
  exact ⟨fun h => TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (h.of_comp_left hid),
    fun h => (isWeakEquivalence_of_rlp_monomorphisms h).of_comp_right hid⟩

section Retraction

variable {c₀ c₁ c₂ : D} (δ₀ δ₁ δ₂ : c₂ ⟶ c₁) (σ : c₀ ⟶ c₁) (src : c₁ ⟶ c₀)

/-- The shape of a triangle with degenerate long side. -/
noncomputable def retractionShape : D ⥤ Type u :=
  pushout (corepresented.map.{u} δ₁) (corepresented.map.{u} σ)

/-- The triangle of a retraction shape. -/
noncomputable abbrev retractionShape.triangle :
    corepresented.{u} c₂ ⟶ retractionShape.{u} δ₁ σ :=
  pushout.inl (corepresented.map.{u} δ₁) (corepresented.map.{u} σ)

/-- The shape of two retraction triangles, the first side of the first being the second side of
the second. -/
noncomputable def retractionsShape : D ⥤ Type u :=
  pushout (corepresented.map.{u} δ₂ ≫
      retractionShape.triangle.{u} δ₁ σ)
    (corepresented.map.{u} δ₀ ≫ retractionShape.triangle.{u} δ₁ σ)

/-- The vertex at the source of the common side of two retraction triangles. -/
noncomputable def retractionsVertex :
    corepresented.{u} c₀ ⟶ retractionsShape.{u} δ₀ δ₁ δ₂ σ :=
  corepresented.map src ≫ (corepresented.map δ₂ ≫
    retractionShape.triangle.{u} δ₁ σ) ≫ pushout.inl _ _

/-- Restriction of two retraction triangles to the source of their common side. -/
theorem rlp_retractionsVertex_iff :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
        (shapeSpace.res (retractionsVertex.{u} δ₀ δ₁ δ₂ σ src) H) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp
        ((pullback.fst (pullback.fst (H.map δ₁) (H.map σ) ≫ H.map δ₂)
          (pullback.fst (H.map δ₁) (H.map σ) ≫ H.map δ₀) ≫
            pullback.fst (H.map δ₁) (H.map σ) ≫ H.map δ₂) ≫ H.map src) := by
  have sq := (shapeSpace.isPullback_of_isPushout (H := H) (IsPushout.of_hasPushout
    (corepresented.map.{u} δ₁) (corepresented.map.{u} σ))).of_iso (Iso.refl _)
      (shapeSpace.evalIso c₂ H) (shapeSpace.evalIso c₀ H) (shapeSpace.evalIso c₁ H)
      (Category.id_comp _).symm (Category.id_comp _).symm (shapeSpace.res_map_evalIso _)
        (shapeSpace.res_map_evalIso _)
  obtain ⟨r, hr⟩ : ∃ r : shapeSpace (retractionShape δ₁ σ) H ≅ pullback (H.map δ₁) (H.map σ),
      shapeSpace.res (retractionShape.triangle.{u} δ₁ σ) H ≫
        (shapeSpace.evalIso c₂ H).hom = r.hom ≫ pullback.fst _ _ :=
    ⟨sq.isoPullback, sq.isoPullback_hom_fst.symm⟩
  have side : ∀ f : c₂ ⟶ c₁, shapeSpace.res (corepresented.map.{u} f ≫
      retractionShape.triangle.{u} δ₁ σ) H ≫
        (shapeSpace.evalIso c₁ H).hom = r.hom ≫ pullback.fst _ _ ≫ H.map f := fun f => by
    rw [shapeSpace.res_comp, Category.assoc, shapeSpace.res_map_evalIso, reassoc_of% hr]
  have sq₂ := (shapeSpace.isPullback_of_isPushout (H := H) (IsPushout.of_hasPushout
    (corepresented.map.{u} δ₂ ≫ retractionShape.triangle.{u} δ₁ σ)
    (corepresented.map.{u} δ₀ ≫ retractionShape.triangle.{u} δ₁ σ))).of_iso
      (Iso.refl _) r r (shapeSpace.evalIso c₁ H) (Category.id_comp _).symm (Category.id_comp _).symm
        (side δ₂) (side δ₀)
  obtain ⟨e, he⟩ : ∃ e : shapeSpace (retractionsShape δ₀ δ₁ δ₂ σ) H ≅
      pullback (pullback.fst (H.map δ₁) (H.map σ) ≫ H.map δ₂)
        (pullback.fst (H.map δ₁) (H.map σ) ≫ H.map δ₀),
      shapeSpace.res (pushout.inl _ _ : retractionShape.{u} δ₁ σ ⟶ retractionsShape.{u} δ₀ δ₁ δ₂ σ)
        H ≫
        r.hom = e.hom ≫ pullback.fst _ _ :=
    ⟨sq₂.isoPullback, sq₂.isoPullback_hom_fst.symm⟩
  have key : shapeSpace.res (retractionsVertex δ₀ δ₁ δ₂ σ src) H ≫
      (shapeSpace.evalIso c₀ H).hom = e.hom ≫ (pullback.fst _ _ ≫
        pullback.fst (H.map δ₁) (H.map σ) ≫ H.map δ₂) ≫ H.map src := by
    rw [retractionsVertex, shapeSpace.res_comp, Category.assoc, shapeSpace.res_map_evalIso]
    refine (congrArg (· ≫ (shapeSpace.evalIso c₁ H).hom ≫ H.map src)
      (shapeSpace.res_comp (H := H) (corepresented.map δ₂ ≫ retractionShape.triangle δ₁ σ)
        (pushout.inl _ _ : retractionShape.{u} δ₁ σ ⟶ retractionsShape.{u} δ₀ δ₁ δ₂ σ))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [reassoc_of% (side δ₂), reassoc_of% he]
    simp only [Category.assoc]
    exact Category.assoc _ _ _
  rw [← MorphismProperty.cancel_right_of_respectsIso (MorphismProperty.monomorphisms SSet.{u}).rlp
    _ (shapeSpace.evalIso c₀ H).hom, key,
    MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.monomorphisms SSet.{u}).rlp]

end Retraction

end HigherFusion
