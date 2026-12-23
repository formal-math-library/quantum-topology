/-
The tensor product on charts.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Pairing

/-!
# The tensor product on charts

The tensor product of the bicategory and the convolution of graded 2-vector spaces together form
a pseudofunctor on charts. Its constraints are those of the two tensor products.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.over_of_pointTensor`: a criterion for cells out of tensor products.
* `HigherFusion.IsSimpleGroup.chartTensor`: the pseudofunctor.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {MD : MonoidalBicategory D}
  {G : Type} {X : G → D}

/-- A pair of 2-morphisms is compatible as soon as it is so at the vectors of the summands. -/
theorem Chart.over_of_singles (hX : IsSimpleFamily k X) {A B : Chart k X} {p q : A ⟶ B}
    (η : p.hom ⟶ q.hom) (ξ : p.shape ⟶ q.shape)
    (h : ∀ x, (A.eval _).obj (single (pointPlace x rfl)) ◁ η ≫
        (q.sq (single (pointPlace x rfl))).hom =
      (p.sq (single (pointPlace x rfl))).hom ≫
        (B.eval _).map (single (pointPlace x rfl) ◁ ξ)) :
    ∀ g (u : point g ⟶ A.shape),
      (A.eval g).obj u ◁ η ≫ (q.sq u).hom = (p.sq u).hom ≫ (B.eval g).map (u ◁ ξ) := by
  obtain ⟨θ, rfl⟩ := Chart.Cell.exists_of_shape hX p q ξ
  suffices hη : η = θ.hom by
    subst hη
    exact θ.over
  refine A.legs.eq_of_whiskerLeft fun x => ?_
  have h' : (A.eval _).obj (single (pointPlace x rfl)) ◁ η =
      (A.eval _).obj (single (pointPlace x rfl)) ◁ θ.hom := by
    rw [← cancel_mono (q.sq (single (pointPlace x rfl))).hom, h, θ.over]
  rw [← cancel_epi ((A.evalLeg x).hom ▷ p.hom)]
  exact (whisker_exchange _ _).symm.trans
    ((congrArg (· ≫ _) h').trans (whisker_exchange _ _))

variable [Group G] (hS : IsSimpleGroup k MD X) (hM : MD.IsLinear k)

namespace IsSimpleGroup

variable {A B A' B' A'' B'' : Chart k X}

/-- A pair of 2-morphisms out of a tensor product is compatible as soon as it is so at the
products of functors out of points. -/
theorem over_of_pointTensor {C : Chart k X} {p q : hS.tensorChart hM A B ⟶ C}
    (η : p.hom ⟶ q.hom) (ξ : p.shape ⟶ q.shape)
    (H : ∀ {g h : G} (u : point g ⟶ A.shape) (w : point h ⟶ B.shape),
      ((hS.tensorChart hM A B).eval (g * h)).obj (pointTensor u w) ◁ η ≫
          (q.sq (pointTensor u w)).hom =
        (p.sq (pointTensor u w)).hom ≫ (C.eval (g * h)).map (pointTensor u w ◁ ξ)) :
    ∀ g (v : point g ⟶ (hS.tensorChart hM A B).shape),
      ((hS.tensorChart hM A B).eval g).obj v ◁ η ≫ (q.sq v).hom =
        (p.sq v).hom ≫ (C.eval g).map (v ◁ ξ) := by
  refine Chart.over_of_singles hS.isSimpleFamily η ξ ?_
  rintro ⟨x, y⟩
  change ((hS.tensorChart hM A B).eval (A.shape.deg x * B.shape.deg y)).obj
      (single (pointPlace (A := (hS.tensorChart hM A B).shape) (x, y) rfl)) ◁ η ≫
        (q.sq (single (pointPlace (A := (hS.tensorChart hM A B).shape) (x, y) rfl))).hom =
    (p.sq (single (pointPlace (A := (hS.tensorChart hM A B).shape) (x, y) rfl))).hom ≫
      (C.eval (A.shape.deg x * B.shape.deg y)).map
        (single (pointPlace (A := (hS.tensorChart hM A B).shape) (x, y) rfl) ◁ ξ)
  have hn := p.sq_natural (pointTensorSingle x rfl y rfl).hom
  have hn' := q.sq_natural (pointTensorSingle x rfl y rfl).hom
  refine (cancel_epi (((hS.tensorChart hM A B).eval _).map
    (pointTensorSingle x rfl y rfl).hom ▷ p.hom)).1 ?_
  rw [← whisker_exchange_assoc, hn', reassoc_of% (H (single (pointPlace x rfl))
    (single (pointPlace y rfl))), reassoc_of% hn, ← Functor.map_comp, ← Functor.map_comp,
    whisker_exchange]

/-- The tensor product of two cells. -/
@[implicit_reducible]
def tensorCell {p p' : A ⟶ A'} {q q' : B ⟶ B'} (η : p ⟶ p') (θ : q ⟶ q') :
    hS.tensorLift hM p q ⟶ hS.tensorLift hM p' q' where
  hom := MD.tensorHom₂ η.hom θ.hom
  shape := tensorMap₂ η.shape θ.shape
  over := hS.over_of_pointTensor hM (p := hS.tensorLift hM p q) (q := hS.tensorLift hM p' q')
    (MD.tensorHom₂ η.hom θ.hom) (tensorMap₂ η.shape θ.shape) fun u w => by
    rw [tensorLift_sq, tensorLift_sq]
    exact hS.pairSq_natural₂ hM u w η θ

variable {g h : G} (u : point g ⟶ A.shape) (w : point h ⟶ B.shape)

/-- The action of the tensor product of identity lifts. -/
theorem pairSq_id :
    ((hS.tensorChart hM A B).eval (g * h)).obj (pointTensor u w) ◁
          (MD.tensor.mapId (A.obj, B.obj)).hom ≫
        (ρ_ _).hom ≫ ((hS.tensorChart hM A B).eval (g * h)).map (ρ_ (pointTensor u w)).inv =
      (hS.pairSq hM u w (𝟙 A) (𝟙 B)).hom ≫ ((hS.tensorChart hM A B).eval (g * h)).map
        (pointTensor u w ◁ (relabel (Equiv.refl _) (tensorId_src A.shape B.shape)
          (tensorId_tgt A.shape B.shape)).hom) := by
  have e : (tensorator MD.tensor ((A.eval g).obj u) (𝟙 A.obj) ((B.eval h).obj w) (𝟙 B.obj)).hom ≫
        MD.tensorHom₂ (Chart.Lift.sq (𝟙 A : A ⟶ A) u).hom (Chart.Lift.sq (𝟙 B : B ⟶ B) w).hom =
      (MD.tensorHom ((A.eval g).obj u) ((B.eval h).obj w) ◁
          (MD.tensor.mapId (A.obj, B.obj)).hom ≫ (ρ_ _).hom) ≫
        MD.tensorHom₂ ((A.eval g).map (ρ_ u).inv) ((B.eval h).map (ρ_ w).inv) := by
    rw [Chart.id_sq, Chart.id_sq, tensorHom₂_comp,
      show MD.tensorHom₂ (ρ_ ((A.eval g).obj u)).hom (ρ_ ((B.eval h).obj w)).hom = _ from
        MD.tensor.map₂_right_unitor ((A.eval g).obj u ×ₘ (B.eval h).obj w)]
    simp [tensorator]
  have e2 : pointTensor₂ (ρ_ u).inv (ρ_ w).inv ≫
        (pointTensorComp u w (𝟙 A.shape) (𝟙 B.shape)).inv ≫
        pointTensor u w ◁ (relabel (Equiv.refl _) (tensorId_src A.shape B.shape)
          (tensorId_tgt A.shape B.shape)).hom = (ρ_ (pointTensor u w)).inv := by
    exact pointTensorComp_id u w
  simp only [pairSq, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Chart.id_shape, Chart.id_hom]
  change _ = _ ≫ (α_ _ _ _).hom ≫ _ ◁ (_ ≫ MD.tensorHom₂ _ _) ≫ _
  rw [e, whiskerLeft_comp, Category.assoc, reassoc_of% (hS.pairing_natural hM (ρ_ u).inv
    (ρ_ w).inv), ← Functor.map_comp, ← Functor.map_comp, e2, whiskerLeft_comp, Category.assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
  rw [whiskerLeft_rightUnitor, Category.assoc, Iso.hom_inv_id_assoc]
  erw [rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The action of the tensor product of composite lifts. -/
theorem pairSq_comp (p : A ⟶ A') (p' : A' ⟶ A'') (q : B ⟶ B') (q' : B' ⟶ B'') :
    ((hS.tensorChart hM A B).eval (g * h)).obj (pointTensor u w) ◁
          (tensorator MD.tensor p.hom p'.hom q.hom q'.hom).inv ≫
        (α_ _ _ _).inv ≫ (hS.pairSq hM u w p q).hom ▷ MD.tensorHom p'.hom q'.hom ≫
          ((hS.tensorLift hM p' q').sq (pointTensor u w ≫ tensorMap p.shape q.shape)).hom ≫
            ((hS.tensorChart hM A'' B'').eval (g * h)).map
              (α_ (pointTensor u w) (tensorMap p.shape q.shape)
                (tensorMap p'.shape q'.shape)).hom =
      (hS.pairSq hM u w (p ≫ p') (q ≫ q')).hom ≫
        ((hS.tensorChart hM A'' B'').eval (g * h)).map (pointTensor u w ◁
          (relabel (GradedTwoVect.interchange p.shape p'.shape q.shape q'.shape)
            (interchange_src p.shape p'.shape q.shape q'.shape)
            (interchange_tgt p.shape p'.shape q.shape q'.shape)).hom) := by
  let C₁ := hS.tensorChart hM A' B'
  let C₂ := hS.tensorChart hM A'' B''
  -- the action of the second lift at the composite of the first
  have e0 : ((hS.tensorLift hM p' q').sq (pointTensor u w ≫ tensorMap p.shape q.shape)).hom =
      (C₁.eval (g * h)).map (pointTensorComp u w p.shape q.shape).hom ▷
          MD.tensorHom p'.hom q'.hom ≫
        (hS.pairSq hM (u ≫ p.shape) (w ≫ q.shape) p' q').hom ≫
        (C₂.eval (g * h)).map ((pointTensorComp u w p.shape q.shape).inv ▷
          tensorMap p'.shape q'.shape) := by
    have hn := (hS.tensorLift hM p' q').sq_natural (pointTensorComp u w p.shape q.shape).hom
    change (C₁.eval (g * h)).map (pointTensorComp u w p.shape q.shape).hom ▷
      MD.tensorHom p'.hom q'.hom ≫ _ = _ ≫ (C₂.eval (g * h)).map
        ((pointTensorComp u w p.shape q.shape).hom ▷ tensorMap p'.shape q'.shape) at hn
    rw [← tensorLift_sq, reassoc_of% hn, ← Functor.map_comp, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, CategoryTheory.Functor.map_id, Category.comp_id]
  -- the tensorators
  have e1 : MD.tensorHom ((A.eval g).obj u) ((B.eval h).obj w) ◁
          (tensorator MD.tensor p.hom p'.hom q.hom q'.hom).inv ≫
        (α_ _ _ _).inv ≫
        ((tensorator MD.tensor _ _ _ _).hom ≫ MD.tensorHom₂ (p.sq u).hom (q.sq w).hom) ▷
          MD.tensorHom p'.hom q'.hom ≫
        (tensorator MD.tensor _ _ _ _).hom ≫
        MD.tensorHom₂ (p'.sq (u ≫ p.shape)).hom (q'.sq (w ≫ q.shape)).hom ≫
        MD.tensorHom₂ ((A''.eval g).map (α_ u p.shape p'.shape).hom)
          ((B''.eval h).map (α_ w q.shape q'.shape).hom) =
      (tensorator MD.tensor ((A.eval g).obj u) (p.hom ≫ p'.hom) ((B.eval h).obj w)
          (q.hom ≫ q'.hom)).hom ≫
        MD.tensorHom₂ (Chart.Lift.sq (p ≫ p') u).hom (Chart.Lift.sq (q ≫ q') w).hom := by
    have ha : MD.tensorHom₂ (α_ ((A.eval g).obj u) p.hom p'.hom).inv
          (α_ ((B.eval h).obj w) q.hom q'.hom).inv =
        (tensorator MD.tensor _ _ _ _).inv ≫
          MD.tensorHom ((A.eval g).obj u) ((B.eval h).obj w) ◁
            (tensorator MD.tensor p.hom p'.hom q.hom q'.hom).inv ≫
          (α_ _ _ _).inv ≫
          (tensorator MD.tensor _ _ _ _).hom ▷ MD.tensorHom p'.hom q'.hom ≫
          (tensorator MD.tensor _ _ _ _).hom := by
      refine (cancel_epi (MD.tensorHomIso (α_ ((A.eval g).obj u) p.hom p'.hom)
        (α_ ((B.eval h).obj w) q.hom q'.hom)).hom).1 ?_
      change MD.tensorHom₂ (α_ ((A.eval g).obj u) p.hom p'.hom).hom
        (α_ ((B.eval h).obj w) q.hom q'.hom).hom ≫ _ = MD.tensorHom₂
        (α_ ((A.eval g).obj u) p.hom p'.hom).hom (α_ ((B.eval h).obj w) q.hom q'.hom).hom ≫ _
      rw [← tensorHom₂_comp, Iso.hom_inv_id, Iso.hom_inv_id, tensorHom₂_id,
        tensorHom₂_associator]
      simp
    rw [Chart.comp_sq, Chart.comp_sq, tensorHom₂_comp, tensorHom₂_comp, tensorHom₂_comp,
      tensorHom₂_whiskerRight, ha]
    simp
  have e2 : pointTensor₂ (α_ u p.shape p'.shape).hom (α_ w q.shape q'.shape).hom ≫
        (pointTensorComp u w (p.shape ≫ p'.shape) (q.shape ≫ q'.shape)).inv ≫
        pointTensor u w ◁ (relabel (GradedTwoVect.interchange p.shape p'.shape q.shape q'.shape)
          (interchange_src p.shape p'.shape q.shape q'.shape)
          (interchange_tgt p.shape p'.shape q.shape q'.shape)).hom =
      (pointTensorComp (u ≫ p.shape) (w ≫ q.shape) p'.shape q'.shape).inv ≫
        (pointTensorComp u w p.shape q.shape).inv ▷ tensorMap p'.shape q'.shape ≫
        (α_ _ _ _).hom := by
    rw [← cancel_epi (pointTensorComp (u ≫ p.shape) (w ≫ q.shape) p'.shape q'.shape).hom,
      Iso.hom_inv_id_assoc,
      ← cancel_epi ((pointTensorComp u w p.shape q.shape).hom ▷ tensorMap p'.shape q'.shape),
      hom_inv_whiskerRight_assoc, ← cancel_epi (α_ _ _ _).inv, Iso.inv_hom_id,
      ← cancel_epi (pointTensor u w ◁ (relabel
          (GradedTwoVect.interchange p.shape p'.shape q.shape q'.shape)
          (interchange_src p.shape p'.shape q.shape q'.shape)
          (interchange_tgt p.shape p'.shape q.shape q'.shape)).hom), Category.comp_id,
      reassoc_of% (pointTensorComp_comp u w p.shape p'.shape q.shape q'.shape),
      Iso.hom_inv_id_assoc]
  have e3 := congrArg ((C₂.eval (g * h)).map) e2
  simp only [Functor.map_comp] at e3
  rw [e0]
  simp only [pairSq, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Chart.comp_shape, Chart.comp_hom, comp_whiskerRight]
  change _ = _ ≫ _ ≫ _ ◁ (_ ≫ MD.tensorHom₂ _ _) ≫ _
  rw [← e1]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (hS.pairing_natural hM (α_ u p.shape p'.shape).hom (α_ w q.shape q'.shape).hom)]
  erw [e3]
  simp only [tensorHomIso_hom_eq, comp_whiskerRight, whisker_assoc, Category.assoc,
    Iso.inv_hom_id_assoc]
  erw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
  simp
  rfl

/-- The tensor product of identity lifts is the identity lift. -/
def tensorLiftId (A B : Chart k X) :
    hS.tensorLift hM (𝟙 A) (𝟙 B) ≅ 𝟙 (hS.tensorChart hM A B) :=
  Chart.isoMk (MD.tensor.mapId (A.obj, B.obj))
    (relabel (Equiv.refl _) (tensorId_src A.shape B.shape) (tensorId_tgt A.shape B.shape))
    (hS.over_of_pointTensor hM (p := hS.tensorLift hM (𝟙 A) (𝟙 B))
      (q := 𝟙 (hS.tensorChart hM A B)) _ _ fun u w => by
      rw [tensorLift_sq, Chart.id_sq]
      exact hS.pairSq_id hM u w)

/-- The tensor product of composite lifts is the composite of the tensor products. -/
def tensorLiftComp (p : A ⟶ A') (p' : A' ⟶ A'') (q : B ⟶ B') (q' : B' ⟶ B'') :
    hS.tensorLift hM (p ≫ p') (q ≫ q') ≅ hS.tensorLift hM p q ≫ hS.tensorLift hM p' q' :=
  Chart.isoMk (tensorator MD.tensor p.hom p'.hom q.hom q'.hom).symm
    (relabel (GradedTwoVect.interchange p.shape p'.shape q.shape q'.shape)
      (interchange_src p.shape p'.shape q.shape q'.shape)
      (interchange_tgt p.shape p'.shape q.shape q'.shape))
    (hS.over_of_pointTensor hM (p := hS.tensorLift hM (p ≫ p') (q ≫ q'))
      (q := hS.tensorLift hM p q ≫ hS.tensorLift hM p' q') _ _ fun {g h} u w => by
      rw [tensorLift_sq, Chart.comp_sq, tensorLift_sq]
      exact hS.pairSq_comp hM u w p p' q q')

/-- The tensor product on charts. -/
@[implicit_reducible]
def chartTensor : Chart k X × Chart k X ⥤ᵖ Chart k X where
  obj P := hS.tensorChart hM P.1 P.2
  map f := hS.tensorLift hM f.1 f.2
  map₂ η := hS.tensorCell hM η.1 η.2
  map₂_id f := Chart.Cell.ext (MD.tensor.map₂_id (f.1.hom ×ₘ f.2.hom))
    ((GradedTwoVect.tensor k G).map₂_id (f.1.shape ×ₘ f.2.shape))
  map₂_comp {_ _ f g h} η θ := Chart.Cell.ext
    (tensorHom₂_comp η.1.hom θ.1.hom η.2.hom θ.2.hom)
    ((GradedTwoVect.tensor k G).map₂_comp (f := f.1.shape ×ₘ f.2.shape)
      (g := g.1.shape ×ₘ g.2.shape) (h := h.1.shape ×ₘ h.2.shape)
      (η.1.shape ×ₘ η.2.shape) (θ.1.shape ×ₘ θ.2.shape))
  mapId P := hS.tensorLiftId hM P.1 P.2
  mapComp f g := hS.tensorLiftComp hM f.1 g.1 f.2 g.2
  map₂_whisker_left f g h η := Chart.Cell.ext
    (MD.tensor.map₂_whisker_left (f.1.hom ×ₘ f.2.hom) (g := g.1.hom ×ₘ g.2.hom)
      (h := h.1.hom ×ₘ h.2.hom) (η.1.hom ×ₘ η.2.hom))
    ((GradedTwoVect.tensor k G).map₂_whisker_left (f.1.shape ×ₘ f.2.shape)
      (g := g.1.shape ×ₘ g.2.shape) (h := h.1.shape ×ₘ h.2.shape)
      (η.1.shape ×ₘ η.2.shape))
  map₂_whisker_right {_ _ _ f g} η h := Chart.Cell.ext
    (MD.tensor.map₂_whisker_right (f := f.1.hom ×ₘ f.2.hom) (g := g.1.hom ×ₘ g.2.hom)
      (η.1.hom ×ₘ η.2.hom) (h.1.hom ×ₘ h.2.hom))
    ((GradedTwoVect.tensor k G).map₂_whisker_right (f := f.1.shape ×ₘ f.2.shape)
      (g := g.1.shape ×ₘ g.2.shape) (η.1.shape ×ₘ η.2.shape) (h.1.shape ×ₘ h.2.shape))
  map₂_associator f g h := Chart.Cell.ext
    (MD.tensor.map₂_associator (f.1.hom ×ₘ f.2.hom) (g.1.hom ×ₘ g.2.hom) (h.1.hom ×ₘ h.2.hom))
    ((GradedTwoVect.tensor k G).map₂_associator (f.1.shape ×ₘ f.2.shape) (g.1.shape ×ₘ g.2.shape)
      (h.1.shape ×ₘ h.2.shape))
  map₂_left_unitor f := Chart.Cell.ext
    (MD.tensor.map₂_left_unitor (f.1.hom ×ₘ f.2.hom))
    ((GradedTwoVect.tensor k G).map₂_left_unitor (f.1.shape ×ₘ f.2.shape))
  map₂_right_unitor f := Chart.Cell.ext
    (MD.tensor.map₂_right_unitor (f.1.hom ×ₘ f.2.hom))
    ((GradedTwoVect.tensor k G).map₂_right_unitor (f.1.shape ×ₘ f.2.shape))

end IsSimpleGroup

end HigherFusion

end
