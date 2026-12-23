/-
Slides along the arrows of the gadget quiver over a semisimple tensor category.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Multifusion.Image

/-!
# Coordinates of composites with the gadget

The coordinates and the slides of `FieldTheoryResults.Spherical.Gadget`, over a tensor category whose unit
object need not be simple. Let a representation `P` of the gadget be covered at a vertex `p`,
invertibly at `p`, by a representation acted on by `x`, which itself maps to the unit at `p`,
invertibly at `p`. Then the product of `P` with `z` is, at `p`, the value of the unit at `p` on
`x ⊙ₗ z`, naturally and linearly in `z`, and the arrows of the quiver give morphisms between these
values.

* `FurtherProofs.TVRT.Multifusion.coord`: the coordinate at a vertex.
* `FurtherProofs.TVRT.Multifusion.map_coord`: coordinates along a morphism.
* `FurtherProofs.TVRT.Multifusion.edgeSlide`, `arrowSlide`: the morphisms given by the arrows.
-/

namespace FurtherProofs.TVRT.Multifusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open FieldTheoryResults.Spherical.Gadget
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear BimoduleCategory

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {n : ℕ} {G : C.carrier} {f : Fin n → (G ⊗ G ⟶ G)} [IsSemisimple C.carrier] {hG : Detects G}
  {Z : FinBimodCat k C C}

attribute [local instance] abelianCarrier Rep.rightAction preservesFiniteColimits_tensorLeft
  imageRightLinear

variable (c : Composite (bimodule f hG) Z (bimodule f hG))

/-- The comparison of the product at `z ⊙ᵣ d` with that at `z`, at a vertex. -/
@[reducible]
def lineatorApp (X : Rep G f) (p : Vert n) (z : Z.carrier) (d : C.carrier) :
    (image c X (z ⊙ᵣ d)).obj p ⟶ (image c X z).obj p ⊗ d :=
  (δᵣ (c.functor.functor.obj X) z d).app p

/-- The comparison is natural in the representation. -/
theorem lineatorApp_naturality {X Y : Rep G f} (φ : X ⟶ Y) (p : Vert n) (z : Z.carrier)
    (d : C.carrier) :
    ((c.functor.functor.map φ).app (z ⊙ᵣ d)).app p ≫ lineatorApp c Y p z d =
      lineatorApp c X p z d ≫ ((c.functor.functor.map φ).app z).app p ▷ d :=
  congrArg (fun t => Rep.Hom.app t p) (c.isBimoduleBalanced.2.1 φ z d)

/-- The balancing is compatible with the comparisons. -/
theorem lineatorApp_balancing (X : Rep G f) (x : C.carrier) (p : Vert n) (z : Z.carrier)
    (d : C.carrier) :
    ((c.functor.balancing X x (z ⊙ᵣ d)).hom).app p ≫
        ((c.functor.functor.obj X).map (middleAssocIso x z d).inv).app p ≫
          lineatorApp c X p (x ⊙ₗ z) d =
      lineatorApp c (X ⊙ᵣ x) p z d ≫ ((c.functor.balancing X x z).hom).app p ▷ d :=
  congrArg (fun t => Rep.Hom.app t p) (c.isBimoduleBalanced.2.2.2.2 X x z d)

/-- The balancing is natural in the representation. -/
theorem balancing_map_left {X Y : Rep G f} (φ : X ⟶ Y) (x : C.carrier) (z : Z.carrier) :
    (c.functor.functor.map (φ ⊵ᵣ x)).app z ≫ (c.functor.balancing Y x z).hom =
      (c.functor.balancing X x z).hom ≫ (c.functor.functor.map φ).app (x ⊙ₗ z) := by
  have h := c.functor.balancing_naturality φ (𝟙 x) (𝟙 z)
  simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
    MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id] at h
  exact h

/-- The balancing is natural in the object of the monoidal category. -/
theorem balancing_map_middle (X : Rep G f) {x y : C.carrier} (e : x ⟶ y) (z : Z.carrier) :
    (c.functor.functor.map (X ⊴ᵣ e)).app z ≫ (c.functor.balancing X y z).hom =
      (c.functor.balancing X x z).hom ≫ (c.functor.functor.obj X).map (e ⊵ₗ z) := by
  have h := c.functor.balancing_naturality (𝟙 X) e (𝟙 z)
  simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

/-- The balancing is natural in the object of the bimodule category. -/
theorem balancing_map_right (X : Rep G f) (x : C.carrier) {z z' : Z.carrier} (g : z ⟶ z') :
    (c.functor.functor.obj (X ⊙ᵣ x)).map g ≫ (c.functor.balancing X x z').hom =
      (c.functor.balancing X x z).hom ≫ (c.functor.functor.obj X).map (x ⊴ₗ g) := by
  have h := c.functor.balancing_naturality (𝟙 X) (𝟙 x) g
  simp only [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHomRight_id,
    MonoidalLeftAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h
  exact h

/-- The product is natural in both factors, at a vertex. -/
theorem image_naturality {X Y : Rep G f} (φ : X ⟶ Y) (p : Vert n) {z z' : Z.carrier}
    (g : z ⟶ z') :
    ((c.functor.functor.obj X).map g).app p ≫ ((c.functor.functor.map φ).app z').app p =
      ((c.functor.functor.map φ).app z).app p ≫ ((c.functor.functor.obj Y).map g).app p :=
  congrArg (fun t => Rep.Hom.app t p) ((c.functor.functor.map φ).naturality g)

variable {P Q : Rep G f} {x : C.carrier} {p : Vert n}

/-- The coordinate at a vertex of the products with a representation covered there by a
representation over the unit. -/
def coord (h : Q ⊙ᵣ x ⟶ P) (q : Q ⟶ unitAt p) (z : Z.carrier)
    [IsIso (((c.functor.functor.map h).app z).app p)] :
    (image c P z).obj p ⟶ (image c (unitAt p) (x ⊙ₗ z)).obj p :=
  inv (((c.functor.functor.map h).app z).app p) ≫ ((c.functor.balancing Q x z).hom).app p ≫
    ((c.functor.functor.map q).app (x ⊙ₗ z)).app p

/-- A coordinate is invertible. -/
instance isIso_coord (h : Q ⊙ᵣ x ⟶ P) (q : Q ⟶ unitAt p) (z : Z.carrier)
    [IsIso (((c.functor.functor.map h).app z).app p)]
    [IsIso (((c.functor.functor.map q).app (x ⊙ₗ z)).app p)] : IsIso (coord c h q z) := by
  have : IsIso (((c.functor.balancing Q x z).hom).app p) :=
    ((Rep.ev p).mapIso (c.functor.balancing Q x z)).isIso_hom
  unfold coord
  infer_instance

/-- Coordinates are natural in the object of the bimodule category. -/
theorem coord_naturality (h : Q ⊙ᵣ x ⟶ P) (q : Q ⟶ unitAt p)
    [∀ z, IsIso (((c.functor.functor.map h).app z).app p)] {z z' : Z.carrier} (g : z ⟶ z') :
    ((c.functor.functor.obj P).map g).app p ≫ coord c h q z' =
      coord c h q z ≫ ((c.functor.functor.obj (unitAt p)).map (x ⊴ₗ g)).app p := by
  rw [← cancel_epi (((c.functor.functor.map h).app z).app p), ← Category.assoc,
    ← image_naturality c h p g]
  simp only [coord, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Rep.comp_app_assoc, balancing_map_right c Q x g, Rep.comp_app, Category.assoc,
    image_naturality c q p (x ⊴ₗ g)]

/-- Coordinates are linear for the right actions. -/
theorem coord_linear (h : Q ⊙ᵣ x ⟶ P) (q : Q ⟶ unitAt p)
    [∀ z, IsIso (((c.functor.functor.map h).app z).app p)] (z : Z.carrier) (d : C.carrier) :
    coord c h q (z ⊙ᵣ d) ≫
        ((c.functor.functor.obj (unitAt p)).map (middleAssocIso x z d).inv).app p ≫
          lineatorApp c (unitAt p) p (x ⊙ₗ z) d =
      lineatorApp c P p z d ≫ coord c h q z ▷ d := by
  rw [← cancel_epi (((c.functor.functor.map h).app (z ⊙ᵣ d)).app p),
    reassoc_of% (lineatorApp_naturality c h p z d)]
  simp only [coord, Category.assoc, IsIso.hom_inv_id_assoc, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc _ (inv _) d, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [← reassoc_of% (image_naturality c q p (middleAssocIso x z d).inv),
    lineatorApp_naturality c q p (x ⊙ₗ z) d,
    reassoc_of% (lineatorApp_balancing c Q x p z d)]

variable {P' : Rep G f} {y x' : C.carrier}

/-- Coordinates along a morphism out of a representation acted on. -/
theorem map_coord (g : P ⊙ᵣ y ⟶ P') (h : Q ⊙ᵣ x ⟶ P) (h' : Q ⊙ᵣ x' ⟶ P') (e : x ⊗ y ⟶ x')
    (he : (αᵣ Q x y).hom ≫ h ⊵ᵣ y ≫ g = Q ⊴ᵣ e ≫ h') (q : Q ⟶ unitAt p) (z : Z.carrier)
    [IsIso (((c.functor.functor.map h).app (y ⊙ₗ z)).app p)]
    [IsIso (((c.functor.functor.map h').app z).app p)] :
    ((c.functor.functor.map g).app z).app p ≫ coord c h' q z =
      ((c.functor.balancing P y z).hom).app p ≫ coord c h q (y ⊙ₗ z) ≫
        ((c.functor.functor.obj (unitAt p)).map ((αₗ x y z).inv ≫ e ⊵ₗ z)).app p := by
  have h2 : ((c.functor.functor.map (h ⊵ᵣ y)).app z).app p =
      ((c.functor.balancing (Q ⊙ᵣ x) y z).hom).app p ≫
        ((c.functor.functor.map h).app (y ⊙ₗ z)).app p ≫
          ((c.functor.balancing P y z).inv).app p := by
    have h2 := congrArg (fun t => t ≫ (c.functor.balancing P y z).inv)
      (balancing_map_left c h y z)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h2
    rw [h2]
    rfl
  have hb : ∀ (X : Rep G f) (a : C.carrier) (v : Z.carrier),
      IsIso (((c.functor.balancing X a v).hom).app p) := fun X a v =>
    ((Rep.ev p).mapIso (c.functor.balancing X a v)).isIso_hom
  have : IsIso (((c.functor.balancing P y z).inv).app p) :=
    ((Rep.ev p).mapIso (c.functor.balancing P y z)).symm.isIso_hom
  have : IsIso (((c.functor.functor.map (h ⊵ᵣ y)).app z).app p) := by
    rw [h2]
    infer_instance
  have hα : IsIso (((c.functor.functor.map (αᵣ Q x y).hom).app z).app p) :=
    ((Rep.ev p).mapIso ((c.functor.functor.mapIso (αᵣ Q x y)).app z)).isIso_hom
  rw [← cancel_epi (((c.functor.functor.map (αᵣ Q x y).hom).app z).app p ≫
    ((c.functor.functor.map (h ⊵ᵣ y)).app z).app p)]
  have h1 := congrArg (fun t => ((c.functor.functor.map t).app z).app p) he
  simp only [Functor.map_comp, NatTrans.comp_app, Rep.comp_app] at h1
  rw [Category.assoc, reassoc_of% h1]
  simp only [coord, IsIso.hom_inv_id_assoc, Category.assoc]
  have hm := congrArg (fun t => Rep.Hom.app t p) (balancing_map_middle c Q e z)
  simp only [Rep.comp_app] at hm
  rw [reassoc_of% hm, h2]
  simp only [Category.assoc]
  rw [← Rep.comp_app_assoc ((c.functor.balancing P y z).inv), Iso.inv_hom_id, Rep.id_app,
    Category.id_comp, IsIso.hom_inv_id_assoc]
  have hp := congrArg (fun t => Rep.Hom.app t p) (c.functor.pentagon Q x y z)
  simp only [Rep.comp_app] at hp
  rw [← image_naturality c q p, reassoc_of% hp]
  simp only [Functor.map_comp, Rep.comp_app, Category.assoc]
  rw [← Rep.comp_app_assoc ((c.functor.functor.obj Q).map (αₗ x y z).hom), ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Rep.id_app, Category.id_comp]

variable {R : Rep G f}

/-- The morphisms given by a labelled arrow. -/
def edgeSlide (e : GArrow n) (r : P ⟶ unitAt (.node e.src)) (h : Q ⊙ᵣ x ⟶ P)
    (q : Q ⟶ unitAt (.node e.tgt)) (z : Z.carrier)
    [IsIso (((c.functor.functor.map r).app z).app (.node e.src))]
    [IsIso (((c.functor.functor.map h).app z).app (.node e.tgt))] :
    G ⊗ (image c (unitAt (.node e.src)) z).obj (.node e.src) ⟶
      (image c (unitAt (.node e.tgt)) (x ⊙ₗ z)).obj (.node e.tgt) :=
  G ◁ inv (((c.functor.functor.map r).app z).app (.node e.src)) ≫ (image c P z).act e ≫
    coord c h q z

/-- The morphisms given by an unlabelled arrow. -/
def arrowSlide (e : Arrow n) (r : P ⟶ unitAt (.node e.src)) (h : Q ⊙ᵣ 𝟙_ C.carrier ⟶ P)
    (q : Q ⟶ unitAt (.node e.tgt)) (z : Z.carrier)
    [IsIso (((c.functor.functor.map r).app z).app (.node e.src))]
    [IsIso (((c.functor.functor.map h).app z).app (.node e.tgt))] :
    (image c (unitAt (.node e.src)) z).obj (.node e.src) ⟶
      (image c (unitAt (.node e.tgt)) z).obj (.node e.tgt) :=
  inv (((c.functor.functor.map r).app z).app (.node e.src)) ≫ (image c P z).arr e ≫
    coord c h q z ≫ ((c.functor.functor.obj (unitAt (.node e.tgt))).map (λₗ z).hom).app _

/-- The morphisms of a labelled arrow are natural. -/
theorem edgeSlide_naturality (e : GArrow n) (r : P ⟶ unitAt (.node e.src)) (h : Q ⊙ᵣ x ⟶ P)
    (q : Q ⟶ unitAt (.node e.tgt))
    [∀ z, IsIso (((c.functor.functor.map r).app z).app (.node e.src))]
    [∀ z, IsIso (((c.functor.functor.map h).app z).app (.node e.tgt))] {z z' : Z.carrier}
    (g : z ⟶ z') :
    G ◁ ((c.functor.functor.obj (unitAt (.node e.src))).map g).app (.node e.src) ≫
        edgeSlide c e r h q z' =
      edgeSlide c e r h q z ≫
        ((c.functor.functor.obj (unitAt (.node e.tgt))).map (x ⊴ₗ g)).app (.node e.tgt) := by
  simp only [edgeSlide, Category.assoc]
  rw [← coord_naturality c h q g, ← Rep.Hom.comm_act_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  congr 2
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, image_naturality c r _ g]

/-- The morphisms of a labelled arrow are linear. -/
theorem edgeSlide_linear (e : GArrow n) (r : P ⟶ unitAt (.node e.src)) (h : Q ⊙ᵣ x ⟶ P)
    (q : Q ⟶ unitAt (.node e.tgt))
    [∀ z, IsIso (((c.functor.functor.map r).app z).app (.node e.src))]
    [∀ z, IsIso (((c.functor.functor.map h).app z).app (.node e.tgt))] (z : Z.carrier)
    (d : C.carrier) :
    edgeSlide c e r h q (z ⊙ᵣ d) ≫
        ((c.functor.functor.obj (unitAt (.node e.tgt))).map (middleAssocIso x z d).inv).app _ ≫
          lineatorApp c (unitAt (.node e.tgt)) (.node e.tgt) (x ⊙ₗ z) d =
      G ◁ lineatorApp c (unitAt (.node e.src)) (.node e.src) z d ≫ (α_ _ _ _).inv ≫
        edgeSlide c e r h q z ▷ d := by
  simp only [edgeSlide, Category.assoc]
  rw [coord_linear c h q z d]
  have ha : (image c P (z ⊙ᵣ d)).act e ≫ lineatorApp c P (.node e.tgt) z d =
      G ◁ lineatorApp c P (.node e.src) z d ≫
        (α_ G _ d).inv ≫ (image c P z).act e ▷ d :=
    ((δᵣ (c.functor.functor.obj P) z d).comm_act e).symm.trans rfl
  have hr : inv (((c.functor.functor.map r).app (z ⊙ᵣ d)).app (.node e.src)) ≫
      lineatorApp c P (.node e.src) z d =
        lineatorApp c (unitAt (.node e.src)) (.node e.src) z d ≫
          inv (((c.functor.functor.map r).app z).app (.node e.src)) ▷ d := by
    rw [IsIso.inv_comp_eq, reassoc_of% (lineatorApp_naturality c r (.node e.src) z d),
      ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight, Category.comp_id]
  rw [reassoc_of% ha, ← MonoidalCategory.whiskerLeft_comp_assoc, hr,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight, comp_whiskerRight,
    associator_inv_naturality_middle_assoc]

/-- The morphisms of an unlabelled arrow are natural. -/
theorem arrowSlide_naturality (e : Arrow n) (r : P ⟶ unitAt (.node e.src))
    (h : Q ⊙ᵣ 𝟙_ C.carrier ⟶ P) (q : Q ⟶ unitAt (.node e.tgt))
    [∀ z, IsIso (((c.functor.functor.map r).app z).app (.node e.src))]
    [∀ z, IsIso (((c.functor.functor.map h).app z).app (.node e.tgt))] {z z' : Z.carrier}
    (g : z ⟶ z') :
    ((c.functor.functor.obj (unitAt (.node e.src))).map g).app (.node e.src) ≫
        arrowSlide c e r h q z' =
      arrowSlide c e r h q z ≫
        ((c.functor.functor.obj (unitAt (.node e.tgt))).map g).app (.node e.tgt) := by
  simp only [arrowSlide, Category.assoc]
  have hl : (λₗ z).hom ≫ g = 𝟙_ C.carrier ⊴ₗ g ≫ (λₗ z').hom := by simp
  rw [← Rep.comp_app ((c.functor.functor.obj (unitAt (.node e.tgt))).map (λₗ z).hom),
    ← Functor.map_comp, hl, Functor.map_comp, Rep.comp_app,
    ← reassoc_of% (coord_naturality c h q g),
    ← Rep.Hom.comm_arr_assoc ((c.functor.functor.obj P).map g)]
  simp only [← Category.assoc]
  congr 3
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, image_naturality c r _ g]

/-- The morphisms of an unlabelled arrow are linear. -/
theorem arrowSlide_linear (e : Arrow n) (r : P ⟶ unitAt (.node e.src))
    (h : Q ⊙ᵣ 𝟙_ C.carrier ⟶ P) (q : Q ⟶ unitAt (.node e.tgt))
    [∀ z, IsIso (((c.functor.functor.map r).app z).app (.node e.src))]
    [∀ z, IsIso (((c.functor.functor.map h).app z).app (.node e.tgt))] (z : Z.carrier)
    (d : C.carrier) :
    arrowSlide c e r h q (z ⊙ᵣ d) ≫ lineatorApp c (unitAt (.node e.tgt)) (.node e.tgt) z d =
      lineatorApp c (unitAt (.node e.src)) (.node e.src) z d ≫
        arrowSlide c e r h q z ▷ d := by
  have hl : (λₗ (z ⊙ᵣ d)).hom =
      (middleAssocIso (𝟙_ C.carrier) z d).inv ≫ (λₗ z).hom ⊵ᵣ d := by
    rw [← triangle_left]
    simp
  have hn := congrArg (fun t => Rep.Hom.app t (.node e.tgt))
    (δᵣ_naturality_left (c.functor.functor.obj (unitAt (.node e.tgt)))
      (show 𝟙_ C.carrier ⊙ₗ z ⟶ z from (λₗ z).hom) d)
  simp only [Rep.comp_app] at hn
  have ha : (image c P (z ⊙ᵣ d)).arr e ≫ lineatorApp c P (.node e.tgt) z d =
      lineatorApp c P (.node e.src) z d ≫ (image c P z).arr e ▷ d :=
    ((δᵣ (c.functor.functor.obj P) z d).comm_arr e).symm.trans rfl
  have hr : inv (((c.functor.functor.map r).app (z ⊙ᵣ d)).app (.node e.src)) ≫
      lineatorApp c P (.node e.src) z d =
        lineatorApp c (unitAt (.node e.src)) (.node e.src) z d ≫
          inv (((c.functor.functor.map r).app z).app (.node e.src)) ▷ d := by
    rw [IsIso.inv_comp_eq, reassoc_of% (lineatorApp_naturality c r (.node e.src) z d),
      ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight, Category.comp_id]
  simp only [arrowSlide, Category.assoc]
  rw [hl, Functor.map_comp, Rep.comp_app, Category.assoc]
  erw [hn]
  rw [reassoc_of% (coord_linear c h q z d), reassoc_of% ha, reassoc_of% hr]
  simp only [comp_whiskerRight]
  rfl

/-- A labelled slide, through coordinates along a morphism. -/
theorem coord_edgeSlide (e : GArrow n) (g : P ⊙ᵣ y ⟶ P') (r : P ⟶ unitAt (.node e.src))
    (h : Q ⊙ᵣ x ⟶ P) (h' : Q ⊙ᵣ x' ⟶ P') (t : x ⊗ y ⟶ x')
    (ht : (αᵣ Q x y).hom ≫ h ⊵ᵣ y ≫ g = Q ⊴ᵣ t ≫ h') (q : Q ⟶ unitAt (.node e.tgt))
    (z : Z.carrier)
    [IsIso (((c.functor.functor.map g).app z).app (.node e.src))]
    [IsIso (((c.functor.functor.map r).app (y ⊙ₗ z)).app (.node e.src))]
    [IsIso (((c.functor.functor.map h).app (y ⊙ₗ z)).app (.node e.tgt))]
    [IsIso (((c.functor.functor.map h').app z).app (.node e.tgt))] :
    G ◁ coord c g r z ≫ edgeSlide c e r h q (y ⊙ₗ z) ≫
        ((c.functor.functor.obj (unitAt (.node e.tgt))).map ((αₗ x y z).inv ≫ t ⊵ₗ z)).app _ =
      (image c P' z).act e ≫ coord c h' q z := by
  simp only [coord.eq_def c g r z, edgeSlide, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc G
      (((c.functor.functor.map r).app (y ⊙ₗ z)).app (.node e.src)), IsIso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Rep.Hom.comm_act_assoc]
  rw [← map_coord c g h h' t ht q z, ← Rep.Hom.comm_act_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- An unlabelled slide, through coordinates along a morphism. -/
theorem coord_arrowSlide (e : Arrow n) (g : P ⊙ᵣ y ⟶ P') (r : P ⟶ unitAt (.node e.src))
    (h : Q ⊙ᵣ 𝟙_ C.carrier ⟶ P) (h' : Q ⊙ᵣ y ⟶ P')
    (ht : (αᵣ Q (𝟙_ C.carrier) y).hom ≫ h ⊵ᵣ y ≫ g = Q ⊴ᵣ (λ_ y).hom ≫ h')
    (q : Q ⟶ unitAt (.node e.tgt)) (z : Z.carrier)
    [IsIso (((c.functor.functor.map g).app z).app (.node e.src))]
    [IsIso (((c.functor.functor.map r).app (y ⊙ₗ z)).app (.node e.src))]
    [IsIso (((c.functor.functor.map h).app (y ⊙ₗ z)).app (.node e.tgt))]
    [IsIso (((c.functor.functor.map h').app z).app (.node e.tgt))] :
    coord c g r z ≫ arrowSlide c e r h q (y ⊙ₗ z) =
      (image c P' z).arr e ≫ coord c h' q z := by
  have hu : (λₗ (y ⊙ₗ z)).hom = (αₗ (𝟙_ C.carrier) y z).inv ≫ (λ_ y).hom ⊵ₗ z := by simp
  simp only [coord.eq_def c g r z, arrowSlide, hu, Category.assoc, IsIso.hom_inv_id_assoc,
    Rep.Hom.comm_arr_assoc]
  rw [← map_coord c g h h' _ ht q z, ← Rep.Hom.comm_arr_assoc, IsIso.inv_hom_id_assoc]

end

end FurtherProofs.TVRT.Multifusion
