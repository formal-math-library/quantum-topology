/-
The two relations of the gadget quiver over a semisimple tensor category, read through the slides.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Multifusion.Edges
import Canon.Lemmas.FurtherProofs.TVRT.Multifusion.Rigidity
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Maps

/-!
# The relations of the gadget after composition with a free bimodule category

The arrows of the generated representations give slides between the values of the units, and the
two relations of the gadget become two identities between them, as for fusion categories in
`FieldTheoryResults.Spherical.Gadget`; the unit object need not be simple.

* `FurtherProofs.TVRT.Multifusion.slideC`, `slideD`, `slideD'`, `slideY`: the labelled slides.
* `FurtherProofs.TVRT.Multifusion.moveC`, `moveY`, `moveY'`: the unlabelled ones.
* `FurtherProofs.TVRT.Multifusion.square`, `square'`: the two relations.
-/

namespace FurtherProofs.TVRT.Multifusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open FieldTheoryResults.Spherical.Gadget
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear BimoduleCategory

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [IsSemisimple C.carrier]
  {n : ℕ} {G : C.carrier} {f : Fin n → (G ⊗ G ⟶ G)} {hG : Detects G}
  {Z : FinBimodCat k C C}

attribute [local instance] abelianCarrier Rep.rightAction preservesFiniteColimits_tensorLeft
  imageRightLinear

variable (c : Composite (bimodule f hG) Z (bimodule f hG))

/-- The value of the unit at a node. -/
@[reducible]
def unitValue (u : Node n) : Z.carrier ⥤ C.carrier :=
  value c (unitAt (.node u)) (.node u)

variable (m : Z.carrier) [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence]
  [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence]

/-- The slide along the arrow `s → c`. -/
def slideC (z : Z.carrier) : G ⊗ (unitValue c .s).obj z ⟶ (unitValue c .c).obj (G ⊙ₗ z) :=
  have := (Rep.isIso_to_app G f).1
  have : IsIso ((Rep.ofC G f).app (.node .c)) := (λ_ G).isIso_hom
  have := isIso_image c m (Rep.toS G f) (p := .node .s) z
  have := isIso_image c m (Rep.ofC G f) (p := .node .c) z
  edgeSlide c .uc (Rep.toS G f) (Rep.ofC G f) (Rep.toC G f) z

/-- The slide along the arrow `s → d`. -/
def slideD (z : Z.carrier) : G ⊗ (unitValue c .s).obj z ⟶ (unitValue c .d).obj (G ⊙ₗ z) :=
  have := (Rep.isIso_to_app G f).1
  have : IsIso ((Rep.ofD G f).app (.node .d)) := (λ_ G).isIso_hom
  have := isIso_image c m (Rep.toS G f) (p := .node .s) z
  have := isIso_image c m (Rep.ofD G f) (p := .node .d) z
  edgeSlide c .ud (Rep.toS G f) (Rep.ofD G f) (Rep.toD G f) z

/-- The slide along the arrow `s' → d'`. -/
def slideD' (z : Z.carrier) : G ⊗ (unitValue c .s').obj z ⟶ (unitValue c .d').obj (G ⊙ₗ z) :=
  have := (Rep.isIso_to_app G f).2.1
  have : IsIso ((Rep.ofD' G f).app (.node .d')) := (λ_ G).isIso_hom
  have := isIso_image c m (Rep.toS' G f) (p := .node .s') z
  have := isIso_image c m (Rep.ofD' G f) (p := .node .d') z
  edgeSlide c .ud' (Rep.toS' G f) (Rep.ofD' G f) (Rep.toD' G f) z

/-- The slide along the arrow `c → y i`. -/
def slideY (i : Fin n) (z : Z.carrier) :
    G ⊗ (unitValue c .c).obj z ⟶ (unitValue c (.y i)).obj (G ⊙ₗ z) :=
  have := (Rep.isIso_to_app G f).2.2.1
  have := isIso_image c m (Rep.toC G f) (p := .node .c) z
  have := isIso_image c m (Rep.fromSink (Rep.atC G f) (isZero_zero _) i) (p := .node (.y i)) z
  edgeSlide c (.a i) (Rep.toC G f) (Rep.fromSink (Rep.atC G f) (isZero_zero _) i) (𝟙 _) z

/-- The move along the arrow `s' → c`. -/
def moveC (z : Z.carrier) : (unitValue c .s').obj z ⟶ (unitValue c .c).obj z :=
  have := (Rep.isIso_to_app G f).2.1
  have : IsIso ((Rep.ofC' G f).app (.node .c)) := (ρ_ (𝟙_ C.carrier)).isIso_hom
  have := isIso_image c m (Rep.toS' G f) (p := .node .s') z
  have := isIso_image c m (Rep.ofC' G f) (p := .node .c) z
  arrowSlide c .w (Rep.toS' G f) (Rep.ofC' G f) (Rep.toC G f) z

/-- The move along the arrow `d → y i`. -/
def moveY (i : Fin n) (z : Z.carrier) :
    (unitValue c .d).obj z ⟶ (unitValue c (.y i)).obj z :=
  have := (Rep.isIso_to_app G f).2.2.2.1
  have := isIso_image c m (Rep.toD G f) (p := .node .d) z
  have := isIso_image c m (Rep.fromSink (Rep.atD G f) (isZero_zero _) i) (p := .node (.y i)) z
  arrowSlide c (.b i) (Rep.toD G f) (Rep.fromSink (Rep.atD G f) (isZero_zero _) i) (𝟙 _) z

/-- The move along the arrow `d' → y i`. -/
def moveY' (i : Fin n) (z : Z.carrier) :
    (unitValue c .d').obj z ⟶ (unitValue c (.y i)).obj z :=
  have := (Rep.isIso_to_app G f).2.2.2.2
  have := isIso_image c m (Rep.toD' G f) (p := .node .d') z
  have := isIso_image c m (Rep.fromSink (Rep.atD' G f) (isZero_zero _) i) (p := .node (.y i)) z
  arrowSlide c (.b' i) (Rep.toD' G f) (Rep.fromSink (Rep.atD' G f) (isZero_zero _) i) (𝟙 _) z

/-- The first relation of the gadget. -/
theorem square (i : Fin n) (z : Z.carrier) :
    G ◁ slideC c m z ≫ slideY c m i (G ⊙ₗ z) ≫
        (unitValue c (.y i)).map ((αₗ G G z).inv ≫ f i ⊵ₗ z) =
      (α_ G G _).inv ≫ f i ▷ (unitValue c .s).obj z ≫ slideD c m z ≫
        moveY c m i (G ⊙ₗ z) := by
  obtain ⟨hS, -, hC, hD, -⟩ := Rep.isIso_to_app G f
  obtain ⟨e₁, e₂, -, -⟩ := Rep.fromSink_comp G f i
  have : IsIso ((Rep.ofC G f).app (.node .c)) := (λ_ G).isIso_hom
  have : IsIso ((Rep.ofD G f).app (.node .d)) := (λ_ G).isIso_hom
  have hr := isIso_image c m (Rep.toS G f) (p := .node .s) z
  have := isIso_image c m (Rep.ofC G f) (p := .node .c) z
  have := isIso_image c m (Rep.ofD G f) (p := .node .d) z
  have := isIso_image c m (Rep.toC G f) (p := .node .c) (G ⊙ₗ z)
  have := isIso_image c m (Rep.toD G f) (p := .node .d) (G ⊙ₗ z)
  have := isIso_image c m (Rep.fromSink (Rep.atS G f) (isZero_zero _) i) (p := .node (.y i)) z
  have := isIso_image c m (Rep.fromSink (Rep.atC G f) (isZero_zero _) i) (p := .node (.y i))
    (G ⊙ₗ z)
  have := isIso_image c m (Rep.fromSink (Rep.atD G f) (isZero_zero _) i) (p := .node (.y i))
    (G ⊙ₗ z)
  let Y := image c (Rep.atS G f) z
  let r : (unitValue c .s).obj z ⟶ Y.obj (.node .s) :=
    @inv _ _ _ _ (((c.functor.functor.map (Rep.toS G f)).app z).app (.node .s)) hr
  let κ : Y.obj (.node (.y i)) ⟶ (unitValue c (.y i)).obj (G ⊙ₗ z) :=
    coord c (Rep.fromSink (Rep.atS G f) (isZero_zero _) i) (𝟙 (unitAt (.node (.y i)))) z
  have h₁ : G ◁ coord c (Rep.ofC G f) (Rep.toC G f) z ≫ slideY c m i (G ⊙ₗ z) ≫
      (unitValue c (.y i)).map ((αₗ G G z).inv ≫ f i ⊵ₗ z) = Y.act (.a i) ≫ κ :=
    coord_edgeSlide c (.a i) (Rep.ofC G f) (Rep.toC G f) _ _ (f i) e₁ (𝟙 _) z
  have h₂ : coord c (Rep.ofD G f) (Rep.toD G f) z ≫ moveY c m i (G ⊙ₗ z) =
      Y.arr (.b i) ≫ κ :=
    coord_arrowSlide c (.b i) (Rep.ofD G f) (Rep.toD G f) _ _ e₂ (𝟙 _) z
  calc G ◁ slideC c m z ≫ slideY c m i (G ⊙ₗ z) ≫
        (unitValue c (.y i)).map ((αₗ G G z).inv ≫ f i ⊵ₗ z)
      = G ◁ (G ◁ r) ≫ G ◁ Y.act .uc ≫
          G ◁ coord c (Rep.ofC G f) (Rep.toC G f) z ≫ slideY c m i (G ⊙ₗ z) ≫
            (unitValue c (.y i)).map ((αₗ G G z).inv ≫ f i ⊵ₗ z) := by
        simp only [slideC, edgeSlide]
        erw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          Category.assoc]
        rfl
    _ = G ◁ (G ◁ r) ≫ G ◁ Y.act .uc ≫ Y.act (.a i) ≫ κ := by rw [h₁]
    _ = (α_ G G _).inv ≫ f i ▷ (unitValue c .s).obj z ≫ G ◁ r ≫ Y.act .ud ≫
          Y.arr (.b i) ≫ κ := by
        rw [reassoc_of% (Y.rel i), associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    _ = (α_ G G _).inv ≫ f i ▷ (unitValue c .s).obj z ≫ slideD c m z ≫
          moveY c m i (G ⊙ₗ z) := by
        rw [← h₂]
        simp only [slideD, edgeSlide]
        exact congrArg (fun t => (α_ G G _).inv ≫ f i ▷ (unitValue c .s).obj z ≫ t)
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The second relation of the gadget. -/
theorem square' (i : Fin n) (z : Z.carrier) :
    G ◁ moveC c m z ≫ slideY c m i z = slideD' c m z ≫ moveY' c m i (G ⊙ₗ z) := by
  obtain ⟨-, hS, hC, -, hD⟩ := Rep.isIso_to_app G f
  obtain ⟨-, -, e₂, e₁⟩ := Rep.fromSink_comp G f i
  have : IsIso ((Rep.ofC' G f).app (.node .c)) := (ρ_ (𝟙_ C.carrier)).isIso_hom
  have : IsIso ((Rep.ofD' G f).app (.node .d')) := (λ_ G).isIso_hom
  have hr := isIso_image c m (Rep.toS' G f) (p := .node .s') z
  have := isIso_image c m (Rep.ofC' G f) (p := .node .c) z
  have := isIso_image c m (Rep.ofD' G f) (p := .node .d') z
  have := isIso_image c m (Rep.toC G f) (p := .node .c) (𝟙_ C.carrier ⊙ₗ z)
  have hC' : ∀ v, IsIso (((c.functor.functor.map (Rep.toC G f)).app v).app (.node .c)) :=
    fun v => isIso_image c m (Rep.toC G f) (p := .node .c) v
  have hK : ∀ v, IsIso
      (((c.functor.functor.map (Rep.fromSink (Rep.atC G f) (isZero_zero _) i)).app v).app
        (.node (.y i))) :=
    fun v => isIso_image c m (Rep.fromSink (Rep.atC G f) (isZero_zero _) i) v
  have := isIso_image c m (Rep.toD' G f) (p := .node .d') (G ⊙ₗ z)
  have := isIso_image c m (Rep.fromSink (Rep.atS' G f) (isZero_zero _) i) (p := .node (.y i)) z
  have := isIso_image c m (Rep.fromSink (Rep.atD' G f) (isZero_zero _) i) (p := .node (.y i))
    (G ⊙ₗ z)
  let Y := image c (Rep.atS' G f) z
  let r : (unitValue c .s').obj z ⟶ Y.obj (.node .s') :=
    @inv _ _ _ _ (((c.functor.functor.map (Rep.toS' G f)).app z).app (.node .s')) hr
  let κ : Y.obj (.node (.y i)) ⟶ (unitValue c (.y i)).obj (G ⊙ₗ z) :=
    coord c (Rep.fromSink (Rep.atS' G f) (isZero_zero _) i) (𝟙 (unitAt (.node (.y i)))) z
  have hu : (αₗ G (𝟙_ C.carrier) z).inv ≫ (ρ_ G).hom ⊵ₗ z = G ⊴ₗ (λₗ z).hom := by simp
  have h₁ : G ◁ coord c (Rep.ofC' G f) (Rep.toC G f) z ≫ slideY c m i (𝟙_ C.carrier ⊙ₗ z) ≫
      (unitValue c (.y i)).map (G ⊴ₗ (λₗ z).hom) = Y.act (.a i) ≫ κ := by
    rw [← hu]
    exact coord_edgeSlide c (.a i) (Rep.ofC' G f) (Rep.toC G f) _ _ _ e₁ (𝟙 _) z
  have h₂ : coord c (Rep.ofD' G f) (Rep.toD' G f) z ≫ moveY' c m i (G ⊙ₗ z) =
      Y.arr (.b' i) ≫ κ :=
    coord_arrowSlide c (.b' i) (Rep.ofD' G f) (Rep.toD' G f) _ _ e₂ (𝟙 _) z
  have hn : G ◁ (unitValue c .c).map (λₗ z).hom ≫ slideY c m i z =
      slideY c m i (𝟙_ C.carrier ⊙ₗ z) ≫ (unitValue c (.y i)).map (G ⊴ₗ (λₗ z).hom) :=
    edgeSlide_naturality c (.a i) (Rep.toC G f) _ (𝟙 _) (λₗ z).hom
  calc G ◁ moveC c m z ≫ slideY c m i z
      = G ◁ r ≫ G ◁ Y.arr .w ≫ G ◁ coord c (Rep.ofC' G f) (Rep.toC G f) z ≫
          G ◁ (unitValue c .c).map (λₗ z).hom ≫ slideY c m i z := by
        simp only [moveC, arrowSlide]
        erw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc]
        rfl
    _ = G ◁ r ≫ G ◁ Y.arr .w ≫ Y.act (.a i) ≫ κ :=
        congrArg (fun t => G ◁ r ≫ G ◁ Y.arr .w ≫ t)
          ((congrArg (G ◁ coord c (Rep.ofC' G f) (Rep.toC G f) z ≫ ·) hn).trans h₁)
    _ = G ◁ r ≫ Y.act .ud' ≫ Y.arr (.b' i) ≫ κ := by rw [reassoc_of% (Y.rel' i)]
    _ = slideD' c m z ≫ moveY' c m i (G ⊙ₗ z) := by
        rw [← h₂]
        simp only [slideD', edgeSlide]
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end

end FurtherProofs.TVRT.Multifusion
