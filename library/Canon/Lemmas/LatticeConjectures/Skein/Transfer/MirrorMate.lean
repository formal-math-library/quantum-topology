/-
The mate of the body of a mirrored vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.MirrorVertex
import Canon.Lemmas.LatticeConjectures.Modular.RingVertex

/-!
# The body of a mirrored vertex from across

Let objects have caps against given objects on their left. Two morphisms are mates for these caps
when either can be slid over them to the other. With the sheeted objects capped sheet by sheet,
and a sheeted object beside an object capped after the half-braiding, the mate of the body of a
mirrored vertex is the body of an open vertex: the sides are read in the opposite order and
each cup becomes a cap of its corner.

## Main definitions

* `LatticeConjectures.Skein.IsMate`: two morphisms slide over caps to each other.
* `LatticeConjectures.Skein.nestEval`,
  `LatticeConjectures.Skein.besideEval`: the caps of a product, of a sheeted object and of a
  sheeted object beside an object.
* `LatticeConjectures.Skein.cornerCap`: the cap that a cup of a corner becomes.

## Main results

* `LatticeConjectures.Skein.isMate_mirrorBody`: the mate of the body of a mirrored vertex.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace LatticeConjectures.Skein

open Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `f` and a morphism `f'` the other way between the objects of the caps slide over
the caps to each other. -/
def IsMate {X X' Y Y' : C} (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C) (f : X ⟶ Y)
    (f' : Y' ⟶ X') : Prop :=
  f' ▷ X ≫ eX = Y' ◁ f ≫ eY

/-- The caps of two factors, nested. -/
def nestEval {X X' Y Y' : C} (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C) :
    (Y' ⊗ X') ⊗ (X ⊗ Y) ⟶ 𝟙_ C :=
  (α_ Y' X' (X ⊗ Y)).hom ≫ Y' ◁ ((α_ X' X Y).inv ≫ eX ▷ Y ≫ (λ_ Y).hom) ≫ eY

namespace IsMate

variable {X X' Y Y' Z Z' W W' : C} {eX : X' ⊗ X ⟶ 𝟙_ C} {eY : Y' ⊗ Y ⟶ 𝟙_ C}
  {eZ : Z' ⊗ Z ⟶ 𝟙_ C} {eW : W' ⊗ W ⟶ 𝟙_ C}

variable (eX) in
/-- An identity is its own mate. -/
theorem refl : IsMate eX eX (𝟙 X) (𝟙 X') := by simp [IsMate]

/-- The mate of a composite is the composite of the mates the other way. -/
theorem comp {f : X ⟶ Y} {f' : Y' ⟶ X'} {g : Y ⟶ Z} {g' : Z' ⟶ Y'} (hf : IsMate eX eY f f')
    (hg : IsMate eY eZ g g') : IsMate eX eZ (f ≫ g) (g' ≫ f') := by
  unfold IsMate at *
  rw [comp_whiskerRight, Category.assoc, hf, ← whisker_exchange_assoc, hg,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The mate of a product is the product of the mates in the opposite order. -/
theorem nest {f : X ⟶ Z} {f' : Z' ⟶ X'} {g : Y ⟶ W} {g' : W' ⟶ Y'} (hf : IsMate eX eZ f f')
    (hg : IsMate eY eW g g') :
    IsMate (nestEval eX eY) (nestEval eZ eW) (f ⊗ₘ g) (g' ⊗ₘ f') := by
  unfold IsMate at *
  rw [nestEval, nestEval]
  calc
    _ = 𝟙 _ ⊗≫ W' ◁ (f' ▷ X ≫ eX) ▷ Y ⊗≫ g' ▷ Y ⊗≫ eY := by
      rw [tensorHom_def, comp_whiskerRight]
      calc
        _ = 𝟙 _ ⊗≫ g' ▷ (Z' ⊗ (X ⊗ Y)) ⊗≫ Y' ◁ (f' ▷ X ≫ eX) ▷ Y ⊗≫ eY := by monoidal
        _ = 𝟙 _ ⊗≫ (g' ▷ ((Z' ⊗ X) ⊗ Y) ≫ Y' ◁ ((f' ▷ X ≫ eX) ▷ Y)) ⊗≫ eY := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ Z' ◁ f ▷ Y ⊗≫ (W' ◁ eZ ▷ Y ⊗≫ W' ◁ g) ⊗≫ eW := by
      rw [hf]
      calc
        _ = 𝟙 _ ⊗≫ W' ◁ (Z' ◁ f ≫ eZ) ▷ Y ⊗≫ (g' ▷ Y ≫ eY) := by monoidal
        _ = _ := by rw [hg]; monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ Z' ◁ f ▷ Y ⊗≫ W' ◁ ((Z' ⊗ Z) ◁ g ≫ eZ ▷ W) ⊗≫ eW := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [tensorHom_def]; monoidal

/-- The mate under a whiskering on the left. -/
theorem whiskerLeft (eZ : Z' ⊗ Z ⟶ 𝟙_ C) {f : X ⟶ Y} {f' : Y' ⟶ X'}
    (hf : IsMate eX eY f f') :
    IsMate (nestEval eZ eX) (nestEval eZ eY) (Z ◁ f) (f' ▷ Z') := by
  simpa [id_tensorHom, tensorHom_id] using (refl eZ).nest hf

/-- The mate under a whiskering on the right. -/
theorem whiskerRight (eZ : Z' ⊗ Z ⟶ 𝟙_ C) {f : X ⟶ Y} {f' : Y' ⟶ X'}
    (hf : IsMate eX eY f f') :
    IsMate (nestEval eX eZ) (nestEval eY eZ) (f ▷ Z) (Z' ◁ f') := by
  simpa [id_tensorHom, tensorHom_id] using hf.nest (refl eZ)

variable (eX eY eZ) in
/-- The mate of an associator. -/
theorem associator :
    IsMate (nestEval (nestEval eX eY) eZ) (nestEval eX (nestEval eY eZ)) (α_ X Y Z).hom
      (α_ Z' Y' X').hom := by
  unfold IsMate nestEval
  monoidal

variable (eX eY eZ) in
/-- The mate of an inverse associator. -/
theorem associatorInv :
    IsMate (nestEval eX (nestEval eY eZ)) (nestEval (nestEval eX eY) eZ) (α_ X Y Z).inv
      (α_ Z' Y' X').inv := by
  unfold IsMate nestEval
  monoidal

/-- The caps may be read through morphisms on their left legs. -/
theorem conj {X'' Y'' : C} {f : X ⟶ Y} {f' : Y' ⟶ X'} (hf : IsMate eX eY f f') (g : Y'' ⟶ Y')
    (h : X'' ≅ X') : IsMate (h.hom ▷ X ≫ eX) (g ▷ Y ≫ eY) f (g ≫ f' ≫ h.inv) := by
  unfold IsMate at *
  simp only [comp_whiskerRight, Category.assoc]
  rw [inv_hom_whiskerRight_assoc, hf, whisker_exchange_assoc]

/-- The mate of creating a factor in front is capping it off at the end. -/
theorem insertLeft (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C) (γ : 𝟙_ C ⟶ Y) :
    IsMate eX (nestEval eY eX) ((λ_ X).inv ≫ γ ▷ X)
      (X' ◁ ((ρ_ Y').inv ≫ Y' ◁ γ ≫ eY) ≫ (ρ_ X').hom) := by
  unfold IsMate nestEval
  monoidal

/-- The mate of creating a factor behind is capping it off in front. -/
theorem insertRight (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C) (γ : 𝟙_ C ⟶ Y) :
    IsMate eX (nestEval eX eY) ((ρ_ X).inv ≫ X ◁ γ)
      (((ρ_ Y').inv ≫ Y' ◁ γ ≫ eY) ▷ X' ≫ (λ_ X').hom) := by
  unfold IsMate nestEval
  symm
  calc
    _ = 𝟙 _ ⊗≫ Y' ◁ ((X' ⊗ X) ◁ γ ≫ eX ▷ Y) ⊗≫ eY := by monoidal
    _ = 𝟙 _ ⊗≫ (Y' ◁ eX ≫ ((ρ_ Y').inv ≫ Y' ◁ γ ≫ eY) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end IsMate

variable [BraidedCategory C]

/-- The caps of a product in the sheets are the nested caps of the factors. -/
theorem μ_mapCap_nestEval {p' p q' q : C × C} (ep : p' ⊗ p ⟶ 𝟙_ (C × C))
    (eq : q' ⊗ q ⟶ 𝟙_ (C × C)) :
    IsMate (nestEval (mapCap (tensor C) ep) (mapCap (tensor C) eq))
      (mapCap (tensor C) (nestEval ep eq))
      (μ (tensor C) p q) (δ (tensor C) q' p') := by
  unfold IsMate nestEval mapCap
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc ((tensor C).obj q') (_ ◁ μ (tensor C) p q),
    ← MonoidalCategory.whiskerLeft_comp ((tensor C).obj p'), Functor.Monoidal.μ_δ,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A sheeted cap moves across an object by the half-braidings of its legs. -/
theorem half_mapCap {q' q : C × C} (e : q' ⊗ q ⟶ 𝟙_ (C × C)) (X : C) :
    (α_ _ _ X).hom ≫ (tensor C).obj q' ◁ (half q X).hom ≫ (α_ _ X _).inv ≫
        (half q' X).hom ▷ (tensor C).obj q ≫ (α_ X _ _).hom ≫ X ◁ mapCap (tensor C) e =
      mapCap (tensor C) e ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  have hu : (half (𝟙_ (C × C)) X).hom =
      η (tensor C) ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ ε (tensor C) := by
    rw [← half_tensorUnit, ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight,
      Category.id_comp]
  rw [mapCap, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    ← half_μ_assoc, ← half_naturality_left_assoc, hu]
  simp [← MonoidalCategory.whiskerLeft_comp]

/-- The mate of an inverse half-braiding is the inverse half-braiding. -/
theorem isMate_half_inv {q' q : C × C} (e : q' ⊗ q ⟶ 𝟙_ (C × C)) {a' a : C}
    (ea : a' ⊗ a ⟶ 𝟙_ C) :
    IsMate (nestEval ea (mapCap (tensor C) e)) (nestEval (mapCap (tensor C) e) ea) (half q a).inv
      (half q' a').inv := by
  unfold IsMate
  have key : ((tensor C).obj q' ⊗ a') ◁ (half q a).hom ≫ nestEval ea (mapCap (tensor C) e) =
      (half q' a').hom ▷ ((tensor C).obj q ⊗ a) ≫ nestEval (mapCap (tensor C) e) ea := by
    unfold nestEval
    symm
    calc
      _ = 𝟙 _ ⊗≫ (half q' a').hom ▷ ((tensor C).obj q ⊗ a) ⊗≫
          a' ◁ (mapCap (tensor C) e ▷ a ≫ (λ_ a).hom ≫ (ρ_ a).inv) ⊗≫ ea := by monoidal
      _ = 𝟙 _ ⊗≫ ((half q' a').hom ▷ ((tensor C).obj q ⊗ a) ≫
            (a' ⊗ (tensor C).obj q') ◁ (half q a).hom) ⊗≫
          a' ◁ (half q' a).hom ▷ (tensor C).obj q ⊗≫
          ((a' ⊗ a) ◁ mapCap (tensor C) e ≫ ea ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [← half_mapCap]; monoidal
      _ = 𝟙 _ ⊗≫ ((tensor C).obj q' ⊗ a') ◁ (half q a).hom ⊗≫
          ((half q' (a' ⊗ a)).hom ≫ ea ▷ (tensor C).obj q') ▷ (tensor C).obj q ⊗≫
            mapCap (tensor C) e := by
        rw [← whisker_exchange, whisker_exchange (f := ea), half_tensor]; monoidal
      _ = _ := by
        rw [← half_naturality, half_unit]; monoidal
  rw [← cancel_epi ((half q' a').hom ▷ (a ⊗ (tensor C).obj q)), hom_inv_whiskerRight_assoc,
    ← whisker_exchange_assoc, ← key, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The cap of a sheeted object beside an object: the sheeted leg passes the other leg, and the
caps are nested. -/
def besideEval {q' q : C × C} (e : q' ⊗ q ⟶ 𝟙_ (C × C)) {a' a : C} (ea : a' ⊗ a ⟶ 𝟙_ C) :
    ((tensor C).obj q' ⊗ a') ⊗ ((tensor C).obj q ⊗ a) ⟶ 𝟙_ C :=
  (half q' a').hom ▷ _ ≫ nestEval (mapCap (tensor C) e) ea

/-- The cap that a cup of a corner becomes. -/
def cornerCap {k' k : C × C} (e : k' ⊗ k ⟶ 𝟙_ (C × C)) (γ : 𝟙_ C ⟶ (tensor C).obj k) :
    (tensor C).obj k' ⟶ 𝟙_ C :=
  (ρ_ _).inv ≫ (tensor C).obj k' ◁ γ ≫ mapCap (tensor C) e

variable {p' p q' q k' k : C × C} {a' a b' b : C}

/-- Mates in plain caps are mates in the caps of sheeted objects beside objects, passed
through. -/
theorem IsMate.beside {ep : p' ⊗ p ⟶ 𝟙_ (C × C)} {eq : q' ⊗ q ⟶ 𝟙_ (C × C)}
    {ea : a' ⊗ a ⟶ 𝟙_ C} {eb : b' ⊗ b ⟶ 𝟙_ C}
    {f : (tensor C).obj p ⊗ a ⟶ (tensor C).obj q ⊗ b}
    {f' : b' ⊗ (tensor C).obj q' ⟶ a' ⊗ (tensor C).obj p'}
    {g : (tensor C).obj q' ⊗ b' ⟶ (tensor C).obj p' ⊗ a'}
    (h : IsMate (nestEval (mapCap (tensor C) ep) ea) (nestEval (mapCap (tensor C) eq) eb) f f')
    (hg : (half q' b').hom ≫ f' = g ≫ (half p' a').hom) :
    IsMate (besideEval ep ea) (besideEval eq eb) f g := by
  have := h.conj (half q' b').hom (half p' a')
  rwa [reassoc_of% hg, Iso.hom_inv_id, Category.comp_id] at this

/-- **A created first factor becomes a capped last one.** -/
theorem isMate_cupFirst (eq : q' ⊗ q ⟶ 𝟙_ (C × C)) (ek : k' ⊗ k ⟶ 𝟙_ (C × C))
    (ea : a' ⊗ a ⟶ 𝟙_ C) (γ : 𝟙_ C ⟶ (tensor C).obj k) :
    IsMate (besideEval eq ea) (besideEval (nestEval ek eq) ea) (cupFirst γ q a)
      (capLast q' (cornerCap ek γ) a') := by
  have h := (IsMate.insertLeft (nestEval (mapCap (tensor C) eq) ea) (mapCap (tensor C) ek) γ).comp
    ((IsMate.associatorInv (mapCap (tensor C) ek) (mapCap (tensor C) eq) ea).comp
      ((μ_mapCap_nestEval ek eq).whiskerRight ea))
  refine IsMate.beside (f' := _) (g := _)
    (by simpa only [cupFirst, merge, Category.assoc] using h) ?_
  have hd : δ (tensor C) q' k' ▷ a' ≫ (α_ _ _ _).hom ≫ (tensor C).obj q' ◁ (half k' a').hom ≫
      (α_ _ _ _).inv ≫ (half q' a').hom ▷ (tensor C).obj k' ≫ (α_ _ _ _).hom =
        (half (q' ⊗ k') a').hom ≫ a' ◁ δ (tensor C) q' k' := by
    rw [← cancel_mono (a' ◁ μ (tensor C) q' k')]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [← half_μ, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight,
      Category.id_comp]
  simp only [cornerCap, capLast, split, Category.assoc]
  rw [← reassoc_of% hd]
  simp only [Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  calc
    _ = δ (tensor C) q' k' ▷ a' ⊗≫ (tensor C).obj q' ◁ (half k' a').hom ⊗≫
        ((half q' a').hom ▷ (tensor C).obj k' ≫
          (a' ⊗ (tensor C).obj q') ◁ ((ρ_ _).inv ≫ (tensor C).obj k' ◁ γ ≫ mapCap (tensor C) ek)) ⊗≫
          𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- **A created last factor becomes a capped first one.** -/
theorem isMate_cupLast (ep : p' ⊗ p ⟶ 𝟙_ (C × C)) (ek : k' ⊗ k ⟶ 𝟙_ (C × C))
    (ea : a' ⊗ a ⟶ 𝟙_ C) (γ : 𝟙_ C ⟶ (tensor C).obj k) :
    IsMate (besideEval ep ea) (besideEval (nestEval ep ek) ea) (cupLast p γ a)
      (capFirst (cornerCap ek γ) p' a') := by
  have h := (((IsMate.insertRight ea (mapCap (tensor C) ek) γ).comp
      (isMate_half_inv ek ea)).whiskerLeft (mapCap (tensor C) ep)).comp
    ((IsMate.associatorInv (mapCap (tensor C) ep) (mapCap (tensor C) ek) ea).comp
      ((μ_mapCap_nestEval ep ek).whiskerRight ea))
  refine IsMate.beside (f' := _) (g := _)
    (by simpa only [cupLast, merge, Category.assoc, MonoidalCategory.whiskerLeft_comp] using h) ?_
  have hd : δ (tensor C) k' p' ▷ a' ≫ (α_ _ _ _).hom ≫ (tensor C).obj k' ◁ (half p' a').hom ≫
      (α_ _ _ _).inv ≫ (half k' a').hom ▷ (tensor C).obj p' ≫ (α_ _ _ _).hom =
        (half (k' ⊗ p') a').hom ≫ a' ◁ δ (tensor C) k' p' := by
    rw [← cancel_mono (a' ◁ μ (tensor C) k' p')]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [← half_μ, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight,
      Category.id_comp]
  simp only [cornerCap, capFirst, split, Category.assoc]
  rw [← reassoc_of% hd]
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, comp_whiskerRight, Category.assoc]
  calc
    _ = δ (tensor C) k' p' ▷ a' ⊗≫ ((tensor C).obj k' ◁ (half p' a').hom ≫
        ((ρ_ _).inv ≫ (tensor C).obj k' ◁ γ ≫ mapCap (tensor C) ek) ▷ (a' ⊗ (tensor C).obj p')) ⊗≫
          𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- **A backward passage becomes a passage.** -/
theorem isMate_unpassFirst (ep : p' ⊗ p ⟶ 𝟙_ (C × C)) (eq : q' ⊗ q ⟶ 𝟙_ (C × C))
    (ea : a' ⊗ a ⟶ 𝟙_ C) (eb : b' ⊗ b ⟶ 𝟙_ C) :
    IsMate (nestEval (besideEval ep ea) (besideEval eq eb))
      (besideEval (nestEval ep eq) (nestEval ea eb)) (unpassFirst p q a b)
      (passFirst q' p' b' a') := by
  have h : IsMate (nestEval (nestEval (mapCap (tensor C) ep) ea)
      (nestEval (mapCap (tensor C) eq) eb))
      (nestEval (mapCap (tensor C) (nestEval ep eq)) (nestEval ea eb)) _ _ :=
    (IsMate.associator (mapCap (tensor C) ep) ea (nestEval (mapCap (tensor C) eq) eb)).comp
      (((((IsMate.associatorInv ea (mapCap (tensor C) eq) eb).comp
        ((isMate_half_inv eq ea).whiskerRight eb)).comp
          (IsMate.associator (mapCap (tensor C) eq) ea eb)).whiskerLeft (mapCap (tensor C) ep)).comp
        ((IsMate.associatorInv (mapCap (tensor C) ep) (mapCap (tensor C) eq) (nestEval ea eb)).comp
          ((μ_mapCap_nestEval ep eq).whiskerRight (nestEval ea eb))))
  have hc := h.conj (half (q' ⊗ p') (b' ⊗ a')).hom
    ((half q' b') ⊗ᵢ (half p' a'))
  have he : ((half q' b' ⊗ᵢ half p' a').hom ▷ (((tensor C).obj p ⊗ a) ⊗ (tensor C).obj q ⊗ b)) ≫
      nestEval (nestEval (mapCap (tensor C) ep) ea) (nestEval (mapCap (tensor C) eq) eb) =
        nestEval (besideEval ep ea) (besideEval eq eb) := by
    simp only [besideEval, nestEval, tensorIso_hom, tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ ((half q' b').hom ▷
          ((((tensor C).obj p' ⊗ a') ⊗ ((tensor C).obj p ⊗ a)) ⊗ ((tensor C).obj q ⊗ b)) ≫
          (b' ⊗ (tensor C).obj q') ◁ (((half p' a').hom ▷ ((tensor C).obj p ⊗ a) ≫
            (α_ _ _ _).hom ≫ a' ◁ ((α_ _ _ _).inv ≫ mapCap (tensor C) ep ▷ a ≫ (λ_ a).hom) ≫ ea) ▷
              ((tensor C).obj q ⊗ b))) ⊗≫
            ((α_ _ _ _).hom ≫ b' ◁ ((α_ _ _ _).inv ≫ mapCap (tensor C) eq ▷ b ≫ (λ_ b).hom) ≫
              eb) := by
        monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [he] at hc
  have hq : (half (q' ⊗ p') (b' ⊗ a')).hom ≫ (b' ⊗ a') ◁ δ (tensor C) q' p' =
      δ (tensor C) q' p' ▷ (b' ⊗ a') ≫ (α_ _ _ _).hom ≫
        (tensor C).obj q' ◁ (half p' (b' ⊗ a')).hom ≫ (α_ _ _ _).inv ≫
          (half q' (b' ⊗ a')).hom ▷ (tensor C).obj p' ≫ (α_ _ _ _).hom := by
    rw [← cancel_mono ((b' ⊗ a') ◁ μ (tensor C) q' p')]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [← half_μ, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight,
      Category.id_comp]
  refine (congrArg₂ (IsMate (nestEval (besideEval ep ea) (besideEval eq eb))
      (besideEval (nestEval ep eq) (nestEval ea eb)))
    (show _ = unpassFirst p q a b from ?_) (show _ = passFirst q' p' b' a' from ?_)) ▸ hc
  · simp only [unpassFirst, merge, Category.assoc]
  simp only [passFirst, split, Category.assoc]
  rw [reassoc_of% hq, half_tensor, half_tensor]
  simp only [tensorIso_inv, tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  calc
    _ = δ (tensor C) q' p' ▷ (b' ⊗ a') ⊗≫ (tensor C).obj q' ◁ (half p' b').hom ▷ a' ⊗≫
        (tensor C).obj q' ◁ b' ◁ (half p' a').hom ⊗≫
          (half q' b').hom ▷ (a' ⊗ (tensor C).obj p') ⊗≫
            b' ◁ ((half q' a').hom ≫ (half q' a').inv) ▷ (tensor C).obj p' ⊗≫
              (half q' b').inv ▷ (a' ⊗ (tensor C).obj p') ⊗≫
                ((tensor C).obj q' ⊗ b') ◁ (half p' a').inv ⊗≫ 𝟙 _ := by monoidal
    _ = δ (tensor C) q' p' ▷ (b' ⊗ a') ⊗≫ (tensor C).obj q' ◁ (half p' b').hom ▷ a' ⊗≫
        (tensor C).obj q' ◁ b' ◁ (half p' a').hom ⊗≫
          ((half q' b').hom ≫ (half q' b').inv) ▷ (a' ⊗ (tensor C).obj p') ⊗≫
            ((tensor C).obj q' ⊗ b') ◁ (half p' a').inv ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = δ (tensor C) q' p' ▷ (b' ⊗ a') ⊗≫ (tensor C).obj q' ◁ (half p' b').hom ▷ a' ⊗≫
        (tensor C).obj q' ◁ b' ◁ ((half p' a').hom ≫ (half p' a').inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- **The mate of the body of a mirrored vertex** is the body of an open vertex on the partners:
the sides in the opposite order, each cup a cap. -/
theorem isMate_mirrorBody {K₀ A K₁ B K₂ K₀' A' K₁' B' K₂' : C × C}
    (e₀ : K₀' ⊗ K₀ ⟶ 𝟙_ (C × C)) (eA : A' ⊗ A ⟶ 𝟙_ (C × C)) (e₁ : K₁' ⊗ K₁ ⟶ 𝟙_ (C × C))
    (eB : B' ⊗ B ⟶ 𝟙_ (C × C)) (e₂ : K₂' ⊗ K₂ ⟶ 𝟙_ (C × C)) (ea : a' ⊗ a ⟶ 𝟙_ C)
    (eb : b' ⊗ b ⟶ 𝟙_ C) (γ₀ : 𝟙_ C ⟶ (tensor C).obj K₀) (γ₁ : 𝟙_ C ⟶ (tensor C).obj K₁)
    (γ₂ : 𝟙_ C ⟶ (tensor C).obj K₂) :
    IsMate (nestEval (besideEval eA ea) (besideEval eB eb))
      (besideEval (nestEval e₀ (nestEval eA (nestEval e₁ (nestEval eB e₂))))
        (nestEval ea eb))
      (mirrorBody γ₀ A γ₁ B γ₂ a b)
      ((tensor C).map ((α_ ((K₂' ⊗ B') ⊗ K₁') A' K₀').hom ≫ (α_ (K₂' ⊗ B') K₁' _).hom ≫
          (α_ K₂' B' _).hom) ▷ (b' ⊗ a') ≫
        vertexBody (cornerCap e₂ γ₂) B' (cornerCap e₁ γ₁) A' (cornerCap e₀ γ₀) b' a') := by
  have h := (((isMate_cupLast eB e₂ eb γ₂).comp
      (isMate_cupFirst (nestEval eB e₂) e₁ eb γ₁)).whiskerLeft (besideEval eA ea)).comp
    ((isMate_unpassFirst eA (nestEval e₁ (nestEval eB e₂)) ea eb).comp
      (isMate_cupFirst (nestEval eA (nestEval e₁ (nestEval eB e₂))) e₀ (nestEval ea eb) γ₀))
  convert h using 1
  · rfl
  · simp only [vertexBody, Functor.map_comp, comp_whiskerRight, Category.assoc]
    generalize cornerCap e₀ γ₀ = κ₀
    generalize cornerCap e₁ γ₁ = κ₁
    generalize cornerCap e₂ γ₂ = κ₂
    have hA : capLast (((K₂' ⊗ B') ⊗ K₁') ⊗ A') κ₀ (b' ⊗ a') ≫
        passFirst ((K₂' ⊗ B') ⊗ K₁') A' b' a' =
        (tensor C).map (α_ ((K₂' ⊗ B') ⊗ K₁') A' K₀').hom ▷ (b' ⊗ a') ≫
          passFirst ((K₂' ⊗ B') ⊗ K₁') (A' ⊗ K₀') b' a' ≫ _ ◁ capLast A' κ₀ a' := by
      rw [capLast_eq, capBehind_tensor, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Category.assoc, ← id_tensorHom b', passFirst_naturality, MonoidalCategory.whiskerLeft_id,
        id_tensorHom, passFirst_append_assoc, capLast_eq, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% hA]
    rw [whisker_exchange_assoc, whisker_exchange, passFirst_comp_capLast_assoc,
      whisker_exchange_assoc, passFirst_comp_capFirst_assoc,
      ← MonoidalCategory.whiskerLeft_comp]

end LatticeConjectures.Skein
