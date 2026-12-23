/-
Functors of two variables with a two-sided balancing come from rotations.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.Rotation

/-!
# Two-sided balancings and rotations

Let `D` be a functor of two variables on a monoidal category `C` with a balancing over `C × Cᴹᵒᵖ`,
that is, isomorphisms `D ((d ⊗ m) ⊗ c, n) ≅ D (m, (c ⊗ n) ⊗ d)`. Moving an object `m` of the first
variable to the front of the second variable or around to its end gives isomorphisms
`D (m, n) ≅ D (𝟙, m ⊗ n)` and `D (m, n) ≅ D (𝟙, n ⊗ m)`, and so a rotation of `D (𝟙, -)`.

* `FurtherProofs.TVRT.rotation`: this rotation.
* `FurtherProofs.TVRT.turn_headIso`: the balancing of `D` in terms of its rotation.
* `FurtherProofs.TVRT.Rotation.balancedData_rotation`: the rotation of the balanced functor of a
  rotation is that rotation.
-/

namespace FurtherProofs.TVRT

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type u'} [Category.{v'} L]

attribute [local instance] twoSidedLeftAction turnedRightAction

open scoped MonoidalLeftAction MonoidalRightAction

variable (D : BalancedData (C × Cᴹᵒᵖ) C C L)

/-- The balancing `D ((d ⊗ m) ⊗ c, n) ≅ D (m, (c ⊗ n) ⊗ d)`. -/
def turn (m c d n : C) :
    (D.functor.obj ((d ⊗ m) ⊗ c)).obj n ≅ (D.functor.obj m).obj ((c ⊗ n) ⊗ d) :=
  D.balancing m (c, mop d) n

/-- The balancing is natural in its first three variables. -/
@[reassoc]
theorem turn_natural {m m' c c' d d' : C} (f : m ⟶ m') (g : c ⟶ c') (e : d ⟶ d') (n : C) :
    (D.functor.map ((e ⊗ₘ f) ⊗ₘ g)).app n ≫ (turn D m' c' d' n).hom =
      (turn D m c d n).hom ≫ (D.functor.map f).app ((c ⊗ n) ⊗ d) ≫
        (D.functor.obj m').map ((g ▷ n) ⊗ₘ e) := by
  have h := D.balancing_naturality f (x := (c, mop d)) (x' := (c', mop d'))
    (Prod.mkHom g (Quiver.Hom.mop e)) (𝟙 n)
  have e₁ : (d ◁ f) ▷ c ≫ ((e ▷ m') ⊗ₘ g) = (e ⊗ₘ f) ⊗ₘ g := by
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  have e₂ : ((g ▷ n) ⊗ₘ e) ≫ (c' ◁ 𝟙 n) ▷ d' = (g ▷ n) ⊗ₘ e := by simp
  change (D.functor.map ((d ◁ f) ▷ c ≫ ((e ▷ m') ⊗ₘ g))).app n ≫
    (D.functor.obj ((d' ⊗ m') ⊗ c')).map (𝟙 n) ≫ (turn D m' c' d' n).hom =
      (turn D m c d n).hom ≫ (D.functor.map f).app ((c ⊗ n) ⊗ d) ≫
        (D.functor.obj m').map (((g ▷ n) ⊗ₘ e) ≫ (c' ◁ 𝟙 n) ▷ d') at h
  rwa [e₁, e₂, CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- The balancing is natural in its last variable. -/
@[reassoc]
theorem turn_natural_right (m c d : C) {n n' : C} (g : n ⟶ n') :
    (D.functor.obj ((d ⊗ m) ⊗ c)).map g ≫ (turn D m c d n').hom =
      (turn D m c d n).hom ≫ (D.functor.obj m).map ((c ◁ g) ▷ d) := by
  have h := D.balancing_naturality (𝟙 m) (𝟙 (c, mop d)) g
  have e₁ : (d ◁ 𝟙 m) ▷ c ≫ ((𝟙 d ▷ m) ⊗ₘ 𝟙 c) = 𝟙 _ := by simp
  have e₂ : ((𝟙 c ▷ n) ⊗ₘ 𝟙 d) ≫ (c ◁ g) ▷ d = (c ◁ g) ▷ d := by simp
  change (D.functor.map ((d ◁ 𝟙 m) ▷ c ≫ ((𝟙 d ▷ m) ⊗ₘ 𝟙 c))).app n ≫
    (D.functor.obj ((d ⊗ m) ⊗ c)).map g ≫ (turn D m c d n').hom =
      (turn D m c d n).hom ≫ (D.functor.map (𝟙 m)).app ((c ⊗ n) ⊗ d) ≫
        (D.functor.obj m).map (((𝟙 c ▷ n) ⊗ₘ 𝟙 d) ≫ (c ◁ g) ▷ d) at h
  rwa [e₁, e₂, D.functor.map_id, D.functor.map_id, NatTrans.id_app, NatTrans.id_app,
    Category.id_comp, Category.id_comp] at h

/-- Two successive balancings are a balancing. -/
@[reassoc]
theorem turn_turn (m c c' d d' n : C) :
    (turn D ((d ⊗ m) ⊗ c) c' d' n).hom ≫ (turn D m c d ((c' ⊗ n) ⊗ d')).hom =
      (D.functor.map (((α_ d' (d ⊗ m) c).inv ≫ (α_ d' d m).inv ▷ c) ▷ c' ≫
        (α_ ((d' ⊗ d) ⊗ m) c c').hom)).app n ≫ (turn D m (c ⊗ c') (d' ⊗ d) n).hom ≫
          (D.functor.obj m).map ((α_ ((c ⊗ c') ⊗ n) d' d).inv ≫
            ((α_ c c' n).hom ▷ d' ≫ (α_ c (c' ⊗ n) d').hom) ▷ d) := by
  have h := D.pentagon m (c, mop d) (c', mop d') n
  change (D.functor.map ((α_ ((d' ⊗ d) ⊗ m) c c').inv ≫
      ((α_ d' d m).hom ▷ c ≫ (α_ d' (d ⊗ m) c).hom) ▷ c')).app n ≫
    (turn D ((d ⊗ m) ⊗ c) c' d' n).hom ≫ (turn D m c d ((c' ⊗ n) ⊗ d')).hom =
    (turn D m (c ⊗ c') (d' ⊗ d) n).hom ≫
      (D.functor.obj m).map ((α_ ((c ⊗ c') ⊗ n) d' d).inv ≫
        ((α_ c c' n).hom ▷ d' ≫ (α_ c (c' ⊗ n) d').hom) ▷ d) at h
  rw [← h, ← NatTrans.comp_app_assoc, ← D.functor.map_comp]
  have e : (((α_ d' (d ⊗ m) c).inv ≫ (α_ d' d m).inv ▷ c) ▷ c' ≫
    (α_ ((d' ⊗ d) ⊗ m) c c').hom) ≫ (α_ ((d' ⊗ d) ⊗ m) c c').inv ≫
      ((α_ d' d m).hom ▷ c ≫ (α_ d' (d ⊗ m) c).hom) ▷ c' = 𝟙 _ := by monoidal
  rw [e, D.functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The balancing `D ((d ⊗ m) ⊗ c, n) ⟶ D (m, (c ⊗ n) ⊗ d)`, preceded and followed by given
morphisms. -/
def slide {a b m n c d : C} (s : a ⟶ (d ⊗ m) ⊗ c) (t : (c ⊗ n) ⊗ d ⟶ b) :
    (D.functor.obj a).obj n ⟶ (D.functor.obj m).obj b :=
  (D.functor.map s).app n ≫ (turn D m c d n).hom ≫ (D.functor.obj m).map t

/-- A morphism of the first variable that precedes. -/
@[reassoc]
theorem map_slide {a a' b m n c d : C} (f : a' ⟶ a) (s : a ⟶ (d ⊗ m) ⊗ c)
    (t : (c ⊗ n) ⊗ d ⟶ b) : (D.functor.map f).app n ≫ slide D s t = slide D (f ≫ s) t := by
  simp [slide]

/-- A morphism of the second variable that follows. -/
@[reassoc]
theorem slide_map {a b b' m n c d : C} (s : a ⟶ (d ⊗ m) ⊗ c) (t : (c ⊗ n) ⊗ d ⟶ b)
    (g : b ⟶ b') : slide D s t ≫ (D.functor.obj m).map g = slide D s (t ≫ g) := by
  simp [slide]

/-- A morphism of the first variable that follows. -/
@[reassoc]
theorem slide_map_app {a b m m' n c d : C} (s : a ⟶ (d ⊗ m) ⊗ c) (t : (c ⊗ n) ⊗ d ⟶ b)
    (f : m ⟶ m') : slide D s t ≫ (D.functor.map f).app b = slide D (s ≫ (d ◁ f) ▷ c) t := by
  have h := turn_natural D f (𝟙 c) (𝟙 d) n
  simp only [id_tensorHom, tensorHom_id, id_whiskerRight, CategoryTheory.Functor.map_id,
    Category.comp_id] at h
  simp only [slide, Category.assoc, D.functor.map_comp, NatTrans.comp_app]
  rw [(D.functor.map f).naturality, reassoc_of% h]

/-- A morphism of the second variable that precedes. -/
@[reassoc]
theorem functor_map_slide {a b m n n' c d : C} (g : n ⟶ n') (s : a ⟶ (d ⊗ m) ⊗ c)
    (t : (c ⊗ n') ⊗ d ⟶ b) :
    (D.functor.obj a).map g ≫ slide D s t = slide D s ((c ◁ g) ▷ d ≫ t) := by
  simp only [slide, Functor.map_comp]
  rw [(D.functor.map s).naturality_assoc, turn_natural_right_assoc D]

/-- The balancings of isomorphic objects agree, through the isomorphisms. -/
theorem slide_congr {a b m n c c' d d' : C} (g : c ⟶ c') (e : d ⟶ d') {s : a ⟶ (d ⊗ m) ⊗ c}
    {s' : a ⟶ (d' ⊗ m) ⊗ c'} {t : (c ⊗ n) ⊗ d ⟶ b} {t' : (c' ⊗ n) ⊗ d' ⟶ b}
    (hs : s ≫ ((e ▷ m) ⊗ₘ g) = s') (ht : ((g ▷ n) ⊗ₘ e) ≫ t' = t) :
    slide D s t = slide D s' t' := by
  have h := turn_natural D (𝟙 m) g e n
  simp only [tensorHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  rw [← hs, ← ht]
  simp only [slide, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% h]

/-- Two successive balancings are a balancing. -/
@[reassoc]
theorem slide_slide {a b n c c' d d' m n' e : C} (s : a ⟶ (d' ⊗ b) ⊗ c')
    (t : (c' ⊗ n) ⊗ d' ⟶ n') (s' : b ⟶ (d ⊗ m) ⊗ c) (t' : (c ⊗ n') ⊗ d ⟶ e) :
    slide D s t ≫ slide D s' t' =
      slide D (s ≫ (d' ◁ s') ▷ c' ≫ ((α_ d' (d ⊗ m) c).inv ≫ (α_ d' d m).inv ▷ c) ▷ c' ≫
          (α_ ((d' ⊗ d) ⊗ m) c c').hom)
        ((α_ ((c ⊗ c') ⊗ n) d' d).inv ≫ ((α_ c c' n).hom ▷ d' ≫ (α_ c (c' ⊗ n) d').hom) ▷ d ≫
          (c ◁ t) ▷ d ≫ t') := by
  have e₂ : slide D s' t' = (D.functor.map s').app n' ≫ slide D (𝟙 _) t' := by
    rw [map_slide, Category.comp_id]
  have e₃ : slide D (s ≫ (d' ◁ s') ▷ c') t =
      slide D (s ≫ (d' ◁ s') ▷ c') (𝟙 _) ≫ (D.functor.obj ((d ⊗ m) ⊗ c)).map t := by
    rw [slide_map, Category.id_comp]
  rw [e₂, slide_map_app_assoc, e₃, Category.assoc, functor_map_slide]
  simp only [slide, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.assoc]
  rw [turn_turn_assoc]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- The isomorphism `D (m, n) ≅ D (𝟙, m ⊗ n)` that moves `m` to the second variable. -/
def headIso (m n : C) : (D.functor.obj m).obj n ≅ (D.functor.obj (𝟙_ C)).obj (m ⊗ n) :=
  (D.functor.mapIso ((λ_ m).symm ≪≫ whiskerRightIso (λ_ (𝟙_ C)).symm m)).app n ≪≫
    turn D (𝟙_ C) m (𝟙_ C) n ≪≫ (D.functor.obj (𝟙_ C)).mapIso (ρ_ (m ⊗ n))

/-- The isomorphism `D (m, n) ≅ D (𝟙, n ⊗ m)` that moves `m` around to the end of the second
variable. -/
def tailIso (m n : C) : (D.functor.obj m).obj n ≅ (D.functor.obj (𝟙_ C)).obj (n ⊗ m) :=
  (D.functor.mapIso ((ρ_ m).symm ≪≫ (ρ_ (m ⊗ 𝟙_ C)).symm)).app n ≪≫
    turn D (𝟙_ C) (𝟙_ C) m n ≪≫ (D.functor.obj (𝟙_ C)).mapIso (whiskerRightIso (λ_ n) m)

/-- The isomorphism that moves `m` to the front, as a balancing. -/
theorem headIso_hom (m n : C) : (headIso D m n).hom =
    slide D ((λ_ m).inv ≫ (λ_ (𝟙_ C)).inv ▷ m) (ρ_ (m ⊗ n)).hom :=
  rfl

/-- The isomorphism that moves `m` around to the end, as a balancing. -/
theorem tailIso_hom (m n : C) : (tailIso D m n).hom =
    slide D ((ρ_ m).inv ≫ (ρ_ (m ⊗ 𝟙_ C)).inv) ((λ_ n).hom ▷ m) :=
  rfl

/-- The isomorphisms that move the first variable to the front are natural. -/
@[reassoc]
theorem headIso_natural {m m' n n' : C} (f : m ⟶ m') (g : n ⟶ n') :
    (D.functor.map f).app n ≫ (D.functor.obj m').map g ≫ (headIso D m' n').hom =
      (headIso D m n).hom ≫ (D.functor.obj (𝟙_ C)).map (f ⊗ₘ g) := by
  rw [headIso_hom, headIso_hom, functor_map_slide, map_slide, slide_map]
  refine (slide_congr D f (𝟙 _) ?_ ?_).symm
  · simp
  · simp [MonoidalCategory.tensorHom_def]

/-- The isomorphisms that move the first variable around to the end are natural. -/
@[reassoc]
theorem tailIso_natural {m m' n n' : C} (f : m ⟶ m') (g : n ⟶ n') :
    (D.functor.map f).app n ≫ (D.functor.obj m').map g ≫ (tailIso D m' n').hom =
      (tailIso D m n).hom ≫ (D.functor.obj (𝟙_ C)).map (g ⊗ₘ f) := by
  rw [tailIso_hom, tailIso_hom, functor_map_slide, map_slide, slide_map]
  refine (slide_congr D (𝟙 _) f ?_ ?_).symm
  · simp
  · simp [MonoidalCategory.tensorHom_def, whisker_exchange]

/-- The isomorphism `D (u ⊗ v, y) ⟶ D (u, v ⊗ y)`. -/
def headPart (u v y : C) : (D.functor.obj (u ⊗ v)).obj y ⟶ (D.functor.obj u).obj (v ⊗ y) :=
  slide D ((λ_ u).inv ▷ v) (ρ_ (v ⊗ y)).hom

/-- The isomorphism `D (u ⊗ v, y) ⟶ D (v, y ⊗ u)`. -/
def tailPart (u v y : C) : (D.functor.obj (u ⊗ v)).obj y ⟶ (D.functor.obj v).obj (y ⊗ u) :=
  slide D (ρ_ (u ⊗ v)).inv ((λ_ y).hom ▷ u)

/-- Moving `v` and then `u` to the front moves `u ⊗ v` to the front. -/
theorem headPart_headIso (u v y : C) : headPart D u v y ≫ (headIso D u (v ⊗ y)).hom =
    (headIso D (u ⊗ v) y).hom ≫ (D.functor.obj (𝟙_ C)).map (α_ u v y).hom := by
  rw [headPart, headIso_hom, headIso_hom, slide_slide, slide_map]
  refine slide_congr D (𝟙 _) (λ_ (𝟙_ C)).hom ?_ ?_
  · simp only [MonoidalCategory.tensorHom_def]
    monoidal
  · simp only [MonoidalCategory.tensorHom_def]
    monoidal

/-- Moving `u` and then `v` around to the end moves `u ⊗ v` there. -/
theorem tailPart_tailIso (u v y : C) : tailPart D u v y ≫ (tailIso D v (y ⊗ u)).hom ≫
    (D.functor.obj (𝟙_ C)).map (α_ y u v).hom = (tailIso D (u ⊗ v) y).hom := by
  rw [tailPart, tailIso_hom, tailIso_hom, slide_map, slide_slide]
  refine slide_congr D (λ_ (𝟙_ C)).hom (𝟙 _) ?_ ?_
  · simp only [MonoidalCategory.tensorHom_def]
    monoidal
  · simp only [MonoidalCategory.tensorHom_def]
    monoidal

/-- Moving `v` to the front commutes with moving `u` around to the end. -/
theorem headPart_tailIso (u v y : C) : headPart D u v y ≫ (tailIso D u (v ⊗ y)).hom ≫
    (D.functor.obj (𝟙_ C)).map (α_ v y u).hom =
      tailPart D u v y ≫ (headIso D v (y ⊗ u)).hom := by
  rw [headPart, tailPart, tailIso_hom, headIso_hom, slide_map, slide_slide, slide_slide]
  refine slide_congr D ((λ_ v).hom ≫ (ρ_ v).inv) ((λ_ u).hom ≫ (ρ_ u).inv) ?_ ?_
  · simp only [MonoidalCategory.tensorHom_def]
    monoidal
  · simp only [MonoidalCategory.tensorHom_def]
    monoidal

/-- The rotation of the functor `D (𝟙, -)`. -/
def rotation : Rotation (D.functor.obj (𝟙_ C)) where
  iso u y := (headIso D u y).symm ≪≫ tailIso D u y
  natural {u u' y y'} f g := by
    have h₁ := headIso_natural D f g
    have h₂ := tailIso_natural D f g
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← h₂, ← cancel_epi (headIso D u y).hom, ← reassoc_of% h₁]
    simp only [Iso.hom_inv_id_assoc]
  tensor u v y := by
    have h₁ := headPart_headIso D u v y
    have h₂ := tailPart_tailIso D u v y
    have h₃ := headPart_tailIso D u v y
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← cancel_epi (headIso D (u ⊗ v) y).hom, ← reassoc_of% h₁, ← h₂]
    simp only [Iso.hom_inv_id_assoc]
    rw [reassoc_of% h₃, Iso.hom_inv_id_assoc]

/-- The balancing in terms of the rotation. -/
theorem turn_headIso (m c d n : C) :
    (turn D m c d n).hom ≫ (headIso D m ((c ⊗ n) ⊗ d)).hom =
      (headIso D ((d ⊗ m) ⊗ c) n).hom ≫ ((rotation D).balancing m c d n).hom := by
  let R : (D.functor.obj ((d ⊗ m) ⊗ c)).obj n ⟶ (D.functor.obj d).obj (m ⊗ (c ⊗ n)) :=
    slide D ((α_ d m c).hom ≫ (λ_ d).inv ▷ (m ⊗ c)) ((ρ_ ((m ⊗ c) ⊗ n)).hom ≫ (α_ m c n).hom)
  have h₁ : R ≫ (headIso D d (m ⊗ (c ⊗ n))).hom = (headIso D ((d ⊗ m) ⊗ c) n).hom ≫
      (D.functor.obj (𝟙_ C)).map ((α_ (d ⊗ m) c n).hom ≫ (α_ d m (c ⊗ n)).hom) := by
    rw [headIso_hom, headIso_hom, slide_slide, slide_map]
    refine slide_congr D (α_ d m c).inv (λ_ (𝟙_ C)).hom ?_ ?_
    · simp only [MonoidalCategory.tensorHom_def]
      monoidal
    · simp only [MonoidalCategory.tensorHom_def]
      monoidal
  have h₂ : R ≫ (tailIso D d (m ⊗ (c ⊗ n))).hom ≫
      (D.functor.obj (𝟙_ C)).map (α_ m (c ⊗ n) d).hom =
        (turn D m c d n).hom ≫ (headIso D m ((c ⊗ n) ⊗ d)).hom := by
    have h : (turn D m c d n).hom = slide D (𝟙 _) (𝟙 _) := by simp [slide]
    rw [h, headIso_hom, tailIso_hom, slide_map, slide_slide, slide_slide]
    refine slide_congr D (λ_ (m ⊗ c)).hom ((λ_ d).hom ≫ (ρ_ d).inv) ?_ ?_
    · simp only [MonoidalCategory.tensorHom_def]
      monoidal
    · simp only [MonoidalCategory.tensorHom_def]
      monoidal
  rw [← h₂]
  simp only [Rotation.balancing, rotation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← reassoc_of% h₁, Iso.hom_inv_id_assoc]

/-- The rotation given by the balancing of a rotation is the rotation, through the unitors. -/
theorem Rotation.balancedData_rotation {h : C ⥤ L} (r : Rotation h) (u y : C) :
    ((rotation r.balancedData).iso u y).hom ≫ h.map (λ_ (y ⊗ u)).hom =
      h.map (λ_ (u ⊗ y)).hom ≫ (r.iso u y).hom := by
  let A : h.obj (u ⊗ y) ≅ h.obj (𝟙_ C ⊗ (u ⊗ y)) := headIso r.balancedData u y
  let B : h.obj (u ⊗ y) ≅ h.obj (𝟙_ C ⊗ (y ⊗ u)) := tailIso r.balancedData u y
  have h₁ : A.hom = h.map (λ_ (u ⊗ y)).inv := by
    change h.map (((λ_ u).symm ≪≫ whiskerRightIso (λ_ (𝟙_ C)).symm u).hom ▷ y) ≫
      (r.balancing (𝟙_ C) u (𝟙_ C) y).hom ≫ h.map (𝟙_ C ◁ (ρ_ (u ⊗ y)).hom) = _
    simp only [Rotation.balancing, Iso.trans_hom, Functor.mapIso_hom, r.iso_unit, ← h.map_comp,
      Category.assoc]
    refine congrArg h.map ?_
    simp only [Iso.symm_hom, whiskerRightIso_hom]
    monoidal
  have h₂ : B.hom = (r.iso u y).hom ≫ h.map (λ_ (y ⊗ u)).inv := by
    change h.map (((ρ_ u).symm ≪≫ (ρ_ (u ⊗ 𝟙_ C)).symm).hom ▷ y) ≫
      (r.balancing (𝟙_ C) (𝟙_ C) u y).hom ≫ h.map (𝟙_ C ◁ ((λ_ y).hom ▷ u)) = _
    have e₁ : (((ρ_ u).symm ≪≫ (ρ_ (u ⊗ 𝟙_ C)).symm).hom ▷ y) ≫
        ((α_ (u ⊗ 𝟙_ C) (𝟙_ C) y).hom ≫ (α_ u (𝟙_ C) (𝟙_ C ⊗ y)).hom) ≫
          u ◁ (λ_ (𝟙_ C ⊗ y) ≪≫ λ_ y).hom = 𝟙 _ := by
      simp only [Iso.trans_hom, Iso.symm_hom]
      monoidal
    have e₂ : (λ_ (𝟙_ C ⊗ y) ≪≫ λ_ y).inv ▷ u ≫ (α_ (𝟙_ C) (𝟙_ C ⊗ y) u).hom ≫
        𝟙_ C ◁ ((λ_ y).hom ▷ u) = (λ_ (y ⊗ u)).inv := by
      simp only [Iso.trans_inv]
      monoidal
    rw [← e₂, r.balancing_hom, r.iso_hom_eq u (λ_ (𝟙_ C ⊗ y) ≪≫ λ_ y)]
    simp only [Category.assoc]
    rw [← h.map_comp_assoc, ← h.map_comp_assoc, Category.assoc, e₁, h.map_id, Category.id_comp,
      ← h.map_comp, ← h.map_comp]
  change (A.inv ≫ B.hom) ≫ h.map (λ_ (y ⊗ u)).hom = _
  rw [h₂, Category.assoc, Iso.inv_comp_eq, h₁, Category.assoc, ← h.map_comp, Iso.inv_hom_id,
    ← h.map_comp_assoc, Iso.inv_hom_id]
  simp

end FurtherProofs.TVRT
