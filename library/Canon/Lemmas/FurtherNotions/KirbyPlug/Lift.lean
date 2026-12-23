/-
Functors out of the category of morphisms with feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Handles
import Canon.Lemmas.FurtherNotions.KirbyPlug.FilledEnds

/-!
# Functors out of the category of morphisms with feet

Let `F` be a functor from an enlargement `E` to an enlargement `E'`
(`FurtherNotions.KirbyPlug.Enlargement`) and suppose that `E'` has the feet of a 1-handle for the
morphisms which come from `E`.  Then `F` extends to the morphisms of `E` with the feet of one more
handle.

## Main definitions

* `FurtherNotions.KirbyPlug.Enlargement.Map.Feet`: feet of a handle in `E'`.
* `FurtherNotions.KirbyPlug.Enlargement.Map.Feet.lift`: the extended functor.
* `FurtherNotions.KirbyPlug.Enlargement.Map.feet`: the feet of the additional handle.
-/

open CategoryTheory MonoidalCategory

universe w w' w'' v u

noncomputable section

namespace FurtherNotions.KirbyPlug

namespace Enlargement.Map

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ} {E : Enlargement.{w} R}
  {E' : Enlargement.{w'} R} (F : Map E E') {P Q W X Y Z : E.Obj}

/-- A functor of enlargements respects the associators. -/
theorem functor_map_associator (X Y Z : E.Obj) : F.functor.map (α_ X Y Z).hom =
    (α_ (F.functor.obj X) (F.functor.obj Y) (F.functor.obj Z)).hom :=
  F.map_of _

/-- A functor of enlargements respects the inverses of the associators. -/
theorem functor_map_associator_inv (X Y Z : E.Obj) : F.functor.map (α_ X Y Z).inv =
    (α_ (F.functor.obj X) (F.functor.obj Y) (F.functor.obj Z)).inv :=
  F.map_of _

/-- A functor of enlargements respects the braidings. -/
theorem functor_map_braiding (X Y : E.Obj) : F.functor.map (β_ X Y).hom =
    (β_ (F.functor.obj X) (F.functor.obj Y)).hom :=
  F.map_of _

/-- A functor of enlargements respects the right unitors. -/
theorem functor_map_rightUnitor (X : E.Obj) : F.functor.map (ρ_ X).hom =
    (ρ_ (F.functor.obj X)).hom :=
  F.map_of _

/-- A functor of enlargements respects the inverses of the right unitors. -/
theorem functor_map_rightUnitor_inv (X : E.Obj) : F.functor.map (ρ_ X).inv =
    (ρ_ (F.functor.obj X)).inv :=
  F.map_of _

/-- A functor of enlargements respects the rings. -/
theorem functor_map_ring (X : E.Obj) : F.functor.map (E.rings.ring X) =
    E'.rings.ring (F.functor.obj X) :=
  F.map_of _

/-- A functor of enlargements respects the coevaluations. -/
theorem functor_map_coevaluation (X : E.Obj) : F.functor.map (η_ X Xᘁ) =
    η_ (F.functor.obj X) (F.functor.obj X)ᘁ :=
  F.map_of _

/-- A functor of enlargements respects strands on the left of a morphism with an open end. -/
theorem functor_map_rawLeft (f : X ⊗ P ⟶ Y) : F.functor.map (rawLeft Z f) =
    rawLeft (F.functor.obj Z) (X := F.functor.obj X) (P := F.functor.obj P) (F.functor.map f) := by
  rw [rawLeft, Functor.map_comp, functor_map_whiskerLeft, functor_map_associator]
  rfl

/-- A functor of enlargements respects strands on the right of a morphism with an open end. -/
theorem functor_map_rawRight (f : X ⊗ P ⟶ Y) : F.functor.map (rawRight f Z) =
    rawRight (X := F.functor.obj X) (P := F.functor.obj P) (F.functor.map f)
      (F.functor.obj Z) := by
  rw [rawRight, Functor.map_comp, Functor.map_comp, Functor.map_comp, functor_map_whiskerLeft,
    functor_map_whiskerRight, functor_map_associator, functor_map_associator_inv,
    functor_map_braiding]
  rfl

/-- A morphism of `E` with an end filled in `E'`. -/
def fill (c : 𝟙_ E'.Obj ⟶ F.functor.obj P) :
    (X ⊗ P ⟶ Y) →+ (F.functor.obj X ⟶ F.functor.obj Y) where
  toFun f := KirbyPlug.fill c (F.functor.map f : F.functor.obj (X ⊗ P) ⟶ F.functor.obj Y)
  map_zero' := (congrArg (KirbyPlug.fill c) (F.functor.map_zero _ _)).trans (fill_zero c)
  map_add' _ _ := (congrArg (KirbyPlug.fill c) F.functor.map_add).trans (fill_add c _ _)

variable (c : 𝟙_ E'.Obj ⟶ F.functor.obj P)

/-- A morphism behind may be composed before or after the end is filled. -/
theorem fill_comp (f : X ⊗ P ⟶ Y) (g : Y ⟶ Z) : F.fill c (f ≫ g) = F.fill c f ≫ F.functor.map g :=
  (congrArg (KirbyPlug.fill c) (F.functor.map_comp f g)).trans (KirbyPlug.fill_comp c _ _)

/-- A morphism in front may be composed before or after the end is filled. -/
theorem fill_pre (f : W ⟶ X) (g : X ⊗ P ⟶ Y) :
    F.fill c (f ▷ P ≫ g) = F.functor.map f ≫ F.fill c g := by
  have h : F.functor.map (f ▷ P ≫ g) = F.functor.map f ▷ F.functor.obj P ≫ F.functor.map g := by
    rw [Functor.map_comp, functor_map_whiskerRight]
    rfl
  exact (congrArg (KirbyPlug.fill c) h).trans (KirbyPlug.fill_pre c _ _)

/-- Strands on the left may be added before or after the end is filled. -/
theorem fill_rawLeft (f : X ⊗ P ⟶ Y) :
    F.fill c (rawLeft Z f) = F.functor.obj Z ◁ F.fill c f :=
  (congrArg (KirbyPlug.fill c) (F.functor_map_rawLeft f)).trans (KirbyPlug.fill_rawLeft c _)

/-- Strands on the right may be added before or after the end is filled. -/
theorem fill_rawRight (f : X ⊗ P ⟶ Y) :
    F.fill c (rawRight f Z) = F.fill c f ▷ F.functor.obj Z :=
  (congrArg (KirbyPlug.fill c) (F.functor_map_rawRight f)).trans (KirbyPlug.fill_rawRight c _)

variable {c} in
/-- The composite of two morphisms with filled ends. -/
theorem fill_comp_fill {d : 𝟙_ E'.Obj ⟶ F.functor.obj Q} {e : 𝟙_ E'.Obj ⟶ F.functor.obj (P ⊗ Q)}
    (h : (λ_ (𝟙_ E'.Obj)).inv ≫ (c ⊗ₘ d) = e) (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) :
    F.fill c f ≫ F.fill d g = F.fill e ((α_ X P Q).inv ≫ f ▷ Q ≫ g) := by
  subst h
  refine (KirbyPlug.fill_comp_fill c d _ _).trans ?_
  have h : F.functor.map ((α_ X P Q).inv ≫ f ▷ Q ≫ g) =
      (α_ (F.functor.obj X) (F.functor.obj P) (F.functor.obj Q)).inv ≫
        F.functor.map f ▷ F.functor.obj Q ≫ F.functor.map g := by
    rw [Functor.map_comp, Functor.map_comp, functor_map_whiskerRight, functor_map_associator_inv]
    rfl
  exact congrArg (KirbyPlug.fill _) h.symm

/-- A morphism at the end may belong to what fills it. -/
theorem fill_comp_left (e : P ⟶ Q) (f : X ⊗ Q ⟶ Y) :
    F.fill (c ≫ F.functor.map e) f = F.fill c (X ◁ e ≫ f) := by
  have h : F.functor.map (X ◁ e ≫ f) = F.functor.obj X ◁ F.functor.map e ≫ F.functor.map f := by
    rw [Functor.map_comp, functor_map_whiskerLeft]
    rfl
  exact (KirbyPlug.fill_comp_left c _ _).trans (congrArg (KirbyPlug.fill c) h.symm)

/-- An end that is filled with `0` gives `0`. -/
theorem zero_fill (f : X ⊗ P ⟶ Y) : F.fill 0 f = 0 :=
  KirbyPlug.zero_fill (X := F.functor.obj X) (P := F.functor.obj P) _

variable {c} in
/-- Ends that are filled with morphisms whose tensor product vanishes have the composite `0`. -/
theorem fill_comp_fill_eq_zero {d : 𝟙_ E'.Obj ⟶ F.functor.obj Q} (h : c ⊗ₘ d = 0)
    (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) : F.fill c f ≫ F.fill d g = 0 := by
  have e : (λ_ (𝟙_ E'.Obj)).inv ≫ (c ⊗ₘ d) = 0 := by rw [h, Limits.comp_zero]
  exact (F.fill_comp_fill e f g).trans (F.zero_fill _)

/-- A morphism of `E` with an endomorphism `m` of the unit of `E'` beside it. -/
def beside (m : 𝟙_ E'.Obj ⟶ F.functor.obj (𝟙_ E.Obj)) :
    (X ⟶ Y) →+ (F.functor.obj X ⟶ F.functor.obj Y) :=
  (F.fill m).comp (Preadditive.leftComp Y (ρ_ X).hom)

section Beside

variable (m : 𝟙_ E'.Obj ⟶ F.functor.obj (𝟙_ E.Obj))

/-- A morphism beside an endomorphism of the unit has a trivial end filled by it. -/
theorem beside_apply (f : X ⟶ Y) : F.beside m f = F.fill m ((ρ_ X).hom ≫ f) :=
  rfl

/-- The endomorphism of the unit may stand beside the first morphism of a composite. -/
theorem beside_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.beside m (f ≫ g) = F.beside m f ≫ F.functor.map g := by
  rw [beside_apply, beside_apply, ← Category.assoc, fill_comp]

/-- The endomorphism of the unit may stand beside the second morphism of a composite. -/
theorem comp_beside (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.beside m (f ≫ g) = F.functor.map f ≫ F.beside m g := by
  rw [beside_apply, beside_apply, ← rightUnitor_naturality_assoc, fill_pre]

/-- Strands on the left of a morphism beside an endomorphism of the unit. -/
theorem beside_whiskerLeft (f : X ⟶ Y) :
    F.beside m (Z ◁ f) = F.functor.obj Z ◁ F.beside m f := by
  refine Eq.trans ?_ (F.fill_rawLeft m ((ρ_ X).hom ≫ f))
  rw [beside_apply]
  congr 1
  simp [rawLeft]

/-- Strands on the right of a morphism beside an endomorphism of the unit. -/
theorem beside_whiskerRight (f : X ⟶ Y) :
    F.beside m (f ▷ Z) = F.beside m f ▷ F.functor.obj Z := by
  refine Eq.trans ?_ (F.fill_rawRight m ((ρ_ X).hom ≫ f))
  rw [beside_apply]
  congr 1
  simp [rawRight]

end Beside

section Ends

variable {J : Type*} {p q : J → E.Obj} {r : ∀ j, p j ⟶ p j} {s : ∀ j, q j ⟶ q j}

/-- `c` fills the ends `r`: it makes no difference to `c` what happens in front of `r`. -/
def IsFilling (r : ∀ j, p j ⟶ p j) (c : ∀ j, 𝟙_ E'.Obj ⟶ F.functor.obj (p j)) : Prop :=
  ∀ ⦃j : J⦄ ⦃X Y : E.Obj⦄ (f : X ⊗ p j ⟶ Y), X ◁ r j ≫ f = 0 → F.fill (c j) f = 0

variable {F} {c : ∀ j, 𝟙_ E'.Obj ⟶ F.functor.obj (p j)} (hc : F.IsFilling r c)
  {d : ∀ j, 𝟙_ E'.Obj ⟶ F.functor.obj (q j)} (hd : F.IsFilling s d)

open scoped Classical in
/-- Morphisms with open ends, the ends being filled. -/
def ends : Ends r X Y →+ (F.functor.obj X ⟶ F.functor.obj Y) :=
  DFinsupp.sumAddHom fun j => QuotientAddGroup.lift _ (F.fill (c j)) fun f hf => hc f hf

/-- The end of a single morphism is filled by the member of its kind. -/
@[simp] theorem ends_mk (j : J) (f : X ⊗ p j ⟶ Y) : ends hc (Ends.mk r j f) = F.fill (c j) f := by
  classical
  exact DFinsupp.sumAddHom_single _ _ _

/-- A morphism behind may be composed before or after all ends are filled. -/
theorem ends_comp (x : Ends r X Y) (g : Y ⟶ Z) :
    ends hc (x.comp g) = ends hc x ≫ F.functor.map g := by
  induction x using Ends.hom_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | mk j f => simp [fill_comp]

/-- A morphism in front may be composed before or after all ends are filled. -/
theorem ends_pre (f : W ⟶ X) (x : Ends r X Y) :
    ends hc (Ends.pre f x) = F.functor.map f ≫ ends hc x := by
  induction x using Ends.hom_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | mk j f => simp [fill_pre]

/-- Strands on the left may be added before or after all ends are filled. -/
theorem ends_left (x : Ends r X Y) :
    ends hc (Ends.left Z x) = F.functor.obj Z ◁ ends hc x := by
  induction x using Ends.hom_induction with
  | zero =>
    simp
    rfl
  | add x y hx hy =>
    simp [hx, hy]
    rfl
  | mk j f =>
    simp [fill_rawLeft]
    rfl

/-- Strands on the right may be added before or after all ends are filled. -/
theorem ends_right (x : Ends r X Y) :
    ends hc (Ends.right x Z) = ends hc x ▷ F.functor.obj Z := by
  induction x using Ends.hom_induction with
  | zero =>
    simp
    rfl
  | add x y hx hy =>
    simp [hx, hy]
    rfl
  | mk j f =>
    simp [fill_rawRight]
    rfl

include hc hd in
/-- If no two of the fillings go together, the composite of sums with filled ends is `0`. -/
theorem ends_comp_ends_eq_zero (h : ∀ j k, c j ⊗ₘ d k = 0) (x : Ends r X Y) (y : Ends s Y Z) :
    ends hc x ≫ ends hd y = 0 := by
  induction x using Ends.hom_induction with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | mk j f =>
    induction y using Ends.hom_induction with
    | zero => simp
    | add y y' hy hy' => rw [map_add, Preadditive.comp_add, hy, hy', add_zero]
    | mk k g =>
      rw [ends_mk, ends_mk, F.fill_comp_fill_eq_zero (h j k)]

/-- If no filling goes with an endomorphism of the unit, what has both is `0`. -/
theorem ends_comp_beside {m : 𝟙_ E'.Obj ⟶ F.functor.obj (𝟙_ E.Obj)} (h : ∀ j, c j ⊗ₘ m = 0)
    (x : Ends r X Y) (g : Y ⟶ Z) : ends hc x ≫ F.beside m g = 0 := by
  induction x using Ends.hom_induction with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | mk j f => rw [ends_mk, beside_apply, F.fill_comp_fill_eq_zero (h j)]

/-- If an endomorphism of the unit goes with no filling, what has both is `0`. -/
theorem beside_comp_ends {m : 𝟙_ E'.Obj ⟶ F.functor.obj (𝟙_ E.Obj)} (h : ∀ j, m ⊗ₘ c j = 0)
    (f : X ⟶ Y) (y : Ends r Y Z) : F.beside m f ≫ ends hc y = 0 := by
  induction y using Ends.hom_induction with
  | zero => simp
  | add y y' hy hy' => simp [hy, hy']
  | mk j g => rw [ends_mk, beside_apply, F.fill_comp_fill_eq_zero (h j)]

/-- If only fillings of one kind go together, filled ends are joined as in the pairing. -/
theorem ends_comp_ends {e : ∀ j, 𝟙_ E.Obj ⟶ p j ⊗ q j} (h : ∀ j, Open.Carries (e j) (r j) (s j))
    (m : 𝟙_ E'.Obj ⟶ F.functor.obj (𝟙_ E.Obj)) (hne : ∀ j k, j ≠ k → c j ⊗ₘ d k = 0)
    (heq : ∀ j, (λ_ (𝟙_ E'.Obj)).inv ≫ (c j ⊗ₘ d j) = m ≫ F.functor.map (e j ≫ r j ▷ q j))
    (x : Ends r X Y) (y : Ends s Y Z) :
    ends hc x ≫ ends hd y = F.beside m (Ends.pair h x y) := by
  induction x using Ends.hom_induction with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | mk j f =>
    induction y using Ends.hom_induction with
    | zero => simp
    | add y y' hy hy' => rw [map_add, Preadditive.comp_add, hy, hy', Ends.pair_add, map_add]
    | mk k g =>
      rcases eq_or_ne j k with rfl | hjk
      · rw [ends_mk, ends_mk, F.fill_comp_fill (heq j), Ends.pair_mk_self, beside_apply]
        refine (F.fill_comp_left m _ _).trans ?_
        simp [rawPair]
      · rw [ends_mk, ends_mk, F.fill_comp_fill_eq_zero (hne j k hjk), Ends.pair_mk_of_ne h hjk,
          map_zero]

end Ends

/-- **The feet of a handle** in `E'`, for the morphisms that come from `E`. -/
structure Feet where
  /-- The first foot. -/
  one (P : E.Obj) : 𝟙_ E'.Obj ⟶ F.functor.obj P
  /-- The second foot. -/
  two (P : E.Obj) : 𝟙_ E'.Obj ⟶ F.functor.obj Pᘁ
  /-- The handle, when no strand runs over it. -/
  empty : 𝟙_ E'.Obj ⟶ F.functor.obj (𝟙_ E.Obj)
  isFilling_one : F.IsFilling E.rings.ring one
  isFilling_two : F.IsFilling (fun P => E.rings.ring Pᘁ) two
  one_one (P Q : E.Obj) : one P ⊗ₘ one Q = 0
  two_two (P Q : E.Obj) : two P ⊗ₘ two Q = 0
  one_two_of_ne (P Q : E.Obj) : P ≠ Q → one P ⊗ₘ two Q = 0
  one_two (P : E.Obj) : (λ_ (𝟙_ E'.Obj)).inv ≫ (one P ⊗ₘ two P) =
    empty ≫ F.functor.map (η_ P Pᘁ ≫ E.rings.ring P ▷ Pᘁ)
  empty_one (P : E.Obj) : empty ⊗ₘ one P = 0
  empty_two (P : E.Obj) : empty ⊗ₘ two P = 0
  empty_empty : empty ⊗ₘ empty = 0

namespace Feet

variable {F} (H : F.Feet) {A B D : Footed E.rings}

/-- The image of a morphism with feet, the feet being those in `E'`. -/
def hom : (A ⟶ B) →+ (F.functor.obj A.base ⟶ F.functor.obj B.base) where
  toFun f := F.functor.map (Footed.low f) + ends H.isFilling_one (Footed.one f) +
    ends H.isFilling_two (Footed.two f) + F.beside H.empty (Footed.top f)
  map_zero' := by simp
  map_add' f g := by
    simp only [Footed.low_add, Footed.one_add, Footed.two_add, Footed.top_add, map_add,
      F.functor.map_add]
    abel

/-- The image of a morphism with feet is the sum of the images of its four parts. -/
theorem hom_apply (f : A ⟶ B) : H.hom f = F.functor.map (Footed.low f) +
    ends H.isFilling_one (Footed.one f) + ends H.isFilling_two (Footed.two f) +
      F.beside H.empty (Footed.top f) :=
  rfl

include H in
/-- The second foot and the first one together are an empty handle beside strands in a ring. -/
theorem two_one (P : E.Obj) : (λ_ (𝟙_ E'.Obj)).inv ≫ (H.two P ⊗ₘ H.one P) =
    H.empty ≫ F.functor.map ((η_ P Pᘁ ≫ (β_ P Pᘁ).hom) ≫ E.rings.ring Pᘁ ▷ P) := by
  rw [leftUnitor_inv_comp_tensorHom_symm, H.one_two, ← (E.rings.carries P).comp_braiding,
    Functor.map_comp _ _ (β_ P Pᘁ).hom, functor_map_braiding]
  exact Category.assoc _ _ _

/-- The image of a composite of morphisms with feet is the composite of the images. -/
theorem hom_comp (f : A ⟶ B) (g : B ⟶ D) : H.hom (f ≫ g) = H.hom f ≫ H.hom g := by
  have h11 := ends_comp_ends_eq_zero H.isFilling_one H.isFilling_one H.one_one (Footed.one f)
    (Footed.one g)
  have h22 := ends_comp_ends_eq_zero H.isFilling_two H.isFilling_two H.two_two (Footed.two f)
    (Footed.two g)
  have h12 := ends_comp_ends H.isFilling_one H.isFilling_two E.rings.carries H.empty H.one_two_of_ne
    H.one_two (Footed.one f) (Footed.two g)
  have h21 := ends_comp_ends H.isFilling_two H.isFilling_one (fun P => (E.rings.carries P).symm)
    H.empty (fun P Q h => tensorHom_eq_zero_symm (H.one_two_of_ne Q P h.symm)) H.two_one
    (Footed.two f) (Footed.one g)
  have h1 := ends_comp_beside H.isFilling_one (fun P => tensorHom_eq_zero_symm (H.empty_one P))
    (Footed.one f) (Footed.top g)
  have h2 := ends_comp_beside H.isFilling_two (fun P => tensorHom_eq_zero_symm (H.empty_two P))
    (Footed.two f) (Footed.top g)
  have h1' := beside_comp_ends H.isFilling_one H.empty_one (Footed.top f) (Footed.one g)
  have h2' := beside_comp_ends H.isFilling_two H.empty_two (Footed.top f) (Footed.two g)
  have h0 : F.beside H.empty (Footed.top f) ≫ F.beside H.empty (Footed.top g) = 0 :=
    F.fill_comp_fill_eq_zero H.empty_empty _ _
  rw [hom_apply, Footed.top_comp, map_add, map_add, map_add, F.comp_beside, F.beside_comp, ← h12,
    ← h21, hom_apply, hom_apply]
  simp only [Footed.low_comp, Footed.one_comp, Footed.two_comp, map_add, Preadditive.add_comp,
    Preadditive.comp_add, ends_comp, ends_pre, h11, h22, h1, h2, h1', h2', h0, Functor.map_comp]
  abel

/-- The images of morphisms with feet respect strands on the left. -/
theorem hom_whiskerLeft (f : A ⟶ B) : H.hom (D ◁ f) = F.functor.obj D.base ◁ H.hom f := by
  rw [hom_apply, hom_apply, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.whiskerLeft_add,
    ← functor_map_whiskerLeft, ← ends_left, ← ends_left, ← beside_whiskerLeft]
  rfl

/-- The images of morphisms with feet respect strands on the right. -/
theorem hom_whiskerRight (f : A ⟶ B) : H.hom (f ▷ D) = H.hom f ▷ F.functor.obj D.base := by
  rw [hom_apply, hom_apply, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.add_whiskerRight,
    ← functor_map_whiskerRight, ← ends_right, ← ends_right, ← beside_whiskerRight]
  rfl

/-- The images of morphisms with feet respect tensor products. -/
theorem hom_tensorHom {A' B' : Footed E.rings} (f : A ⟶ B) (g : A' ⟶ B') :
    H.hom (f ⊗ₘ g) = H.hom f ⊗ₘ H.hom g := by
  rw [Footed.tensorHom_eq, hom_comp, hom_whiskerLeft, hom_whiskerRight,
    MonoidalCategory.tensorHom_def]
  rfl

/-- On morphisms without feet the images are those of the given functor. -/
theorem hom_ofBase (f : A.base ⟶ B.base) :
    H.hom (Footed.ofBase f : A ⟶ B) = F.functor.map f := by
  simp [hom_apply]

/-- If the morphism is the end itself, filling it gives what fills it. -/
theorem fill_leftUnitor (c : 𝟙_ E'.Obj ⟶ F.functor.obj P) : F.fill c (λ_ P).hom = c := by
  have e : F.functor.map (λ_ P).hom = (λ_ (F.functor.obj P)).hom := F.map_of _
  exact (congrArg (KirbyPlug.fill c) e).trans (KirbyPlug.fill_leftUnitor c)

/-- The first foot goes to the first of the given feet. -/
theorem hom_firstFoot (P : E.Obj) : H.hom (Footed.firstFoot E.rings P) = H.one P := by
  refine (H.hom_apply (A := ⟨𝟙_ E.Obj⟩) (B := ⟨P⟩) _).trans ?_
  simp only [Footed.firstFoot, Footed.low_homMk, Footed.one_homMk, Footed.two_homMk,
    Footed.top_homMk, F.functor.map_zero, map_zero, ends_mk, add_zero, fill_leftUnitor]
  exact zero_add _

/-- The second foot goes to the second of the given feet. -/
theorem hom_secondFoot (P : E.Obj) : H.hom (Footed.secondFoot E.rings P) = H.two P := by
  refine (H.hom_apply (A := ⟨𝟙_ E.Obj⟩) (B := ⟨Pᘁ⟩) _).trans ?_
  simp only [Footed.secondFoot, Footed.low_homMk, Footed.one_homMk, Footed.two_homMk,
    Footed.top_homMk, F.functor.map_zero, map_zero, ends_mk, add_zero, fill_leftUnitor]
  exact zero_add _

end Feet

end Enlargement.Map

namespace Enlargement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ} (hθ : TensorCat.IsRibbon θ)
  {E : Enlargement.{w} R}

namespace Map

/-- The functor out of the category of morphisms with feet. -/
def Feet.lift {E' : Enlargement.{w'} R} {F : Map E E'} (H : F.Feet) : Map (E.footed hθ) E' where
  map {X Y} := H.hom (A := ⟨⟨X⟩⟩) (B := ⟨⟨Y⟩⟩)
  map_of _ := (H.hom_ofBase _).trans (F.functor_map_incl _)
  map_comp {X Y Z} := H.hom_comp (A := ⟨⟨X⟩⟩) (B := ⟨⟨Y⟩⟩) (D := ⟨⟨Z⟩⟩)
  map_tensor {X Y X' Y'} :=
    H.hom_tensorHom (A := ⟨⟨X⟩⟩) (B := ⟨⟨Y⟩⟩) (A' := ⟨⟨X'⟩⟩) (B' := ⟨⟨Y'⟩⟩)

/-- The composite of two functors between enlargements. -/
def comp {E : Enlargement.{w} R} {E' : Enlargement.{w'} R} {E'' : Enlargement.{w''} R}
    (F : Map E E') (G : Map E' E'') : Map E E'' where
  map := G.map.comp F.map
  map_of f := (congrArg G.map (F.map_of f)).trans (G.map_of f)
  map_comp f g := (congrArg G.map (F.map_comp f g)).trans (G.map_comp _ _)
  map_tensor f g := (congrArg G.map (F.map_tensor f g)).trans (G.map_tensor _ _)

/-- An end is filled in the same way in the enlargement and in the category of morphisms with feet.
-/
theorem fill_footed {E : Enlargement.{w} R} {P X Y : (E.footed hθ).Obj}
    (c : 𝟙_ (E.footed hθ).Obj ⟶ P) (f : X ⊗ P ⟶ Y) : KirbyPlug.fill c f =
      KirbyPlug.fill (M := Footed E.rings) (X := ⟨⟨X.base⟩⟩) (P := ⟨⟨P.base⟩⟩) (Y := ⟨⟨Y.base⟩⟩)
        c f :=
  congrArg (fun t => (ρ_ X).inv ≫ t ≫ f)
    ((id_tensorHom X c).symm.trans (id_tensorHom (⟨⟨X.base⟩⟩ : Footed E.rings) c))

/-- The feet of a handle, for morphisms that come from another enlargement. -/
def feet {E : Enlargement.{w'} R} {E' : Enlargement.{w} R} (F : Map E E') :
    (F.comp (toFooted hθ E')).Feet where
  one P := Footed.firstFoot E'.rings (F.functor.obj P)
  two P := Footed.secondFoot E'.rings (F.functor.obj P)
  empty := Footed.emptyHandle E'.rings
  isFilling_one P X Y f h := by
    have e : F.functor.obj X ◁ E'.rings.ring (F.functor.obj P) ≫ F.functor.map f = 0 := by
      have h' := congrArg F.functor.map h
      rw [Functor.map_comp, functor_map_whiskerLeft, functor_map_ring, Functor.map_zero] at h'
      exact h'
    exact (fill_footed hθ _ _).trans (Footed.fill_firstFoot_eq_zero (R := E'.rings)
      (X := ⟨F.functor.obj X⟩) (Y := ⟨F.functor.obj Y⟩) (P := F.functor.obj P) e)
  isFilling_two P X Y f h := by
    have e : F.functor.obj X ◁ E'.rings.ring (F.functor.obj P)ᘁ ≫ F.functor.map f = 0 := by
      have h' := congrArg F.functor.map h
      rw [Functor.map_comp, functor_map_whiskerLeft, functor_map_ring, Functor.map_zero] at h'
      exact h'
    exact (fill_footed hθ _ _).trans (Footed.fill_secondFoot_eq_zero (R := E'.rings)
      (X := ⟨F.functor.obj X⟩) (Y := ⟨F.functor.obj Y⟩) (P := F.functor.obj P) e)
  one_one P Q := Footed.firstFoot_tensorHom_firstFoot _ _
  two_two P Q := Footed.secondFoot_tensorHom_secondFoot _ _
  one_two_of_ne P Q h := Footed.firstFoot_tensorHom_secondFoot_of_ne fun e =>
    h (Obj.ext (congrArg (fun X : E'.Obj => X.base) e :))
  one_two P := by
    refine (Footed.leftUnitor_inv_comp_firstFoot_tensorHom_secondFoot (F.functor.obj P)).trans ?_
    have e : F.functor.map (η_ P Pᘁ ≫ E.rings.ring P ▷ Pᘁ) =
        η_ (F.functor.obj P) (F.functor.obj P)ᘁ ≫
          E'.rings.ring (F.functor.obj P) ▷ (F.functor.obj P)ᘁ := by
      rw [Functor.map_comp, functor_map_whiskerRight, functor_map_ring, functor_map_coevaluation]
      rfl
    rw [← e]
    rfl
  empty_one P := Footed.emptyHandle_tensorHom_firstFoot _
  empty_two P := Footed.emptyHandle_tensorHom_secondFoot _
  empty_empty := Footed.emptyHandle_tensorHom_emptyHandle

end Map

end Enlargement

end FurtherNotions.KirbyPlug

end
