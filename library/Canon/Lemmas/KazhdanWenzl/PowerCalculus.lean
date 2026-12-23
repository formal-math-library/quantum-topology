import Canon.Lemmas.KazhdanWenzl.TensorPower
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Juxtaposition of morphisms between left-normed tensor powers

The left-normed tensor powers `lpow X m` of an object `X` of a monoidal category are not closed
under the tensor product on the nose, only up to the canonical isomorphisms
`lpowAdd X a b : lpow X a ⊗ lpow X b ≅ lpow X (a + b)`. Conjugating the tensor product of two
morphisms between tensor powers with these isomorphisms gives their juxtaposition,
`juxt f g : lpow X (a + b) ⟶ lpow X (a' + b')`.

* `KazhdanWenzl.lpowAdd`: the canonical isomorphism, by recursion on the second exponent.
* `KazhdanWenzl.juxt`: juxtaposition; `juxt_comp`, `juxt_id`: it is functorial.
* `KazhdanWenzl.juxt_whiskerRight`: `juxt f (g ▷ X) = juxt f g ▷ X`.
* `KazhdanWenzl.juxt_id_lastTwo`: an endomorphism of `X ⊗ X` on the last two factors of
  `lpow X (b + 2)`, juxtaposed with an identity on the left, is that endomorphism on the last
  two factors of `lpow X (a + b + 2)`.
* `KazhdanWenzl.lpowSucc'`, `KazhdanWenzl.shiftL`: the canonical isomorphism
  `X ⊗ lpow X m ≅ lpow X (m + 1)`, inverse to `lpowSuccIso X m` (`lpowSucc'_eq_symm`), and the
  transport of `X ◁ g` along it (`shiftL_eq`).
* `KazhdanWenzl.insL`, `KazhdanWenzl.delL`: a morphism from or to the unit object, tensored
  with the identity of a tensor power on the right.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The canonical isomorphism `lpow X a ⊗ lpow X b ≅ lpow X (a + b)`, by recursion on `b`: the
right unitor for `b = 0`, and for `b + 1` the associator followed by the isomorphism for `b`
tensored with `X`. -/
def lpowAdd (X : C) (a : ℕ) : ∀ b : ℕ, lpow X a ⊗ lpow X b ≅ lpow X (a + b)
  | 0 => ρ_ (lpow X a)
  | b + 1 => (α_ (lpow X a) (lpow X b) X).symm ≪≫ whiskerRightIso (lpowAdd X a b) X

/-- The canonical isomorphism for the exponent `0` is the right unitor. -/
@[simp]
theorem lpowAdd_zero (X : C) (a : ℕ) : lpowAdd X a 0 = ρ_ (lpow X a) :=
  rfl

/-- The canonical isomorphism for the exponent `b + 1`. -/
theorem lpowAdd_succ (X : C) (a b : ℕ) :
    lpowAdd X a (b + 1) =
      (α_ (lpow X a) (lpow X b) X).symm ≪≫ whiskerRightIso (lpowAdd X a b) X :=
  rfl

/-- The juxtaposition of two morphisms between tensor powers: their tensor product, carried
to the tensor powers by the canonical isomorphisms. -/
def juxt {X : C} {a a' b b' : ℕ} (f : lpow X a ⟶ lpow X a') (g : lpow X b ⟶ lpow X b') :
    lpow X (a + b) ⟶ lpow X (a' + b') :=
  (lpowAdd X a b).inv ≫ (f ⊗ₘ g) ≫ (lpowAdd X a' b').hom

/-- Juxtaposition of identities is the identity. -/
@[simp]
theorem juxt_id (X : C) (a b : ℕ) : juxt (𝟙 (lpow X a)) (𝟙 (lpow X b)) = 𝟙 (lpow X (a + b)) := by
  simp [juxt]

/-- Juxtaposition respects composition. -/
theorem juxt_comp {X : C} {a a' a'' b b' b'' : ℕ} (f : lpow X a ⟶ lpow X a')
    (f' : lpow X a' ⟶ lpow X a'') (g : lpow X b ⟶ lpow X b') (g' : lpow X b' ⟶ lpow X b'') :
    juxt (f ≫ f') (g ≫ g') = juxt f g ≫ juxt f' g' := by
  simp [juxt]

/-- Juxtaposition with the identity of the unit object on the right does nothing. -/
@[simp]
theorem juxt_id_unit {X : C} {a a' : ℕ} (f : lpow X a ⟶ lpow X a') :
    juxt f (𝟙 (lpow X 0)) = f := by
  simp [juxt]

/-- Conjugating `f ⊗ₘ g ▷ Z` with associators gives `(f ⊗ₘ g) ▷ Z`. -/
theorem associator_conj_tensorHom_whiskerRight {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B')
    (Z : C) :
    (α_ A B Z).hom ≫ (f ⊗ₘ g ▷ Z) ≫ (α_ A' B' Z).inv = (f ⊗ₘ g) ▷ Z := by
  rw [← tensorHom_id g, ← associator_naturality_assoc, Iso.hom_inv_id, Category.comp_id,
    tensorHom_id]

/-- Juxtaposition with `g ▷ X` is juxtaposition with `g`, tensored with `X`. -/
theorem juxt_whiskerRight {X : C} {a a' b b' : ℕ} (f : lpow X a ⟶ lpow X a')
    (g : lpow X b ⟶ lpow X b') :
    juxt (b := b + 1) (b' := b' + 1) f (g ▷ X) = juxt f g ▷ X := by
  simp only [juxt, lpowAdd_succ, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, comp_whiskerRight]
  rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc ((α_ _ _ _).hom ≫ _),
    Category.assoc (α_ _ _ _).hom, associator_conj_tensorHom_whiskerRight]

/-- Juxtaposition of `f` with the identity of `lpow X (b + 1)` is juxtaposition with the
identity of `lpow X b`, tensored with `X`. -/
theorem juxt_id_succ {X : C} {a a' : ℕ} (f : lpow X a ⟶ lpow X a') (b : ℕ) :
    juxt f (𝟙 (lpow X (b + 1))) = juxt f (𝟙 (lpow X b)) ▷ X := by
  rw [← juxt_whiskerRight, id_whiskerRight]

/-- Juxtaposition of `f` with the identity of `X = lpow X 1` is `f ▷ X`. -/
theorem juxt_id_one {X : C} {a a' : ℕ} (f : lpow X a ⟶ lpow X a') :
    juxt f (𝟙 (lpow X 1)) = f ▷ X := by
  rw [juxt_id_succ, juxt_id_unit]

/-- The associator conjugates `lastTwo e (A ⊗ B)` into `A ◁ lastTwo e B`. -/
theorem lastTwo_tensor {X : C} (e : X ⊗ X ⟶ X ⊗ X) (A B : C) :
    lastTwo e (A ⊗ B) =
      (α_ A B X).hom ▷ X ≫ (α_ A (B ⊗ X) X).hom ≫ A ◁ lastTwo e B ≫
        (α_ A (B ⊗ X) X).inv ≫ (α_ A B X).inv ▷ X := by
  simp only [lastTwo, whiskerLeft_comp, Category.assoc]
  monoidal

/-- Transport of `A ◁ lastTwo e B` along an isomorphism `A ⊗ B ≅ Y`, tensored twice with
`X`: it is `lastTwo e Y`. -/
theorem lastTwo_conj_iso {X : C} (e : X ⊗ X ⟶ X ⊗ X) {A B Y : C} (L : A ⊗ B ≅ Y) :
    L.inv ▷ X ▷ X ≫ (α_ A B X).hom ▷ X ≫ (α_ A (B ⊗ X) X).hom ≫ A ◁ lastTwo e B ≫
        (α_ A (B ⊗ X) X).inv ≫ (α_ A B X).inv ▷ X ≫ L.hom ▷ X ▷ X =
      lastTwo e Y :=
  calc L.inv ▷ X ▷ X ≫ (α_ A B X).hom ▷ X ≫ (α_ A (B ⊗ X) X).hom ≫ A ◁ lastTwo e B ≫
        (α_ A (B ⊗ X) X).inv ≫ (α_ A B X).inv ▷ X ≫ L.hom ▷ X ▷ X
      = L.inv ▷ X ▷ X ≫ lastTwo e (A ⊗ B) ≫ L.hom ▷ X ▷ X := by
        rw [lastTwo_tensor]
        simp only [Category.assoc]
    _ = L.inv ▷ X ▷ X ≫ L.hom ▷ X ▷ X ≫ lastTwo e Y := by rw [← lastTwo_comm]
    _ = lastTwo e Y := by
        rw [← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, L.inv_hom_id,
          id_whiskerRight, id_whiskerRight, Category.id_comp]

/-- An endomorphism of `X ⊗ X` on the last two factors of `lpow X (b + 2)`, juxtaposed with
the identity of `lpow X a` on the left, is that endomorphism on the last two factors of
`lpow X (a + b + 2)`. -/
theorem juxt_id_lastTwo {X : C} (e : X ⊗ X ⟶ X ⊗ X) (a b : ℕ) :
    juxt (b := b + 1 + 1) (b' := b + 1 + 1) (𝟙 (lpow X a)) (lastTwo e (lpow X b)) =
      lastTwo e (lpow X (a + b)) := by
  simp only [juxt, lpowAdd_succ, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, comp_whiskerRight,
    id_tensorHom]
  exact lastTwo_conj_iso e (lpowAdd X a b)

/-- Juxtaposition is the composite of juxtapositions with identities, in one order. -/
theorem juxt_eq_comp {X : C} {a a' b b' : ℕ} (f : lpow X a ⟶ lpow X a')
    (g : lpow X b ⟶ lpow X b') :
    juxt f g = juxt f (𝟙 (lpow X b)) ≫ juxt (𝟙 (lpow X a')) g := by
  rw [← juxt_comp, Category.comp_id, Category.id_comp]

/-- The canonical isomorphism `X ⊗ lpow X m ≅ lpow X (m + 1)`, by recursion on `m`: the unitors
for `m = 0`, and for `m + 1` the associator followed by the isomorphism for `m` tensored with
`X`. -/
def lpowSucc' (X : C) : ∀ m : ℕ, X ⊗ lpow X m ≅ lpow X (m + 1)
  | 0 => ρ_ X ≪≫ (λ_ X).symm
  | m + 1 => (α_ X (lpow X m) X).symm ≪≫ whiskerRightIso (lpowSucc' X m) X

/-- The canonical isomorphism `X ⊗ lpow X (m + 1) ≅ lpow X (m + 2)`. -/
theorem lpowSucc'_succ (X : C) (m : ℕ) :
    lpowSucc' X (m + 1) = (α_ X (lpow X m) X).symm ≪≫ whiskerRightIso (lpowSucc' X m) X :=
  rfl

/-- The morphism `X ◁ g` carried to the tensor powers: `g` with one more factor `X` on the
left. -/
def shiftL {X : C} {b b' : ℕ} (g : lpow X b ⟶ lpow X b') : lpow X (b + 1) ⟶ lpow X (b' + 1) :=
  (lpowSucc' X b).inv ≫ X ◁ g ≫ (lpowSucc' X b').hom

/-- The isomorphism `lpowSucc' X m` is the inverse of `lpowSuccIso X m`. -/
theorem lpowSucc'_eq_symm (X : C) (m : ℕ) : lpowSucc' X m = (lpowSuccIso X m).symm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [lpowSucc'_succ, lpowSuccIso_succ, ih]
    rfl

/-- Adding a factor on the left, through the isomorphisms `lpowSuccIso`. -/
theorem shiftL_eq {X : C} {b b' : ℕ} (g : lpow X b ⟶ lpow X b') :
    shiftL g = (lpowSuccIso X b).hom ≫ X ◁ g ≫ (lpowSuccIso X b').inv := by
  rw [shiftL, lpowSucc'_eq_symm, lpowSucc'_eq_symm]
  rfl

/-- Adding a factor on the left sends identities to identities. -/
@[simp]
theorem shiftL_id (X : C) (b : ℕ) : shiftL (𝟙 (lpow X b)) = 𝟙 (lpow X (b + 1)) := by
  simp [shiftL]

/-- Adding a factor on the left respects composition. -/
theorem shiftL_comp {X : C} {b b' b'' : ℕ} (g : lpow X b ⟶ lpow X b')
    (g' : lpow X b' ⟶ lpow X b'') : shiftL (g ≫ g') = shiftL g ≫ shiftL g' := by
  simp [shiftL]

/-- Adding a factor on the left commutes with adding a factor on the right. -/
theorem shiftL_whiskerRight {X : C} {b b' : ℕ} (g : lpow X b ⟶ lpow X b') :
    shiftL (b := b + 1) (b' := b' + 1) (g ▷ X) = shiftL g ▷ X := by
  simp only [shiftL, lpowSucc'_succ, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, comp_whiskerRight]
  rw [associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc]

/-- An endomorphism of `X ⊗ X` on the last two factors, with one more factor on the left, is
that endomorphism on the last two factors. -/
theorem shiftL_lastTwo {X : C} (e : X ⊗ X ⟶ X ⊗ X) (b : ℕ) :
    shiftL (b := b + 1 + 1) (b' := b + 1 + 1) (lastTwo e (lpow X b)) =
      lastTwo e (lpow X (b + 1)) := by
  simp only [shiftL, lpowSucc'_succ, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, comp_whiskerRight]
  exact lastTwo_conj_iso e (lpowSucc' X b)

/-- A morphism `g : 𝟙_ C ⟶ lpow X j` inserted to the left of `lpow X m`: the morphism
`g ⊗ 𝟙` from `lpow X m ≅ 𝟙_ C ⊗ lpow X m` to `lpow X j ⊗ lpow X m ≅ lpow X (j + m)`. -/
def insL {X : C} {j : ℕ} (g : 𝟙_ C ⟶ lpow X j) (m : ℕ) : lpow X m ⟶ lpow X (j + m) :=
  (λ_ (lpow X m)).inv ≫ g ▷ lpow X m ≫ (lpowAdd X j m).hom

/-- A morphism `g : lpow X j ⟶ 𝟙_ C` applied to the first `j` factors of `lpow X (j + m)`:
the morphism `g ⊗ 𝟙` from `lpow X (j + m) ≅ lpow X j ⊗ lpow X m` to
`𝟙_ C ⊗ lpow X m ≅ lpow X m`. -/
def delL {X : C} {j : ℕ} (g : lpow X j ⟶ 𝟙_ C) (m : ℕ) : lpow X (j + m) ⟶ lpow X m :=
  (lpowAdd X j m).inv ≫ g ▷ lpow X m ≫ (λ_ (lpow X m)).hom

/-- Inserting to the left of the unit object does nothing. -/
@[simp]
theorem insL_zero {X : C} {j : ℕ} (g : 𝟙_ C ⟶ lpow X j) : insL g 0 = g := by
  change (λ_ (𝟙_ C)).inv ≫ g ▷ 𝟙_ C ≫ (ρ_ (lpow X j)).hom = g
  rw [rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- Applying to all factors does nothing more. -/
@[simp]
theorem delL_zero {X : C} {j : ℕ} (g : lpow X j ⟶ 𝟙_ C) : delL g 0 = g := by
  change (ρ_ (lpow X j)).inv ≫ g ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = g
  rw [unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Inserting to the left of `lpow X (m + 1)` is inserting to the left of `lpow X m`, tensored
with `X`. -/
theorem insL_succ {X : C} {j : ℕ} (g : 𝟙_ C ⟶ lpow X j) (m : ℕ) :
    insL g (m + 1) = insL g m ▷ X := by
  change (λ_ (lpow X m ⊗ X)).inv ≫ g ▷ (lpow X m ⊗ X) ≫
      ((α_ (lpow X j) (lpow X m) X).symm ≪≫ whiskerRightIso (lpowAdd X j m) X).hom =
    ((λ_ (lpow X m)).inv ≫ g ▷ lpow X m ≫ (lpowAdd X j m).hom) ▷ X
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight]
  rw [associator_inv_naturality_left_assoc, leftUnitor_inv_whiskerRight, Category.assoc]

/-- Applying to the first factors of `lpow X (j + m + 1)` is applying to the first factors of
`lpow X (j + m)`, tensored with `X`. -/
theorem delL_succ {X : C} {j : ℕ} (g : lpow X j ⟶ 𝟙_ C) (m : ℕ) :
    delL g (m + 1) = delL g m ▷ X := by
  change ((α_ (lpow X j) (lpow X m) X).symm ≪≫ whiskerRightIso (lpowAdd X j m) X).inv ≫
      g ▷ (lpow X m ⊗ X) ≫ (λ_ (lpow X m ⊗ X)).hom =
    ((lpowAdd X j m).inv ≫ g ▷ lpow X m ≫ (λ_ (lpow X m)).hom) ▷ X
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, comp_whiskerRight,
    Category.assoc]
  rw [← associator_naturality_left_assoc, leftUnitor_whiskerRight]

/-- Inserting `g` and then applying `g'` is the identity when `g ≫ g' = 𝟙`. -/
@[reassoc]
theorem insL_comp_delL {X : C} {j : ℕ} (g : 𝟙_ C ⟶ lpow X j) (g' : lpow X j ⟶ 𝟙_ C)
    (h : g ≫ g' = 𝟙 (𝟙_ C)) (m : ℕ) : insL g m ≫ delL g' m = 𝟙 (lpow X m) := by
  simp only [insL, delL, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- Applying `g'`, then a morphism `f` of the remaining factors, then inserting `g`, is the
juxtaposition of `g' ≫ g` and `f`. -/
theorem delL_comp_insL {X : C} {j j' m m' : ℕ} (g' : lpow X j ⟶ 𝟙_ C) (f : lpow X m ⟶ lpow X m')
    (g : 𝟙_ C ⟶ lpow X j') : delL g' m ≫ f ≫ insL g m' = juxt (g' ≫ g) f := by
  simp only [insL, delL, juxt, Category.assoc]
  rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc]

/-- A morphism of the remaining factors commutes with inserting: naturality of `insL`. -/
theorem comp_insL {X : C} {j m m' : ℕ} (f : lpow X m ⟶ lpow X m') (g : 𝟙_ C ⟶ lpow X j) :
    f ≫ insL g m' = insL g m ≫ juxt (𝟙 (lpow X j)) f := by
  simp only [insL, juxt, Category.assoc, Iso.hom_inv_id_assoc, id_tensorHom]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- Juxtaposition is additive in the first morphism. -/
theorem juxt_add_left {X : C} {a a' b b' : ℕ} (f f' : lpow X a ⟶ lpow X a')
    (g : lpow X b ⟶ lpow X b') : juxt (f + f') g = juxt f g + juxt f' g := by
  simp [juxt, MonoidalPreadditive.add_tensor]

/-- Juxtaposition is additive in the second morphism. -/
theorem juxt_add_right {X : C} {a a' b b' : ℕ} (f : lpow X a ⟶ lpow X a')
    (g g' : lpow X b ⟶ lpow X b') : juxt f (g + g') = juxt f g + juxt f g' := by
  simp [juxt, MonoidalPreadditive.tensor_add]

/-- Juxtaposition with zero on the left is zero. -/
@[simp]
theorem juxt_zero_left {X : C} {a a' b b' : ℕ} (g : lpow X b ⟶ lpow X b') :
    juxt (0 : lpow X a ⟶ lpow X a') g = 0 := by
  simp [juxt, MonoidalPreadditive.zero_tensor]

/-- Juxtaposition with zero on the right is zero. -/
@[simp]
theorem juxt_zero_right {X : C} {a a' b b' : ℕ} (f : lpow X a ⟶ lpow X a') :
    juxt f (0 : lpow X b ⟶ lpow X b') = 0 := by
  simp [juxt, MonoidalPreadditive.tensor_zero]

/-- Adding a factor on the left is additive. -/
theorem shiftL_add {X : C} {b b' : ℕ} (g g' : lpow X b ⟶ lpow X b') :
    shiftL (g + g') = shiftL g + shiftL g' := by
  simp [shiftL, MonoidalPreadditive.whiskerLeft_add]

/-- Adding a factor on the left sends zero to zero. -/
@[simp]
theorem shiftL_zero {X : C} {b b' : ℕ} : shiftL (0 : lpow X b ⟶ lpow X b') = 0 := by
  simp [shiftL, MonoidalPreadditive.whiskerLeft_zero]

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- Juxtaposition is homogeneous in the first morphism. -/
theorem juxt_smul_left {X : C} {a a' b b' : ℕ} (c : k) (f : lpow X a ⟶ lpow X a')
    (g : lpow X b ⟶ lpow X b') : juxt (c • f) g = c • juxt f g := by
  simp [juxt, tensorHom_def, MonoidalLinear.smul_whiskerRight]

/-- Juxtaposition is homogeneous in the second morphism. -/
theorem juxt_smul_right {X : C} {a a' b b' : ℕ} (c : k) (f : lpow X a ⟶ lpow X a')
    (g : lpow X b ⟶ lpow X b') : juxt f (c • g) = c • juxt f g := by
  simp [juxt, tensorHom_def, MonoidalLinear.whiskerLeft_smul]

/-- Adding a factor on the left is homogeneous. -/
theorem shiftL_smul {X : C} {b b' : ℕ} (c : k) (g : lpow X b ⟶ lpow X b') :
    shiftL (c • g) = c • shiftL g := by
  simp [shiftL, MonoidalLinear.whiskerLeft_smul]

/-- Juxtaposition with the identity of `lpow X a` on the left, as an algebra homomorphism
`End (lpow X b) → End (lpow X (a + b))`. -/
def juxtLeftAlgHom (X : C) (a b : ℕ) : End (lpow X b) →ₐ[k] End (lpow X (a + b)) where
  toFun g := juxt (𝟙 (lpow X a)) g
  map_one' := juxt_id X a b
  map_mul' g g' := by
    change juxt (𝟙 (lpow X a)) (g' ≫ g) = juxt (𝟙 (lpow X a)) g' ≫ juxt (𝟙 (lpow X a)) g
    rw [← juxt_comp, Category.comp_id]
  map_zero' := juxt_zero_right _
  map_add' g g' := juxt_add_right _ _ _
  commutes' r := by
    change juxt (𝟙 (lpow X a)) (r • 𝟙 (lpow X b)) = r • 𝟙 (lpow X (a + b))
    rw [juxt_smul_right, juxt_id]

/-- The value of `juxtLeftAlgHom`. -/
@[simp]
theorem juxtLeftAlgHom_apply (X : C) (a b : ℕ) (g : End (lpow X b)) :
    juxtLeftAlgHom k X a b g = juxt (𝟙 (lpow X a)) g :=
  rfl

/-- Juxtaposition with the identity of `lpow X b` on the right, as an algebra homomorphism
`End (lpow X a) → End (lpow X (a + b))`. -/
def juxtRightAlgHom (X : C) (a b : ℕ) : End (lpow X a) →ₐ[k] End (lpow X (a + b)) where
  toFun f := juxt f (𝟙 (lpow X b))
  map_one' := juxt_id X a b
  map_mul' f f' := by
    change juxt (f' ≫ f) (𝟙 (lpow X b)) = juxt f' (𝟙 (lpow X b)) ≫ juxt f (𝟙 (lpow X b))
    rw [← juxt_comp, Category.comp_id]
  map_zero' := juxt_zero_left _
  map_add' f f' := juxt_add_left _ _ _
  commutes' r := by
    change juxt (r • 𝟙 (lpow X a)) (𝟙 (lpow X b)) = r • 𝟙 (lpow X (a + b))
    rw [juxt_smul_left, juxt_id]

/-- The value of `juxtRightAlgHom`. -/
@[simp]
theorem juxtRightAlgHom_apply (X : C) (a b : ℕ) (f : End (lpow X a)) :
    juxtRightAlgHom k X a b f = juxt f (𝟙 (lpow X b)) :=
  rfl

/-- Adding a factor on the left, as an algebra homomorphism
`End (lpow X b) → End (lpow X (b + 1))`. -/
def shiftLAlgHom (X : C) (b : ℕ) : End (lpow X b) →ₐ[k] End (lpow X (b + 1)) where
  toFun g := shiftL g
  map_one' := shiftL_id X b
  map_mul' g g' := shiftL_comp g' g
  map_zero' := shiftL_zero
  map_add' g g' := shiftL_add g g'
  commutes' r := by
    change shiftL (r • 𝟙 (lpow X b)) = r • 𝟙 (lpow X (b + 1))
    rw [shiftL_smul, shiftL_id]

/-- The value of `shiftLAlgHom`. -/
@[simp]
theorem shiftLAlgHom_apply (X : C) (b : ℕ) (g : End (lpow X b)) :
    shiftLAlgHom k X b g = shiftL g :=
  rfl

end Preadditive

end KazhdanWenzl
