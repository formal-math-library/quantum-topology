/-
The linear monoidal category of a system of spaces of arrays.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.WordArray
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The category of a system of arrays

A system of arrays (`KazhdanWenzl.WordSystem`) gives for all degrees `m`, `n` a subspace of the
arrays supported on words of lengths `m` and `n`, containing the identities and closed under
composition and juxtaposition. Its category `S.Cat` has one object for each degree; it is a
strict linear monoidal category, the tensor product of objects being addition of degrees.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory WordArray

universe u w

/-- A system of spaces of arrays, closed under identities, composition and juxtaposition. -/
structure WordSystem (k : Type u) [CommRing k] (ι : Type w) [Fintype ι] [DecidableEq ι] where
  /-- The morphisms of degrees `m`, `n`. -/
  hom : ℕ → ℕ → Submodule k (Arr k ι)
  hom_le : ∀ m n, hom m n ≤ space k ι m n
  one_mem : ∀ n, one k ι n ∈ hom n n
  comp_mem : ∀ {m n p : ℕ} {f g : Arr k ι}, f ∈ hom m n → g ∈ hom n p → comp n f g ∈ hom m p
  kron_mem : ∀ {m n p q : ℕ} {f g : Arr k ι}, f ∈ hom m n → g ∈ hom p q →
    kron m n f g ∈ hom (m + p) (n + q)

namespace WordSystem

variable {k : Type u} [CommRing k] {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- The objects of the category of a system of arrays: one for each degree. -/
structure Cat (S : WordSystem k ι) where
  /-- The degree. -/
  as : ℕ

variable {S : WordSystem k ι}

instance : CategoryStruct.{max u w} S.Cat where
  Hom X Y := S.hom X.as Y.as
  id X := ⟨one k ι X.as, S.one_mem X.as⟩
  comp {_ Y _} f g := ⟨comp Y.as f.1 g.1, S.comp_mem f.2 g.2⟩

/-- Morphisms are equal when their arrays are. -/
theorem hom_ext {X Y : S.Cat} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The array of a morphism is supported on words of the two lengths. -/
theorem val_mem_space {X Y : S.Cat} (f : X ⟶ Y) : f.1 ∈ space k ι X.as Y.as :=
  S.hom_le _ _ f.2

/-- The array of an identity morphism is the identity array. -/
@[simp] theorem id_val (X : S.Cat) : (𝟙 X : X ⟶ X).1 = one k ι X.as := rfl

/-- The array of a composite is the composite of the arrays. -/
@[simp] theorem comp_val {X Y Z : S.Cat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = comp Y.as f.1 g.1 := rfl

instance : Category.{max u w} S.Cat where
  id_comp f := hom_ext (one_comp (val_mem_space f))
  comp_id f := hom_ext (comp_one (val_mem_space f))
  assoc _ _ _ := hom_ext (comp_assoc _ _ _ _ _)

/-- A morphism of given degrees from an element of the system. -/
def homMk {X Y : S.Cat} (x : Arr k ι) (hx : x ∈ S.hom X.as Y.as) : X ⟶ Y :=
  ⟨x, hx⟩

/-- The array of `homMk x` is `x`. -/
@[simp] theorem homMk_val {X Y : S.Cat} (x : Arr k ι) (hx : x ∈ S.hom X.as Y.as) :
    (homMk x hx : X ⟶ Y).1 = x := rfl

/-- The isomorphism, with value the identity array, between two objects of the same degree. -/
def isoOfEq {X Y : S.Cat} (h : X.as = Y.as) : X ≅ Y where
  hom := ⟨one k ι X.as, h ▸ S.one_mem X.as⟩
  inv := ⟨one k ι X.as, h ▸ S.one_mem X.as⟩
  hom_inv_id := hom_ext (by
    simp only [comp_val, id_val, ← h]
    exact one_comp (WordArray.one_mem _))
  inv_hom_id := hom_ext (by
    simp only [comp_val, id_val, ← h]
    exact one_comp (WordArray.one_mem _))

/-- An isomorphism of equal degrees has the identity array. -/
@[simp] theorem isoOfEq_hom_val {X Y : S.Cat} (h : X.as = Y.as) :
    (isoOfEq h).hom.1 = one k ι X.as := rfl

/-- Its inverse has the identity array too. -/
@[simp] theorem isoOfEq_inv_val {X Y : S.Cat} (h : X.as = Y.as) :
    (isoOfEq h).inv.1 = one k ι X.as := rfl

instance : Preadditive S.Cat where
  homGroup X Y := inferInstanceAs (AddCommGroup (S.hom X.as Y.as))
  add_comp _ _ _ f f' g := hom_ext (add_comp _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := hom_ext (comp_add _ f.1 g.1 g'.1)

/-- The array of a sum is the sum. -/
@[simp] theorem add_val {X Y : S.Cat} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

/-- The array of a difference is the difference. -/
@[simp] theorem sub_val {X Y : S.Cat} (f g : X ⟶ Y) : (f - g).1 = f.1 - g.1 := rfl

/-- The array of zero is zero. -/
@[simp] theorem zero_val {X Y : S.Cat} : (0 : X ⟶ Y).1 = 0 := rfl

instance : Linear k S.Cat where
  homModule X Y := inferInstanceAs (Module k (S.hom X.as Y.as))
  smul_comp _ _ _ r f g := hom_ext (smul_comp _ r f.1 g.1)
  comp_smul _ _ _ f r g := hom_ext (comp_smul _ r f.1 g.1)

/-- The array of a scalar multiple is the multiple. -/
@[simp] theorem smul_val {X Y : S.Cat} (r : k) (f : X ⟶ Y) : (r • f).1 = r • f.1 := rfl

variable (S) in
/-- The morphisms between two objects, as a linear subspace of the arrays. -/
def valHom (X Y : S.Cat) : (X ⟶ Y) →ₗ[k] Arr k ι :=
  (S.hom X.as Y.as).subtype

/-- Taking arrays is injective on morphisms. -/
theorem valHom_injective (X Y : S.Cat) : Function.Injective (valHom S X Y) :=
  Subtype.val_injective

instance : MonoidalCategoryStruct S.Cat where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X {_ _} f := ⟨kron X.as X.as (one k ι X.as) f.1,
    S.kron_mem (S.one_mem X.as) f.2⟩
  whiskerRight {X₁ X₂} f Y := ⟨kron X₁.as X₂.as f.1 (one k ι Y.as),
    S.kron_mem f.2 (S.one_mem Y.as)⟩
  tensorHom {X₁ Y₁ _ _} f g := ⟨kron X₁.as Y₁.as f.1 g.1, S.kron_mem f.2 g.2⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (Nat.add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (Nat.zero_add X.as)
  rightUnitor X := isoOfEq (Nat.add_zero X.as)

/-- The degree of a tensor product is the sum. -/
@[simp] theorem tensorObj_as (X Y : S.Cat) : (X ⊗ Y).as = X.as + Y.as := rfl

/-- The unit object has degree zero. -/
@[simp] theorem tensorUnit_as : (𝟙_ S.Cat).as = 0 := rfl

/-- Whiskering on the left juxtaposes an identity array. -/
@[simp] theorem whiskerLeft_val (X : S.Cat) {Y₁ Y₂ : S.Cat} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).1 = kron X.as X.as (one k ι X.as) f.1 := rfl

/-- Whiskering on the right juxtaposes an identity array. -/
@[simp] theorem whiskerRight_val {X₁ X₂ : S.Cat} (f : X₁ ⟶ X₂) (Y : S.Cat) :
    (f ▷ Y).1 = kron X₁.as X₂.as f.1 (one k ι Y.as) := rfl

/-- A tensor product of morphisms juxtaposes the arrays. -/
@[simp] theorem tensorHom_val {X₁ Y₁ X₂ Y₂ : S.Cat} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).1 = kron X₁.as Y₁.as f.1 g.1 := rfl

/-- The associator has the identity array. -/
theorem associator_hom_val (X Y Z : S.Cat) :
    (α_ X Y Z).hom.1 = one k ι (X.as + Y.as + Z.as) := rfl

/-- The inverse associator has the identity array. -/
theorem associator_inv_val (X Y Z : S.Cat) :
    (α_ X Y Z).inv.1 = one k ι (X.as + Y.as + Z.as) := rfl

/-- The left unitor has the identity array. -/
theorem leftUnitor_hom_val (X : S.Cat) : (λ_ X).hom.1 = one k ι (0 + X.as) := rfl

/-- The right unitor has the identity array. -/
theorem rightUnitor_hom_val (X : S.Cat) : (ρ_ X).hom.1 = one k ι (X.as + 0) := rfl

instance : MonoidalCategory S.Cat where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := hom_ext (by
    simp only [tensorHom_val, comp_val, whiskerRight_val, whiskerLeft_val, tensorObj_as]
    rw [comp_kron, comp_one (val_mem_space f), one_comp (val_mem_space g)])
  id_tensorHom_id X Y := hom_ext (by simp [kron_one_one])
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (by simp [comp_kron])
  whiskerLeft_id X Y := hom_ext (by simp [kron_one_one])
  id_whiskerRight X Y := hom_ext (by simp [kron_one_one])
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := hom_ext (by
    simp only [comp_val, tensorHom_val, associator_hom_val, tensorObj_as]
    rw [kron_assoc]
    have h := S.hom_le _ _
      (S.kron_mem f₁.2 (S.kron_mem f₂.2 f₃.2))
    simp only [Nat.add_assoc]
    rw [comp_one h, one_comp h])
  leftUnitor_naturality {X Y} f := hom_ext (by
    simp only [comp_val, whiskerLeft_val, leftUnitor_hom_val, tensorObj_as, tensorUnit_as,
      one_zero_kron, Nat.zero_add]
    rw [comp_one (val_mem_space f), one_comp (val_mem_space f)])
  rightUnitor_naturality {X Y} f := hom_ext (by
    simp only [comp_val, whiskerRight_val, rightUnitor_hom_val, tensorObj_as, tensorUnit_as,
      kron_one_zero (val_mem_space f), Nat.add_zero]
    rw [comp_one (val_mem_space f), one_comp (val_mem_space f)])
  pentagon W X Y Z := hom_ext (by
    simp only [comp_val, whiskerRight_val, whiskerLeft_val, associator_hom_val, tensorObj_as,
      kron_one_one, Nat.add_assoc, one_comp (WordArray.one_mem _)])
  triangle X Y := hom_ext (by
    simp only [comp_val, whiskerRight_val, whiskerLeft_val, associator_hom_val,
      rightUnitor_hom_val, leftUnitor_hom_val, tensorObj_as, tensorUnit_as,
      kron_one_one, Nat.add_zero, Nat.zero_add, one_comp (WordArray.one_mem _)])

instance : MonoidalPreadditive S.Cat where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp [kron_add])
  add_whiskerRight _ _ := hom_ext (by simp [add_kron])

instance : MonoidalLinear k S.Cat where
  whiskerLeft_smul X _ _ r f := hom_ext (by simp [kron_smul])
  smul_whiskerRight r _ _ f X := hom_ext (by simp [smul_kron])

/-- The morphism spaces of the category of a system over a field are finite dimensional. -/
theorem finiteDimensional_hom {k : Type u} [Field k] {S : WordSystem k ι} (X Y : S.Cat) :
    Module.Finite k (X ⟶ Y) := by
  refine Module.Finite.of_injective
    (LinearMap.codRestrict (space k ι X.as Y.as) (valHom S X Y) fun f => val_mem_space f) ?_
  intro f g h
  have h' := congrArg Subtype.val h
  exact valHom_injective X Y h'

end WordSystem

end KazhdanWenzl
