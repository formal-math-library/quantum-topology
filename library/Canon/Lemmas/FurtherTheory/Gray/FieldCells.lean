import Canon.CategoryTheory.Bicategory.Free.Quiver
import Canon.CategoryTheory.Bicategory.Monoidal.GrayMonoid
import Mathlib.CategoryTheory.Linear.Basic

/-!
# A field of 2-cells with several actions of the scalars

For a field `k` the strict 2-category `Cells σ` has two objects, one 1-cell between any two of them
and the elements of `k` as 2-cells; every composition of 2-cells is multiplication.  A scalar `r`
acts on the 2-cells from `x` to `y` as multiplication by `σ x y r`, for given field endomorphisms
`σ x y`.  With the sum of objects modulo two, these 2-categories are carriers of Gray categories
with linear spaces of 3-morphisms whose compositions need not be linear.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FieldCells

/-- The two objects. -/
structure Cells {k : Type} [Field k] (σ : Bool → Bool → k →+* k) : Type where
  /-- The underlying Boolean. -/
  pt : Bool

/-- The 1-cell between any two objects. -/
structure Arr (k : Type) : Type

/-- The 2-cells between any two 1-cells. -/
@[ext]
structure Cell (k : Type) : Type where
  /-- The element of the field. -/
  val : k

variable {k : Type} [Field k]

instance arrCategory : Category.{0} (Arr k) where
  Hom _ _ := Cell k
  id _ := ⟨1⟩
  comp φ ψ := ⟨φ.val * ψ.val⟩
  id_comp _ := Cell.ext (one_mul _)
  comp_id _ := Cell.ext (mul_one _)
  assoc _ _ _ := Cell.ext (_root_.mul_assoc _ _ _)

variable {σ σ' τ : Bool → Bool → k →+* k}

/-- A 2-cell composed with identities. -/
theorem eq_id_comp_comp_id {x y : Arr k} (φ : x ⟶ y) : φ = 𝟙 x ≫ φ ≫ 𝟙 y := by simp

instance bicategory : Bicategory.{0, 0} (Cells σ) where
  Hom _ _ := Arr k
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := arrCategory
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft := eq_id_comp_comp_id
  comp_whiskerLeft _ _ _ _ := eq_id_comp_comp_id
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id := eq_id_comp_comp_id
  whiskerRight_comp η _ _ := eq_id_comp_comp_id η
  whisker_assoc _ _ _ η _ := eq_id_comp_comp_id η
  whisker_exchange _ _ := Cell.ext (mul_comm _ _)
  pentagon _ _ _ _ := Category.id_comp _
  triangle _ _ := Category.id_comp _

instance strict : Strict (Cells σ) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The 2-cells as elements of the field. -/
def equiv (k : Type) : Cell k ≃ k := ⟨Cell.val, Cell.mk, fun _ => rfl, fun _ => rfl⟩

instance : AddCommGroup (Cell k) := (equiv k).addCommGroup

instance preadditive (x y : Cells σ) : Preadditive (x ⟶ y) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (Cell k))
  add_comp _ _ _ _ _ _ := Cell.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Cell.ext (mul_add _ _ _)

/-- A scalar `r` acts on the 2-cells from `x` to `y` as multiplication by `σ x y r`. -/
instance linear (x y : Cells σ) : Linear k (x ⟶ y) where
  homModule _ _ := @Module.compHom k k (Cell k) _ _ ((equiv k).module k) _ (σ x.pt y.pt)
  smul_comp _ _ _ _ _ _ := Cell.ext (_root_.mul_assoc _ _ _)
  comp_smul _ _ _ _ _ _ := Cell.ext (mul_left_comm _ _ _)

/-- The sum of the objects modulo two and the product of the 2-cells. -/
def mul (σ σ' τ : Bool → Bool → k →+* k) : Cells σ × Cells σ' ⥤ᵖ Cells τ where
  obj x := ⟨xor x.1.pt x.2.pt⟩
  map _ := ⟨⟩
  map₂ η := ⟨η.1.val * η.2.val⟩
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := Cell.ext (mul_one _)
  map₂_comp _ _ := Cell.ext (mul_mul_mul_comm _ _ _ _)
  map₂_whisker_left _ _ _ η :=
    Cell.ext (by simp : η.1.val * η.2.val = 1 * (η.1.val * η.2.val * 1))
  map₂_whisker_right η _ :=
    Cell.ext (by simp : η.1.val * η.2.val = 1 * (η.1.val * η.2.val * 1))
  map₂_associator _ _ _ := Cell.ext (by simp : (1 * 1 : k) = 1 * (1 * (1 * (1 * 1))))
  map₂_left_unitor _ := Cell.ext (by simp : (1 * 1 : k) = 1 * (1 * 1))
  map₂_right_unitor _ := Cell.ext (by simp : (1 * 1 : k) = 1 * (1 * 1))

theorem mul_isCubical : (mul σ σ' τ).IsCubical :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Two homomorphisms agree if they do on objects, 2-cells and comparison cells. -/
theorem functor_ext {B : Type} [Bicategory.{0, 0} B] {F G : B ⥤ᵖ Cells σ}
    (h : ∀ x, F.obj x = G.obj x)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η).val = (G.map₂ η).val)
    (hI : ∀ a, (F.mapId a).hom.val = (G.mapId a).hom.val)
    (hC : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      (F.mapComp f g).hom.val = (G.mapComp f g).hom.val) : F = G := by
  rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, FI, FC⟩
  rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, GI, GC⟩
  obtain rfl : Fo = Go := funext h
  obtain rfl : @Fm = @Gm := by funext a b f; rfl
  obtain rfl : @Fm₂ = @Gm₂ := by funext a b f g η; exact Cell.ext (h₂ η)
  obtain rfl : FI = GI := funext fun a => Iso.ext (Cell.ext (hI a))
  obtain rfl : @FC = @GC := by funext a b c f g; exact Iso.ext (Cell.ext (hC f g))
  rfl

theorem false_mul : (Bicategory.Prod.sectR ⟨false⟩ (Cells τ)).toPseudofunctor.comp
    (mul σ τ τ) = Pseudofunctor.id (Cells τ) :=
  functor_ext (fun x => congrArg Cells.mk (Bool.false_xor x.pt)) (fun _ => one_mul _)
    (fun _ => (by simp : (1 * 1 * 1 : k) = 1)) fun _ _ => (by simp : (1 * 1 * 1 : k) = 1)

theorem mul_false : (Bicategory.Prod.sectL (Cells τ) ⟨false⟩).toPseudofunctor.comp
    (mul τ σ τ) = Pseudofunctor.id (Cells τ) :=
  functor_ext (fun x => congrArg Cells.mk (Bool.xor_false x.pt)) (fun _ => mul_one _)
    (fun _ => (by simp : (1 * 1 * 1 : k) = 1)) fun _ _ => (by simp : (1 * 1 * 1 : k) = 1)

theorem mul_assoc {σ₁ σ₂ σ₃ σ₁₂ σ₂₃ : Bool → Bool → k →+* k} :
    ((mul σ₁ σ₂ σ₁₂).prod (Pseudofunctor.id (Cells σ₃))).comp (mul σ₁₂ σ₃ τ) =
      (Bicategory.Prod.reassoc (Cells σ₁) (Cells σ₂) (Cells σ₃)).toPseudofunctor.comp
        (((Pseudofunctor.id (Cells σ₁)).prod (mul σ₂ σ₃ σ₂₃)).comp (mul σ₁ σ₂₃ τ)) :=
  functor_ext (fun _ => congrArg Cells.mk (Bool.xor_assoc _ _ _)) (fun _ => _root_.mul_assoc _ _ _)
    (fun _ => (by simp : (1 * 1 * 1 : k) = 1 * (1 * 1) * (1 * 1 * 1)))
    fun _ _ => (by simp : (1 * 1 * 1 : k) = 1 * (1 * 1) * (1 * 1 * 1))

/-- Composition with a 1-cell on the left is linear exactly if scalars act alike. -/
theorem isLinearMap_whiskerLeft_iff {x y z : Cells σ} (X : x ⟶ y) (Y Y' : y ⟶ z) :
    IsLinearMap k (fun φ : Y ⟶ Y' => X ◁ φ) ↔ σ y.pt z.pt = σ x.pt z.pt :=
  ⟨fun h => RingHom.ext fun r =>
      mul_right_cancel₀ one_ne_zero (congrArg Cell.val (h.map_smul r ⟨1⟩)),
    fun h => ⟨fun _ _ => rfl, fun r φ => Cell.ext (congrArg (· r * φ.val) h)⟩⟩

/-- Composition with a 1-cell on the right is linear exactly if scalars act alike. -/
theorem isLinearMap_whiskerRight_iff {x y z : Cells σ} (X X' : x ⟶ y) (Y : y ⟶ z) :
    IsLinearMap k (fun φ : X ⟶ X' => φ ▷ Y) ↔ σ x.pt y.pt = σ x.pt z.pt :=
  ⟨fun h => RingHom.ext fun r =>
      mul_right_cancel₀ one_ne_zero (congrArg Cell.val (h.map_smul r ⟨1⟩)),
    fun h => ⟨fun _ _ => rfl, fun r φ => Cell.ext (congrArg (· r * φ.val) h)⟩⟩

/-- Adding an object on the left is linear exactly if scalars act alike. -/
theorem locallyLinear_left_iff (a : Cells σ) :
    ((Bicategory.Prod.sectR a (Cells σ')).toPseudofunctor.comp (mul σ σ' τ)).LocallyLinear k ↔
      ∀ x y, σ' x y = τ (xor a.pt x) (xor a.pt y) :=
  ⟨fun h x y => RingHom.ext fun r => by
      have h' : 1 * (σ' x y r * 1) = τ (xor a.pt x) (xor a.pt y) r * (1 * 1) :=
        congrArg Cell.val (@Pseudofunctor.LocallyLinear.map₂_smul k _ _ _ _ _ _ _ _ _ _ h
          ⟨x⟩ ⟨y⟩ ⟨⟩ ⟨⟩ r ⟨1⟩)
      simpa using h',
    fun h => ⟨fun _ _ => Cell.ext (mul_add _ _ _), fun {x y _ _} r φ => Cell.ext <|
      (mul_left_comm _ _ _).trans (congrArg (· r * (1 * φ.val)) (h x.pt y.pt))⟩⟩

/-- Adding an object on the right is linear exactly if scalars act alike. -/
theorem locallyLinear_right_iff (b : Cells σ') :
    ((Bicategory.Prod.sectL (Cells σ) b).toPseudofunctor.comp (mul σ σ' τ)).LocallyLinear k ↔
      ∀ x y, σ x y = τ (xor x b.pt) (xor y b.pt) :=
  ⟨fun h x y => RingHom.ext fun r => by
      have h' : σ x y r * 1 * 1 = τ (xor x b.pt) (xor y b.pt) r * (1 * 1) :=
        congrArg Cell.val (@Pseudofunctor.LocallyLinear.map₂_smul k _ _ _ _ _ _ _ _ _ _ h
          ⟨x⟩ ⟨y⟩ ⟨⟩ ⟨⟩ r ⟨1⟩)
      simpa using h',
    fun h => ⟨fun _ _ => Cell.ext (add_mul _ _ _), fun {x y _ _} r φ => Cell.ext <|
      (_root_.mul_assoc _ _ _).trans (congrArg (· r * (φ.val * 1)) (h x.pt y.pt))⟩⟩

end CategoryTheory.FieldCells
