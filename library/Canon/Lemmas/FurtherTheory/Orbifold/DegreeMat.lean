/-
The ribbon category of graded matrices.
-/
import Canon.Lemmas.SLnSkein.MatrixCategory
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.TensorCat.Ribbon

/-!
# Graded matrices

For a bicharacter `b` on an abelian group `G` the finite families of elements of `G`, with the
matrices that preserve the degrees as morphisms, form a ribbon category: the braiding exchanges
two basis vectors of degrees `x`, `y` with the factor `b(x, y)`, and the twist is `b(x, x)`.  Its
full subcategory on one-element families is `TensorCat.Pointed b`, so this is the category of
finite-dimensional `G`-graded spaces in coordinates.

## Main definitions

* `FurtherTheory.DegreeMat b`: the category.
* `FurtherTheory.DegreeMat.twist b`: the twist.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory SLnSkein TensorCat

/-- A finite family of degrees. -/
structure DegreeMat {G R : Type} [AddCommGroup G] [CommRing R] (b : Bicharacter G R) where
  /-- The indices. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  /-- The degrees. -/
  deg : ι → G

namespace DegreeMat

variable {G R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

instance instFintype (X : DegreeMat b) : Fintype X.ι := X.fintype

instance instDecidableEq (X : DegreeMat b) : DecidableEq X.ι := X.decEq

/-- The family without its degrees. -/
abbrev mat (X : DegreeMat b) : RMat R := ⟨X.ι⟩

/-- The matrices that preserve the degrees. -/
def homs (X Y : DegreeMat b) : Submodule R (X.mat ⟶ Y.mat) where
  carrier := {f | ∀ i j, X.deg i ≠ Y.deg j → f i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {f g} hf hg i j h := by rw [RMat.add_apply, hf i j h, hg i j h, add_zero]
  smul_mem' c f hf i j h := by rw [RMat.smul_apply, hf i j h, mul_zero]

theorem id_mem (X : DegreeMat b) : 𝟙 X.mat ∈ homs X X := fun i j h => by
  rw [RMat.id_apply, if_neg fun e => h (congrArg X.deg e)]

theorem comp_mem {X Y Z : DegreeMat b} {f : X.mat ⟶ Y.mat} {g : Y.mat ⟶ Z.mat}
    (hf : f ∈ homs X Y) (hg : g ∈ homs Y Z) : f ≫ g ∈ homs X Z := fun i k h => by
  rw [RMat.comp_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : X.deg i = Y.deg j
  · rw [hg j k (hij ▸ h), mul_zero]
  · rw [hf i j hij, zero_mul]

instance : Category (DegreeMat b) where
  Hom X Y := homs X Y
  id X := ⟨𝟙 X.mat, id_mem X⟩
  comp f g := ⟨f.1 ≫ g.1, comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The matrix of a morphism. -/
def toMat {X Y : DegreeMat b} (f : X ⟶ Y) : X.mat ⟶ Y.mat := f.1

theorem hom_ext {X Y : DegreeMat b} {f g : X ⟶ Y} (h : toMat f = toMat g) : f = g :=
  Subtype.ext h

@[simp]
theorem toMat_id (X : DegreeMat b) : toMat (𝟙 X) = 𝟙 X.mat := rfl

@[simp]
theorem toMat_comp {X Y Z : DegreeMat b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toMat (f ≫ g) = toMat f ≫ toMat g := rfl

instance (X Y : DegreeMat b) : AddCommGroup (X ⟶ Y) := inferInstanceAs (AddCommGroup (homs X Y))

instance (X Y : DegreeMat b) : Module R (X ⟶ Y) := inferInstanceAs (Module R (homs X Y))

@[simp]
theorem toMat_zero (X Y : DegreeMat b) : toMat (0 : X ⟶ Y) = 0 := rfl

@[simp]
theorem toMat_add {X Y : DegreeMat b} (f g : X ⟶ Y) : toMat (f + g) = toMat f + toMat g := rfl

@[simp]
theorem toMat_smul {X Y : DegreeMat b} (c : R) (f : X ⟶ Y) : toMat (c • f) = c • toMat f := rfl

instance : Preadditive (DegreeMat b) where
  add_comp _ _ _ f f' g := hom_ext (by simp)
  comp_add _ _ _ f g g' := hom_ext (by simp)

instance : Linear R (DegreeMat b) where
  smul_comp _ _ _ c f g := hom_ext (by simp)
  comp_smul _ _ _ f c g := hom_ext (by simp)

/-- The tensor product: the degrees add. -/
abbrev tensorObj (X Y : DegreeMat b) : DegreeMat b := ⟨X.ι × Y.ι, fun p => X.deg p.1 + Y.deg p.2⟩

/-- The unit object. -/
abbrev unitObj : DegreeMat b := ⟨PUnit.{1}, fun _ => 0⟩

variable {X Y Z X' Y' Z' : DegreeMat b}

theorem kron_mem {f : X.mat ⟶ Y.mat} {g : X'.mat ⟶ Y'.mat} (hf : f ∈ homs X Y)
    (hg : g ∈ homs X' Y') : RMat.kron f g ∈ homs (tensorObj X X') (tensorObj Y Y') :=
  fun p q h => by
    rw [RMat.kron_apply]
    by_cases h1 : X.deg p.1 = Y.deg q.1
    · rw [hg p.2 q.2 fun h2 => h (by simp only [h1, h2]), mul_zero]
    · rw [hf p.1 q.1 h1, zero_mul]

/-- The matrix of a map of indices with a factor for each index. -/
def wperm {X Y : RMat R} (e : X.ι → Y.ι) (w : X.ι → R) : X ⟶ Y :=
  fun a c => if e a = c then w a else 0

theorem wperm_mem {e : X.ι → Y.ι} {w : X.ι → R} (h : ∀ a, Y.deg (e a) = X.deg a) :
    wperm e w ∈ homs X Y := fun i j hij => if_neg fun he => hij (by rw [← h, he])

theorem perm_eq_wperm {X Y : RMat R} (e : X.ι → Y.ι) : RMat.perm e = wperm e fun _ => (1 : R) := rfl

theorem wperm_comp {X Y Z : RMat R} (e : X.ι → Y.ι) (w : X.ι → R) (e' : Y.ι → Z.ι) (w' : Y.ι → R) :
    wperm e w ≫ wperm e' w' = (wperm (fun a => e' (e a)) fun a => w a * w' (e a) : X ⟶ Z) := by
  ext a c
  rw [RMat.comp_apply, Finset.sum_eq_single (e a)]
  · simp [wperm]
  · intro j _ hj
    simp [wperm, Ne.symm hj]
  · simp

theorem kron_wperm {X Y X' Y' : RMat R} (e : X.ι → Y.ι) (w : X.ι → R) (e' : X'.ι → Y'.ι)
    (w' : X'.ι → R) : RMat.kron (wperm e w) (wperm e' w') =
      (wperm (Prod.map e e') fun p => w p.1 * w' p.2 :
        RMat.tensorObj X X' ⟶ RMat.tensorObj Y Y') := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [RMat.kron_apply, wperm, Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem id_eq_wperm (X : RMat R) : 𝟙 X = wperm (fun a => a) fun _ => (1 : R) := by
  rw [← RMat.perm_id]
  rfl

/-- A bijection that keeps the degrees, with a unit for each index. -/
def wpermIso (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (w : X.ι → Rˣ) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) (h : ∀ a, Y.deg (e a) = X.deg a) : X ≅ Y where
  hom := ⟨wperm (X := X.mat) (Y := Y.mat) e fun a => (w a : R), wperm_mem h⟩
  inv := ⟨wperm (X := Y.mat) (Y := X.mat) e' fun a => ((w (e' a))⁻¹ : Rˣ),
    wperm_mem fun a => by rw [← h, h₂]⟩
  hom_inv_id := hom_ext (by
    refine (wperm_comp (X := X.mat) (Y := Y.mat) (Z := X.mat) e _ e' _).trans ?_
    simp [h₁, id_eq_wperm])
  inv_hom_id := hom_ext (by
    refine (wperm_comp (X := Y.mat) (Y := X.mat) (Z := Y.mat) e' _ e _).trans ?_
    simp [h₂, id_eq_wperm])

/-- A bijection that keeps the degrees. -/
def permIso (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x) (h₂ : ∀ y, e (e' y) = y)
    (h : ∀ a, Y.deg (e a) = X.deg a) : X ≅ Y where
  hom := ⟨RMat.perm (X := X.mat) (Y := Y.mat) e, wperm_mem h⟩
  inv := ⟨RMat.perm (X := Y.mat) (Y := X.mat) e', wperm_mem fun a => by rw [← h, h₂]⟩
  hom_inv_id := hom_ext (RMat.permIso (X := X.mat) (Y := Y.mat) e e' h₁ h₂).hom_inv_id
  inv_hom_id := hom_ext (RMat.permIso (X := X.mat) (Y := Y.mat) e e' h₁ h₂).inv_hom_id

instance : MonoidalCategoryStruct (DegreeMat b) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := ⟨RMat.kron (𝟙 X.mat) (toMat g), kron_mem (id_mem X) g.2⟩
  whiskerRight f Y := ⟨RMat.kron (toMat f) (𝟙 Y.mat), kron_mem f.2 (id_mem Y)⟩
  tensorHom f g := ⟨RMat.kron (toMat f) (toMat g), kron_mem f.2 g.2⟩
  tensorUnit := unitObj
  associator X Y Z := permIso (RMat.assocFun X.mat Y.mat Z.mat)
    (RMat.assocInvFun X.mat Y.mat Z.mat) (fun _ => rfl) (fun _ => rfl)
    fun _ => (add_assoc _ _ _).symm
  leftUnitor _ := permIso (fun p => p.2) (fun a => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl)
    fun _ => (zero_add _).symm
  rightUnitor _ := permIso (fun p => p.1) (fun a => (a, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl) fun _ => (add_zero _).symm

@[simp]
theorem toMat_whiskerLeft (X : DegreeMat b) (g : Y ⟶ Z) : toMat (X ◁ g) = X.mat ◁ toMat g := rfl

@[simp]
theorem toMat_whiskerRight (f : Y ⟶ Z) (X : DegreeMat b) : toMat (f ▷ X) = toMat f ▷ X.mat := rfl

@[simp]
theorem toMat_tensorHom (f : X ⟶ Y) (g : X' ⟶ Y') : toMat (f ⊗ₘ g) = toMat f ⊗ₘ toMat g := rfl

@[simp]
theorem toMat_associator_hom (X Y Z : DegreeMat b) :
    toMat (α_ X Y Z).hom = (α_ X.mat Y.mat Z.mat).hom := rfl

@[simp]
theorem toMat_associator_inv (X Y Z : DegreeMat b) :
    toMat (α_ X Y Z).inv = (α_ X.mat Y.mat Z.mat).inv := rfl

@[simp]
theorem toMat_leftUnitor_hom (X : DegreeMat b) : toMat (λ_ X).hom = (λ_ X.mat).hom := rfl

@[simp]
theorem toMat_leftUnitor_inv (X : DegreeMat b) : toMat (λ_ X).inv = (λ_ X.mat).inv := rfl

@[simp]
theorem toMat_rightUnitor_hom (X : DegreeMat b) : toMat (ρ_ X).hom = (ρ_ X.mat).hom := rfl

@[simp]
theorem toMat_rightUnitor_inv (X : DegreeMat b) : toMat (ρ_ X).inv = (ρ_ X.mat).inv := rfl

instance : MonoidalCategory (DegreeMat b) where
  tensorHom_def f g := hom_ext (MonoidalCategory.tensorHom_def (toMat f) (toMat g))
  id_tensorHom_id X Y := hom_ext (MonoidalCategory.id_tensorHom_id X.mat Y.mat)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext
    (MonoidalCategory.tensorHom_comp_tensorHom (toMat f₁) (toMat f₂) (toMat g₁) (toMat g₂))
  whiskerLeft_id X Y := hom_ext (MonoidalCategory.whiskerLeft_id X.mat Y.mat)
  id_whiskerRight X Y := hom_ext (MonoidalCategory.id_whiskerRight X.mat Y.mat)
  associator_naturality f₁ f₂ f₃ :=
    hom_ext (MonoidalCategory.associator_naturality (toMat f₁) (toMat f₂) (toMat f₃))
  leftUnitor_naturality f := hom_ext (MonoidalCategory.leftUnitor_naturality (toMat f))
  rightUnitor_naturality f := hom_ext (MonoidalCategory.rightUnitor_naturality (toMat f))
  pentagon W X Y Z := hom_ext (MonoidalCategory.pentagon W.mat X.mat Y.mat Z.mat)
  triangle X Y := hom_ext (MonoidalCategory.triangle X.mat Y.mat)

instance : MonoidalPreadditive (DegreeMat b) where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add f g := hom_ext (by simp)
  add_whiskerRight f g := hom_ext (by simp)

instance : MonoidalLinear R (DegreeMat b) where
  whiskerLeft_smul X _ _ c f := hom_ext (by simp)
  smul_whiskerRight c _ _ f X := hom_ext (by simp)

/-- The entries of a composite whose first factor is a map of indices with factors. -/
theorem wperm_comp_apply {X Y Z : RMat R} (e : X.ι → Y.ι) (w : X.ι → R) (f : Y ⟶ Z) (a : X.ι)
    (c : Z.ι) : (wperm e w ≫ f) a c = w a * f (e a) c := by
  rw [RMat.comp_apply, Finset.sum_eq_single (e a)]
  · simp [wperm]
  · intro j _ hj
    simp [wperm, Ne.symm hj]
  · simp

/-- The entries of a composite whose second factor is a bijection of indices with factors. -/
theorem comp_wperm_apply {X Y Z : RMat R} (f : X ⟶ Y) (e : Y.ι → Z.ι) (e' : Z.ι → Y.ι) (w : Y.ι → R)
    (h₁ : ∀ y, e' (e y) = y) (h₂ : ∀ z, e (e' z) = z) (a : X.ι) (c : Z.ι) :
    (f ≫ wperm e w) a c = f a (e' c) * w (e' c) := by
  rw [RMat.comp_apply, Finset.sum_eq_single (e' c)]
  · simp [wperm, h₂]
  · intro j _ hj
    rw [wperm, if_neg, mul_zero]
    rintro rfl
    exact hj (h₁ j).symm
  · simp

/-- The exchange of two factors, with the value of the bicharacter. -/
def braidIso (X Y : DegreeMat b) : X ⊗ Y ≅ Y ⊗ X :=
  wpermIso (X := tensorObj X Y) (Y := tensorObj Y X) Prod.swap Prod.swap
    (fun p => b.toFun (X.deg p.1) (Y.deg p.2)) (fun _ => rfl) (fun _ => rfl) fun _ => add_comm _ _

theorem toMat_braidIso (X Y : DegreeMat b) : toMat (braidIso X Y).hom =
    (wperm Prod.swap fun p => (b.toFun (X.deg p.1) (Y.deg p.2) : R) :
      X.mat ⊗ Y.mat ⟶ Y.mat ⊗ X.mat) := rfl

/-- A morphism vanishes between different degrees. -/
theorem toMat_eq_zero {X Y : DegreeMat b} (f : X ⟶ Y) {i j} (h : X.deg i ≠ Y.deg j) :
    toMat f i j = 0 := f.2 i j h

theorem braidIso_naturality_right (X : DegreeMat b) {Y Z : DegreeMat b} (f : Y ⟶ Z) :
    X ◁ f ≫ (braidIso X Z).hom = (braidIso X Y).hom ≫ f ▷ X := by
  refine hom_ext (RMat.hom_ext ?_)
  rintro ⟨a, c⟩ ⟨d, e⟩
  rw [toMat_comp, toMat_comp, toMat_braidIso, toMat_braidIso,
    comp_wperm_apply _ _ Prod.swap _ (fun _ => rfl) (fun _ => rfl), wperm_comp_apply,
    toMat_whiskerLeft, toMat_whiskerRight, RMat.whiskerLeft_apply, RMat.whiskerRight_apply]
  by_cases h : Y.deg c = Z.deg d
  · by_cases ha : a = e <;> simp [ha, h, mul_comm]
  · simp [toMat_eq_zero f h]

theorem braidIso_naturality_left {X Y : DegreeMat b} (f : X ⟶ Y) (Z : DegreeMat b) :
    f ▷ Z ≫ (braidIso Y Z).hom = (braidIso X Z).hom ≫ Z ◁ f := by
  refine hom_ext (RMat.hom_ext ?_)
  rintro ⟨a, c⟩ ⟨d, e⟩
  rw [toMat_comp, toMat_comp, toMat_braidIso, toMat_braidIso,
    comp_wperm_apply _ _ Prod.swap _ (fun _ => rfl) (fun _ => rfl), wperm_comp_apply,
    toMat_whiskerLeft, toMat_whiskerRight, RMat.whiskerLeft_apply, RMat.whiskerRight_apply]
  by_cases h : X.deg a = Y.deg e
  · by_cases ha : c = d <;> simp [ha, h, mul_comm]
  · simp [toMat_eq_zero f h]

instance : BraidedCategory (DegreeMat b) where
  braiding := braidIso
  braiding_naturality_right X _ _ f := braidIso_naturality_right X f
  braiding_naturality_left f Z := braidIso_naturality_left f Z
  hexagon_forward X Y Z := by
    refine hom_ext ?_
    simp only [toMat_comp, toMat_braidIso, toMat_whiskerLeft, toMat_whiskerRight,
      toMat_associator_hom, RMat.whiskerLeft_def, RMat.whiskerRight_def, RMat.associator_hom,
      perm_eq_wperm, id_eq_wperm, kron_wperm, wperm_comp, one_mul, mul_one]
    refine congrArg (wperm _) (funext fun a => ?_)
    change ((b.toFun (X.deg a.1.1) (Y.deg a.1.2 + Z.deg a.2) : Rˣ) : R) =
      b.toFun (X.deg a.1.1) (Y.deg a.1.2) * b.toFun (X.deg a.1.1) (Z.deg a.2)
    rw [b.map_add_right, Units.val_mul]
  hexagon_reverse X Y Z := by
    refine hom_ext ?_
    simp only [toMat_comp, toMat_braidIso, toMat_whiskerLeft, toMat_whiskerRight,
      toMat_associator_inv, RMat.whiskerLeft_def, RMat.whiskerRight_def, RMat.associator_inv,
      perm_eq_wperm, id_eq_wperm, kron_wperm, wperm_comp, one_mul, mul_one]
    refine congrArg (wperm _) (funext fun a => ?_)
    change ((b.toFun (X.deg a.1 + Y.deg a.2.1) (Z.deg a.2.2) : Rˣ) : R) =
      b.toFun (Y.deg a.2.1) (Z.deg a.2.2) * b.toFun (X.deg a.1) (Z.deg a.2.2)
    rw [b.map_add_left, Units.val_mul, mul_comm]

theorem toMat_braiding_hom (X Y : DegreeMat b) : toMat (β_ X Y).hom =
    (wperm Prod.swap fun p => (b.toFun (X.deg p.1) (Y.deg p.2) : R) :
      X.mat ⊗ Y.mat ⟶ Y.mat ⊗ X.mat) := rfl

theorem toMat_braiding_inv (X Y : DegreeMat b) : toMat (β_ X Y).inv =
    (wperm Prod.swap fun p => ((b.toFun (X.deg p.2) (Y.deg p.1))⁻¹ : Rˣ) :
      Y.mat ⊗ X.mat ⟶ X.mat ⊗ Y.mat) := rfl

/-- The dual: the opposite degrees. -/
abbrev dual (X : DegreeMat b) : DegreeMat b := ⟨X.ι, fun i => -X.deg i⟩

/-- The sum of the pairs of a basis vector and its dual. -/
def cup (X : DegreeMat b) : 𝟙_ (DegreeMat b) ⟶ X ⊗ X.dual :=
  ⟨fun _ p => if p.1 = p.2 then 1 else 0, fun _ p h => if_neg fun e => h (by
    change 0 = X.deg p.1 + -X.deg p.2
    rw [e, add_neg_cancel])⟩

/-- The pairing of a basis with its dual. -/
def cap (X : DegreeMat b) : X.dual ⊗ X ⟶ 𝟙_ (DegreeMat b) :=
  ⟨fun p _ => if p.1 = p.2 then 1 else 0, fun p _ h => if_neg fun e => h (by
    change -X.deg p.1 + X.deg p.2 = 0
    rw [e, neg_add_cancel])⟩

/-- A family and the family of the opposite degrees are dual. -/
abbrev exactPairing (X : DegreeMat b) : ExactPairing X X.dual where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := by
    refine hom_ext (RMat.hom_ext ?_)
    rintro ⟨a, ⟨⟩⟩ ⟨⟨⟩, c⟩
    simp only [toMat_comp, toMat_whiskerLeft, toMat_whiskerRight, toMat_associator_inv,
      toMat_rightUnitor_hom, toMat_leftUnitor_inv]
    rw [RMat.whiskerLeft_comp_apply, RMat.rightUnitor_comp_apply, RMat.leftUnitor_inv_apply]
    refine (RMat.sum_tensorObj (X := X.mat) (Y := X.dual.mat) _).trans ?_
    simp only [RMat.associator_inv_comp_apply, RMat.whiskerRight_apply]
    simp [cup, cap, toMat, eq_comm]
  evaluation_coevaluation' := by
    refine hom_ext (RMat.hom_ext ?_)
    rintro ⟨⟨⟩, a⟩ ⟨c, ⟨⟩⟩
    simp only [toMat_comp, toMat_whiskerLeft, toMat_whiskerRight, toMat_associator_hom,
      toMat_leftUnitor_hom, toMat_rightUnitor_inv]
    rw [RMat.whiskerRight_comp_apply, RMat.leftUnitor_comp_apply, RMat.rightUnitor_inv_apply]
    refine (RMat.sum_tensorObj (X := X.mat) (Y := X.dual.mat) _).trans ?_
    simp only [RMat.associator_comp_apply, RMat.whiskerLeft_apply]
    simp [cup, cap, toMat, eq_comm]

instance : RightRigidCategory (DegreeMat b) where
  rightDual X :=
    letI := exactPairing X
    ⟨X.dual⟩

theorem toMat_coevaluation (X : DegreeMat b) (i) (p : X.ι × X.ι) :
    toMat (η_ X (Xᘁ : DegreeMat b)) i p = if p.1 = p.2 then 1 else 0 := rfl

theorem toMat_evaluation (X : DegreeMat b) (p : X.ι × X.ι) (i) :
    toMat (ε_ X (Xᘁ : DegreeMat b)) p i = if p.1 = p.2 then 1 else 0 := rfl

/-- The factor `b(x, x)` at a basis vector of degree `x`. -/
def twistIso (X : DegreeMat b) : X ≅ X :=
  wpermIso (fun i => i) (fun i => i) (fun i => b.quadratic (X.deg i)) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl

theorem toMat_twistIso (X : DegreeMat b) : toMat (twistIso X).hom =
    wperm (X := X.mat) (Y := X.mat) (fun i => i) fun i => (b.quadratic (X.deg i) : R) := rfl

theorem twistIso_naturality {X Y : DegreeMat b} (f : X ⟶ Y) :
    f ≫ (twistIso Y).hom = (twistIso X).hom ≫ f := by
  refine hom_ext (RMat.hom_ext fun i j => ?_)
  rw [toMat_comp, toMat_comp, toMat_twistIso, toMat_twistIso,
    comp_wperm_apply _ _ (fun i => i) _ (fun _ => rfl) (fun _ => rfl), wperm_comp_apply]
  by_cases h : X.deg i = Y.deg j
  · rw [h, mul_comm]
  · rw [toMat_eq_zero f h, zero_mul, mul_zero]

variable (b) in
/-- The twist `b(x, x)`. -/
def twist : 𝟭 (DegreeMat b) ≅ 𝟭 (DegreeMat b) :=
  NatIso.ofComponents twistIso twistIso_naturality

theorem twist_hom_app (X : DegreeMat b) : (twist b).hom.app X = (twistIso X).hom := rfl

/-- The dual of a morphism is the transposed matrix. -/
theorem toMat_rightAdjointMate {X Y : DegreeMat b} (f : X ⟶ Y) (i : Y.ι) (j : X.ι) :
    toMat (fᘁ) i j = toMat f j i := by
  simp only [rightAdjointMate, toMat_comp, toMat_whiskerLeft, toMat_whiskerRight,
    toMat_associator_inv, toMat_rightUnitor_inv, toMat_leftUnitor_hom]
  rw [RMat.rightUnitor_inv, RMat.perm_comp_apply, RMat.whiskerLeft_comp_apply]
  refine (RMat.sum_tensorObj (X := X.mat) (Y := X.dual.mat) _).trans ?_
  simp only [RMat.whiskerLeft_comp_apply, toMat_coevaluation, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine (Finset.sum_congr rfl fun x _ =>
    RMat.sum_tensorObj (X := Y.mat) (Y := X.dual.mat) _).trans ?_
  simp only [RMat.whiskerRight_apply, RMat.associator_inv_comp_apply,
    RMat.whiskerRight_comp_apply, toMat_evaluation, RMat.leftUnitor_hom, RMat.perm]
  simp [show Fintype.card (𝟙_ (DegreeMat b)).ι = 1 from rfl]

theorem quadratic_neg (x : G) : b.quadratic (-x) = b.quadratic x := by
  simp only [Bicharacter.quadratic, b.neg_left, b.neg_right, inv_inv]

variable (b) in
/-- The twist is a ribbon structure. -/
theorem isRibbon_twist : IsRibbon (twist b) := by
  refine ⟨fun X Y => ?_, fun X => ?_⟩
  · refine hom_ext ?_
    simp only [twist_hom_app, toMat_comp, toMat_tensorHom, toMat_braiding_hom, toMat_twistIso,
      RMat.tensorHom_def', kron_wperm]
    refine Eq.trans ?_ (congrArg (fun f => _ ≫ f) (wperm_comp _ _ _ _).symm)
    refine Eq.trans ?_ (wperm_comp _ _ _ _).symm
    refine congrArg (wperm _) (funext fun p => ?_)
    change ((b.quadratic (X.deg p.1 + Y.deg p.2) : Rˣ) : R) =
      b.toFun (X.deg p.1) (Y.deg p.2) * (b.toFun (Y.deg p.2) (X.deg p.1) *
        (b.quadratic (X.deg p.1) * b.quadratic (Y.deg p.2)))
    simp only [Bicharacter.quadratic, b.map_add_left, b.map_add_right, Units.val_mul]
    ring
  · refine hom_ext (RMat.hom_ext fun i j => ?_)
    refine (toMat_rightAdjointMate _ i j).trans ?_
    change (if j = i then ((b.quadratic (X.deg j) : Rˣ) : R) else 0) =
      if i = j then ((b.quadratic (-X.deg i) : Rˣ) : R) else 0
    by_cases h : i = j
    · rw [h, quadratic_neg]
    · rw [if_neg h, if_neg (Ne.symm h)]

end DegreeMat

end FurtherTheory

end
