import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Linear 2-categories of scalars

For a type `O`, a commutative monoid `A` and a field `k` there is a linear strict 2-category with
objects `O`, no 1-morphisms between different objects, the elements of `A` as endomorphisms of
each object, composed by addition, and the scalars as 2-morphisms from an element to itself, zero
being the only 2-morphism between different elements.  It is the skeletal 2-category of `A`-graded
lines, one copy for each element of `O`.

## Main definitions

* `HigherFusion.ScalarTwoCat k O A`: the 2-category, with its linear structure.
* `HigherFusion.ScalarTwoCat.translate`: the functors on categories of 1-morphisms given by a
  map of objects, an additive map of `A` and a ring endomorphism of `k`.
-/

universe v

open CategoryTheory

namespace HigherFusion

/-- The objects of the 2-category of scalars: the elements of `O`. -/
structure ScalarTwoCat (k : Type v) (O : Type v) (A : Type v) : Type v where
  /-- The element. -/
  pt : O

namespace ScalarTwoCat

variable {k : Type v} [Field k] {O A : Type v}

/-- A 1-morphism: an element of `A` between equal objects. -/
@[ext]
structure Arrow (a b : ScalarTwoCat k O A) : Type v where
  /-- The element. -/
  val : A
  eq : a = b

/-- A 2-morphism: a scalar, zero between different 1-morphisms. -/
@[ext]
structure Cell {a b : ScalarTwoCat k O A} (f g : Arrow a b) : Type v where
  /-- The scalar. -/
  val : k
  eq_zero : f ≠ g → val = 0

instance (a b : ScalarTwoCat k O A) : Category (Arrow a b) where
  Hom := Cell
  id f := ⟨1, fun h => absurd rfl h⟩
  comp {f g h} η θ := ⟨η.val * θ.val, fun ne => by
    by_cases e : f = g
    · rw [θ.eq_zero (e ▸ ne), mul_zero]
    · rw [η.eq_zero e, zero_mul]⟩
  id_comp _ := Cell.ext (one_mul _)
  comp_id _ := Cell.ext (mul_one _)
  assoc _ _ _ := Cell.ext (mul_assoc _ _ _)

@[simp]
theorem id_val {a b : ScalarTwoCat k O A} (f : Arrow a b) : (𝟙 f : f ⟶ f).val = 1 := rfl

@[simp]
theorem comp_val {a b : ScalarTwoCat k O A} {f g h : Arrow a b} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).val = η.val * θ.val := rfl

theorem cell_ext {a b : ScalarTwoCat k O A} {f g : Arrow a b} {η θ : f ⟶ g}
    (h : η.val = θ.val) : η = θ := Cell.ext h

@[simp]
theorem eqToHom_val {a b : ScalarTwoCat k O A} {f g : Arrow a b} (h : f = g) :
    (eqToHom h : f ⟶ g).val = 1 := by
  subst h; rfl

variable [AddCommMonoid A]

instance : Bicategory.{v, v} (ScalarTwoCat k O A) where
  Hom := Arrow
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.val + g.val, f.eq.trans g.eq⟩
  homCategory _ _ := inferInstance
  whiskerLeft _ g g' η := ⟨η.val, fun ne => η.eq_zero fun e => ne (by rw [e])⟩
  whiskerRight η _ := ⟨η.val, fun ne => η.eq_zero fun e => ne (by rw [e])⟩
  associator f g h := eqToIso (Arrow.ext (add_assoc f.val g.val h.val))
  leftUnitor f := eqToIso (Arrow.ext (zero_add f.val))
  rightUnitor f := eqToIso (Arrow.ext (add_zero f.val))
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := cell_ext (by simp)
  comp_whiskerLeft _ _ _ _ η := cell_ext (by simp)
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := cell_ext (by simp)
  whiskerRight_comp η _ _ := cell_ext (by simp)
  whisker_assoc _ _ _ η _ := cell_ext (by simp)
  whisker_exchange η θ := cell_ext (mul_comm _ _)
  pentagon _ _ _ _ := cell_ext (by simp)
  triangle _ _ := cell_ext (by simp)

instance : Bicategory.Strict (ScalarTwoCat k O A) where
  id_comp f := Arrow.ext (zero_add f.val)
  comp_id f := Arrow.ext (add_zero f.val)
  assoc f g h := Arrow.ext (add_assoc f.val g.val h.val)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

@[simp]
theorem comp_arrow_val {a b c : ScalarTwoCat k O A} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).val = f.val + g.val := rfl

@[simp]
theorem id_arrow_val (a : ScalarTwoCat k O A) : (𝟙 a : a ⟶ a).val = 0 := rfl

instance (a b : ScalarTwoCat k O A) (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  letI : Zero (f ⟶ g) := ⟨⟨0, fun _ => rfl⟩⟩
  letI : Add (f ⟶ g) := ⟨fun η θ => ⟨η.val + θ.val, fun h => by
    rw [η.eq_zero h, θ.eq_zero h, add_zero]⟩⟩
  letI : Neg (f ⟶ g) := ⟨fun η => ⟨-η.val, fun h => by rw [η.eq_zero h, neg_zero]⟩⟩
  letI : Sub (f ⟶ g) := ⟨fun η θ => ⟨η.val - θ.val, fun h => by
    rw [η.eq_zero h, θ.eq_zero h, sub_zero]⟩⟩
  letI : SMul ℕ (f ⟶ g) := ⟨fun n η => ⟨n • η.val, fun h => by rw [η.eq_zero h, smul_zero]⟩⟩
  letI : SMul ℤ (f ⟶ g) := ⟨fun n η => ⟨n • η.val, fun h => by rw [η.eq_zero h, smul_zero]⟩⟩
  Function.Injective.addCommGroup Cell.val (fun _ _ h => cell_ext h) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp]
theorem add_val {a b : ScalarTwoCat k O A} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (η + θ).val = η.val + θ.val := rfl

@[simp]
theorem zero_val {a b : ScalarTwoCat k O A} {f g : a ⟶ b} : (0 : f ⟶ g).val = 0 := rfl

instance (a b : ScalarTwoCat k O A) : Preadditive (a ⟶ b) where
  add_comp _ _ _ _ _ _ := cell_ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := cell_ext (mul_add _ _ _)

/-- The scalar of a 2-morphism, as an additive map. -/
def valHom {a b : ScalarTwoCat k O A} (f g : a ⟶ b) : (f ⟶ g) →+ k where
  toFun η := η.val
  map_zero' := rfl
  map_add' _ _ := rfl

instance (a b : ScalarTwoCat k O A) (f g : a ⟶ b) : SMul k (f ⟶ g) :=
  ⟨fun r η => ⟨r * η.val, fun h => by rw [η.eq_zero h, mul_zero]⟩⟩

@[simp]
theorem smul_val {a b : ScalarTwoCat k O A} {f g : a ⟶ b} (r : k) (η : f ⟶ g) :
    (r • η).val = r * η.val := rfl

instance (a b : ScalarTwoCat k O A) (f g : a ⟶ b) : Module k (f ⟶ g) :=
  Function.Injective.module k (valHom f g) (fun _ _ h => cell_ext h) fun _ _ => rfl

instance (a b : ScalarTwoCat k O A) : Linear k (a ⟶ b) where
  smul_comp _ _ _ r η θ := cell_ext (mul_assoc r η.val θ.val)
  comp_smul _ _ _ η r θ := cell_ext (mul_left_comm η.val r θ.val)

/-- The scalar of a 2-morphism, as a linear map. -/
def valLinear {a b : ScalarTwoCat k O A} (f g : a ⟶ b) : (f ⟶ g) →ₗ[k] k where
  toFun η := η.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Bicategory.LocallyLinear k (ScalarTwoCat k O A) where
  homFinite _ _ := ⟨fun f g =>
    FiniteDimensional.of_injective (valLinear f g) fun _ _ h => cell_ext h⟩
  whiskerLeft_add _ _ _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  smul_whiskerRight _ _ _ := rfl

/-- The functor on categories of 1-morphisms given by a map of objects, an additive map of `A`
and a ring endomorphism of `k`. -/
def translate {O' A' : Type v} [AddCommMonoid A'] (t : O → O') (φ : A →+ A') (σ : k →+* k)
    {a b : ScalarTwoCat k O A} :
    (a ⟶ b) ⥤ ((⟨t a.pt⟩ : ScalarTwoCat k O' A') ⟶ ⟨t b.pt⟩) where
  obj f := ⟨φ f.val, congrArg (fun o => (⟨t o.pt⟩ : ScalarTwoCat k O' A')) f.eq⟩
  map η := ⟨σ η.val, fun ne => by rw [η.eq_zero fun e => ne (by rw [e]), map_zero]⟩
  map_id _ := cell_ext (map_one σ)
  map_comp η θ := cell_ext (map_mul σ η.val θ.val)

@[simp]
theorem translate_obj_val {O' A' : Type v} [AddCommMonoid A'] (t : O → O') (φ : A →+ A')
    (σ : k →+* k) {a b : ScalarTwoCat k O A} (f : a ⟶ b) :
    ((translate t φ σ).obj f).val = φ f.val := rfl

@[simp]
theorem translate_map_val {O' A' : Type v} [AddCommMonoid A'] (t : O → O') (φ : A →+ A')
    (σ : k →+* k) {a b : ScalarTwoCat k O A} {f g : a ⟶ b} (η : f ⟶ g) :
    ((translate t φ σ).map η).val = σ η.val := rfl

/-- An invertible scalar gives an invertible 2-morphism between 1-morphisms with equal element. -/
def isoOfUnit {a b : ScalarTwoCat k O A} (f g : a ⟶ b) (c : kˣ) (h : f = g) : f ≅ g where
  hom := ⟨c, fun ne => absurd h ne⟩
  inv := ⟨(c⁻¹ : kˣ), fun ne => absurd h.symm ne⟩
  hom_inv_id := cell_ext (c.mul_inv)
  inv_hom_id := cell_ext (c.inv_mul)

@[simp]
theorem isoOfUnit_hom_val {a b : ScalarTwoCat k O A} (f g : a ⟶ b) (c : kˣ) (h : f = g) :
    (isoOfUnit f g c h).hom.val = c := rfl

@[simp]
theorem isoOfUnit_inv_val {a b : ScalarTwoCat k O A} (f g : a ⟶ b) (c : kˣ) (h : f = g) :
    (isoOfUnit f g c h).inv.val = (c⁻¹ : kˣ) := rfl

/-- 1-morphisms with equal elements between equal objects are equal, up to transport. -/
theorem arrow_heq {a b a' b' : ScalarTwoCat k O A} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (h : f.val = g.val) : HEq f g := by
  subst ha; subst hb; exact heq_of_eq (Arrow.ext h)

/-- 2-morphisms with equal scalars between equal 1-morphisms are equal, up to transport. -/
theorem cell_heq {a b a' b' : ScalarTwoCat k O A} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {η : f ⟶ g} {θ : f' ⟶ g'} (ha : a = a') (hb : b = b') (hf : f.val = f'.val)
    (hg : g.val = g'.val) (h : η.val = θ.val) : HEq η θ := by
  subst ha; subst hb
  obtain rfl : f = f' := Arrow.ext hf
  obtain rfl : g = g' := Arrow.ext hg
  exact heq_of_eq (cell_ext h)

/-- Functors into categories of 1-morphisms that agree on elements and scalars are equal, up to
transport. -/
theorem functor_heq {C : Type*} [Category C] {a b a' b' : ScalarTwoCat k O A} {P : C ⥤ (a ⟶ b)}
    {Q : C ⥤ (a' ⟶ b')} (ha : a = a') (hb : b = b')
    (hobj : ∀ c, (P.obj c).val = (Q.obj c).val)
    (hmap : ∀ {c d : C} (η : c ⟶ d), (P.map η).val = (Q.map η).val) : HEq P Q := by
  subst ha; subst hb
  refine heq_of_eq (CategoryTheory.Functor.ext (fun c => Arrow.ext (hobj c)) fun c d η => ?_)
  refine cell_ext ?_
  erw [comp_val, comp_val, eqToHom_val, eqToHom_val]
  rw [one_mul, mul_one]
  exact hmap η

/-- A 1-morphism is zero only if it has no non-zero endomorphism, so none is. -/
theorem not_isZero {a b : ScalarTwoCat k O A} (f : a ⟶ b) : ¬ Limits.IsZero f := fun h => by
  exact one_ne_zero (congrArg Cell.val (h.eq_of_src (𝟙 f) 0) : (1 : k) = 0)

end ScalarTwoCat

end HigherFusion
