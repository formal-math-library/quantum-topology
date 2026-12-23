/-
The central extension of a group by a two-cocycle with trivial action.
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Abel

/-!
# The central extension of a two-cocycle

A two-cocycle `c` of a group `G` with values in an abelian group `A`, for the trivial action,
gives the central extension `A × G` with `(a, g) * (b, h) = (a + b + c g h, g * h)`.  A subgroup
that maps onto `G` and meets the kernel only in `Z` makes `c` a coboundary modulo `Z`.

## Main definitions

* `GroupTwoCocycle`: two-cocycles with trivial action.
* `GroupTwoCocycle.Ext`: the central extension, with `GroupTwoCocycle.Ext.proj`.
* `GroupTwoCocycle.Ext.map`: a homomorphism of coefficients on the extensions.

## Main statements

* `GroupTwoCocycle.exists_primitive`: the coboundary criterion.
-/

universe u v w

/-- An inhomogeneous two-cocycle of `G` in `A` for the trivial action. -/
structure GroupTwoCocycle (G : Type u) [Group G] (A : Type v) [AddCommGroup A] where
  /-- The function of two variables. -/
  toFun : G → G → A
  /-- The cocycle identity. -/
  map_assoc : ∀ g h j, toFun g h + toFun (g * h) j = toFun h j + toFun g (h * j)

namespace GroupTwoCocycle

variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A] {B : Type w} [AddCommGroup B]
  (c : GroupTwoCocycle G A)

instance : CoeFun (GroupTwoCocycle G A) fun _ => G → G → A := ⟨toFun⟩

/-- A cocycle is constant on the first axis. -/
theorem one_left (g : G) : c 1 g = c 1 1 := by
  have h := c.map_assoc 1 1 g
  simp only [one_mul] at h
  exact (add_right_cancel (h.trans (add_comm _ _))).symm

/-- A cocycle is constant on the second axis. -/
theorem one_right (g : G) : c g 1 = c 1 1 := by
  have h := c.map_assoc g 1 1
  simp only [mul_one] at h
  exact add_right_cancel h

/-- The image of a cocycle under a homomorphism of coefficients. -/
def comp (f : A →+ B) : GroupTwoCocycle G B where
  toFun g h := f (c g h)
  map_assoc g h j := by simpa only [map_add] using congrArg f (c.map_assoc g h j)

@[simp] theorem comp_apply (f : A →+ B) (g h : G) : c.comp f g h = f (c g h) := rfl

/-- The central extension of a two-cocycle. -/
@[ext]
structure Ext (c : GroupTwoCocycle G A) where
  /-- The component in the coefficients. -/
  val : A
  /-- The component in the group. -/
  base : G

namespace Ext

variable {c}

instance : One (Ext c) := ⟨⟨-c 1 1, 1⟩⟩

instance : Mul (Ext c) := ⟨fun x y => ⟨x.val + y.val + c x.base y.base, x.base * y.base⟩⟩

instance : Inv (Ext c) := ⟨fun x => ⟨-x.val - c x.base⁻¹ x.base - c 1 1, x.base⁻¹⟩⟩

@[simp] theorem one_val : (1 : Ext c).val = -c 1 1 := rfl

@[simp] theorem one_base : (1 : Ext c).base = 1 := rfl

@[simp] theorem mul_val (x y : Ext c) : (x * y).val = x.val + y.val + c x.base y.base := rfl

@[simp] theorem mul_base (x y : Ext c) : (x * y).base = x.base * y.base := rfl

@[simp] theorem inv_val (x : Ext c) : x⁻¹.val = -x.val - c x.base⁻¹ x.base - c 1 1 := rfl

@[simp] theorem inv_base (x : Ext c) : x⁻¹.base = x.base⁻¹ := rfl

instance : Group (Ext c) :=
  Group.ofLeftAxioms
    (fun x y z => by
      refine Ext.ext ?_ (mul_assoc _ _ _)
      simp only [mul_val, mul_base]
      calc x.val + y.val + c x.base y.base + z.val + c (x.base * y.base) z.base
          = x.val + y.val + z.val + (c x.base y.base + c (x.base * y.base) z.base) := by abel
        _ = _ := by rw [c.map_assoc]; abel)
    (fun x => by
      refine Ext.ext ?_ (one_mul _)
      simp only [mul_val, one_val, one_base, c.one_left]
      abel)
    (fun x => by
      refine Ext.ext ?_ (inv_mul_cancel _)
      simp only [mul_val, inv_val, inv_base, one_val]
      abel)

/-- The projection onto the group. -/
def proj (c : GroupTwoCocycle G A) : Ext c →* G where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem proj_apply (x : Ext c) : proj c x = x.base := rfl

/-- The projection is onto. -/
theorem proj_surjective : Function.Surjective (proj c) := fun g => ⟨⟨0, g⟩, rfl⟩

/-- The kernel of the projection is central. -/
theorem ker_proj_le_center : (proj c).ker ≤ Subgroup.center (Ext c) := fun z hz => by
  have hz' : z.base = 1 := hz
  refine Subgroup.mem_center_iff.2 fun x => Ext.ext ?_ ?_ <;>
    simp [hz', c.one_left, c.one_right, add_comm x.val]

/-- The value of an element over one: the isomorphism of the kernel with the coefficients. -/
def fiber (x : Ext c) : A := x.val + c 1 1

/-- The fibre value is additive on the kernel. -/
theorem fiber_mul {x y : Ext c} (hx : x.base = 1) (hy : y.base = 1) :
    fiber (x * y) = fiber x + fiber y := by
  simp only [fiber, mul_val, hx, hy]
  abel

/-- The fibre values on the kernel, as a homomorphism. -/
def fiberHom (c : GroupTwoCocycle G A) : (proj c).ker →* Multiplicative A where
  toFun x := Multiplicative.ofAdd (fiber x.1)
  map_one' := by
    rw [← ofAdd_zero]
    exact congrArg Multiplicative.ofAdd (neg_add_cancel _)
  map_mul' x y := by
    rw [← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (fiber_mul x.2 y.2)

/-- An element over one with fibre value zero is one. -/
theorem eq_one_iff_fiber {x : Ext c} (hx : x.base = 1) : x = 1 ↔ fiber x = 0 :=
  ⟨fun h => by rw [h]; exact neg_add_cancel _,
    fun h => Ext.ext (eq_neg_of_add_eq_zero_left h) hx⟩

variable (c) in
/-- A homomorphism of coefficients gives one of the extensions. -/
def map (f : A →+ B) : Ext c →* Ext (c.comp f) where
  toFun x := ⟨f x.val, x.base⟩
  map_one' := Ext.ext (by simp) rfl
  map_mul' x y := Ext.ext (by simp) rfl

@[simp] theorem map_val (f : A →+ B) (x : Ext c) : (map c f x).val = f x.val := rfl

@[simp] theorem map_base (f : A →+ B) (x : Ext c) : (map c f x).base = x.base := rfl

/-- Fibre values follow the homomorphism of coefficients. -/
theorem fiber_map (f : A →+ B) (x : Ext c) : fiber (map c f x) = f (fiber x) := by
  simp [fiber]

end Ext

/-- **Coboundary criterion.** If a subgroup of the extension maps onto the group and its fibre
values over one lie in `Z`, the cocycle is a coboundary modulo `Z`. -/
theorem exists_primitive (S : Subgroup (Ext c)) (hS : ∀ g, ∃ x ∈ S, x.base = g) (Z : AddSubgroup A)
    (hZ : ∀ x ∈ S, x.base = 1 → Ext.fiber x ∈ Z) :
    ∃ b : G → A, ∀ g h, c g h - (b g + b h - b (g * h)) ∈ Z := by
  choose s hsS hs using hS
  refine ⟨fun g => -(s g).val, fun g h => ?_⟩
  have hmem : s g * s h * (s (g * h))⁻¹ ∈ S := mul_mem (mul_mem (hsS g) (hsS h)) (inv_mem (hsS _))
  have hbase : (s g * s h * (s (g * h))⁻¹).base = 1 := by simp [hs]
  convert hZ _ hmem hbase using 1
  have e := congrArg Ext.val (inv_mul_cancel_right (s g * s h) (s (g * h)))
  clear hmem
  generalize s g * s h * (s (g * h))⁻¹ = X at hbase e ⊢
  simp only [Ext.mul_val, hbase, c.one_left, hs] at e
  simp only [Ext.fiber]
  calc c g h - (-(s g).val + -(s h).val - -(s (g * h)).val)
      = (s g).val + (s h).val + c g h - (s (g * h)).val := by abel
    _ = _ := by rw [← e]; abel

end GroupTwoCocycle
