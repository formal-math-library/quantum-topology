/-
The cord ring of a group with a pair of commuting elements.
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The cord ring of a peripheral pair

A knot has its group `G` and, after a choice of a base point near it, the homomorphism `t` from
`ℤ × ℤ` to `G` that sends `(i, j)` to `l ^ i * m ^ j`.  A cord from the knot to itself is an element
of `G`, and words in cords and classes of the torus obey the relation that a cord which is pulled
across the knot changes by a product of two cords.  So the ring of these words is the sum of the
two group rings with the product `(x, y) (x', y') = (x x', x y' + y x' + y (1 - m) y')`, modulo the
pairs `((1 - m) x, -x)`.

The ring acts from the left and from the right on `ℤ[G]`, the cords between the knot and a point
off it, and two such cords that meet at the point give the cord `(0, a b)`.

## Main definitions

* `KnotContact.Cord.PairRing t`: the sum of the two group rings with its product.
* `KnotContact.Cord.CordRing t`: the quotient.
* `KnotContact.Cord.PairRing.leftHom`, `KnotContact.Cord.PairRing.rightHom`: the two maps to the
  group ring.
-/

noncomputable section

namespace KnotContact.Cord

variable {G : Type*} [Group G] (t : Multiplicative (ℤ × ℤ) →* G)

/-- The group ring of the torus. -/
abbrev TorusRing : Type := MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))

/-- The map of the group ring of the torus to the group ring. -/
abbrev torusMap : TorusRing →+* MonoidAlgebra ℤ G :=
  MonoidAlgebra.mapDomainRingHom ℤ t

/-- The element `1 - m` of the group ring of the torus. -/
def gap : TorusRing :=
  1 - MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (0, 1))

theorem torusMap_mul_comm (x y : TorusRing) :
    torusMap t x * torusMap t y = torusMap t y * torusMap t x := by
  rw [← map_mul, mul_comm, map_mul]

/-- The sum of the group ring of the torus and the group ring. -/
def PairRing (_ : Multiplicative (ℤ × ℤ) →* G) : Type _ := TorusRing × MonoidAlgebra ℤ G

namespace PairRing

instance : AddCommGroup (PairRing t) := inferInstanceAs (AddCommGroup (TorusRing × _))

variable {t}

@[ext]
theorem ext {a b : PairRing t} (h : a.1 = b.1) (h' : a.2 = b.2) : a = b := Prod.ext h h'

/-- The product `(x, y) (x', y') = (x x', x y' + y x' + y (1 - m) y')`. -/
instance : Mul (PairRing t) :=
  ⟨fun a b => (a.1 * b.1,
    torusMap t a.1 * b.2 + a.2 * torusMap t b.1 + a.2 * torusMap t gap * b.2)⟩

instance : One (PairRing t) := ⟨((1 : TorusRing), (0 : MonoidAlgebra ℤ G))⟩

@[simp] theorem add_fst (a b : PairRing t) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem add_snd (a b : PairRing t) : (a + b).2 = a.2 + b.2 := rfl
@[simp] theorem zero_fst : (0 : PairRing t).1 = 0 := rfl
@[simp] theorem zero_snd : (0 : PairRing t).2 = 0 := rfl
@[simp] theorem neg_fst (a : PairRing t) : (-a).1 = -a.1 := rfl
@[simp] theorem neg_snd (a : PairRing t) : (-a).2 = -a.2 := rfl
@[simp] theorem one_fst : (1 : PairRing t).1 = 1 := rfl
@[simp] theorem one_snd : (1 : PairRing t).2 = 0 := rfl
@[simp] theorem mul_fst (a b : PairRing t) : (a * b).1 = a.1 * b.1 := rfl

theorem mul_snd (a b : PairRing t) : (a * b).2 =
    torusMap t a.1 * b.2 + a.2 * torusMap t b.1 + a.2 * torusMap t gap * b.2 := rfl

instance : Ring (PairRing t) where
  left_distrib a b c := by ext1 <;> simp only [mul_fst, add_fst, mul_snd, add_snd, map_add] <;>
    noncomm_ring
  right_distrib a b c := by ext1 <;> simp only [mul_fst, add_fst, mul_snd, add_snd, map_add] <;>
    noncomm_ring
  zero_mul a := by ext1 <;> simp [mul_snd]
  mul_zero a := by ext1 <;> simp [mul_snd]
  mul_assoc a b c := by
    ext1
    · simp only [mul_fst, mul_assoc]
    · have h : torusMap t b.1 * (torusMap t gap * c.2) =
          torusMap t gap * (torusMap t b.1 * c.2) := by
        rw [← mul_assoc, torusMap_mul_comm, mul_assoc]
      simp only [mul_snd, mul_fst, map_mul, mul_add, add_mul, mul_assoc, h]
      abel
  one_mul a := by ext1 <;> simp [mul_snd]
  mul_one a := by ext1 <;> simp [mul_snd]
  sub_eq_add_neg := sub_eq_add_neg
  neg_add_cancel := neg_add_cancel
  zsmul := zsmulRec

variable (t)

/-- The map to the group ring by which the pairs act from the left on the cords that end at a point
off the knot. -/
def leftHom : PairRing t →+* MonoidAlgebra ℤ G where
  toFun a := torusMap t a.1 + a.2 * torusMap t gap
  map_one' := by simp
  map_mul' a b := by
    have h : torusMap t gap * torusMap t b.1 = torusMap t b.1 * torusMap t gap :=
      torusMap_mul_comm t _ _
    simp only [mul_snd, mul_fst, map_mul, mul_add, add_mul, mul_assoc, h]
    abel
  map_zero' := by simp
  map_add' a b := by simp only [add_fst, add_snd, map_add, add_mul]; abel

/-- The map to the group ring by which the pairs act from the right on the cords that begin at a
point off the knot. -/
def rightHom : PairRing t →+* MonoidAlgebra ℤ G where
  toFun a := torusMap t a.1 + torusMap t gap * a.2
  map_one' := by simp
  map_mul' a b := by
    have h : torusMap t a.1 * (torusMap t gap * b.2) = torusMap t gap * (torusMap t a.1 * b.2) := by
      rw [← mul_assoc, torusMap_mul_comm, mul_assoc]
    simp only [mul_snd, mul_fst, map_mul, mul_add, add_mul, mul_assoc, h]
    abel
  map_zero' := by simp
  map_add' a b := by simp only [add_fst, add_snd, map_add, mul_add]; abel

/-- The ideal of the pairs `((1 - m) x, -x)`. -/
def relations : TwoSidedIdeal (PairRing t) :=
  .mk' {a : PairRing t | ∃ x : TorusRing, a.1 = gap * x ∧ a.2 = -torusMap t x}
    ⟨0, by rw [zero_fst, mul_zero], by rw [zero_snd, map_zero, neg_zero]⟩
    (fun {a b} ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x + y, by rw [add_fst, hx, hy, mul_add],
      by rw [add_snd, hx', hy', map_add, neg_add]⟩)
    (fun {a} ⟨x, hx, hx'⟩ => ⟨-x, by rw [neg_fst, hx, mul_neg], by rw [neg_snd, hx', map_neg]⟩)
    (fun {a b} ⟨x, hx, hx'⟩ => ⟨a.1 * x, by rw [mul_fst, hx]; ring, by
      rw [mul_snd, hx, hx', map_mul, map_mul]; noncomm_ring⟩)
    (fun {a b} ⟨x, hx, hx'⟩ => ⟨x * b.1, by rw [mul_fst, hx]; ring, by
      rw [mul_snd, hx, hx', map_mul, map_mul, torusMap_mul_comm t gap x]; noncomm_ring⟩)

theorem mem_relations {a : PairRing t} :
    a ∈ relations t ↔ ∃ x : TorusRing, a.1 = gap * x ∧ a.2 = -torusMap t x :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem leftHom_eq_zero {a : PairRing t} (h : a ∈ relations t) : leftHom t a = 0 := by
  obtain ⟨x, hx, hx'⟩ := (mem_relations t).1 h
  show torusMap t a.1 + a.2 * torusMap t gap = 0
  rw [hx, hx', map_mul, torusMap_mul_comm]
  noncomm_ring

theorem rightHom_eq_zero {a : PairRing t} (h : a ∈ relations t) : rightHom t a = 0 := by
  obtain ⟨x, hx, hx'⟩ := (mem_relations t).1 h
  show torusMap t a.1 + torusMap t gap * a.2 = 0
  rw [hx, hx', map_mul]
  noncomm_ring

end PairRing

/-- The cord ring: the pairs modulo the pairs `((1 - m) x, -x)`. -/
abbrev CordRing : Type _ := (PairRing.relations t).ringCon.Quotient

end KnotContact.Cord

end
