/-
Square matrices of a ring and two modules.
-/
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Matrices of a ring and two modules

A ring, a left module and a right module are the entries of square matrices with integers in the
last place.  In such matrices a word in chords has its value in the place that its ends give.

## Main definitions

* `KnotContact.TripleMatrix R M N`: the ring of these matrices.
* `KnotContact.TripleMatrix.piece s t k`: the matrices with one entry, by its place and its degree.
* `KnotContact.TripleMatrix.unitAt`, `KnotContact.TripleMatrix.classes`: diagonal matrices.
-/

open MulOpposite

noncomputable section

namespace KnotContact

/-- Square matrices with the ring `R` and the integers on the diagonal, the left module `M` above it
and the right module `N` beneath it.  Products of `M` and `N` are zero. -/
@[ext]
structure TripleMatrix (R M N : Type) where
  /-- The entry in the ring. -/
  ring : R
  /-- The entry in the left module. -/
  left : M
  /-- The entry in the right module. -/
  right : N
  /-- The integral entry. -/
  point : ℤ

namespace TripleMatrix

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]

instance : Zero (TripleMatrix R M N) := ⟨0, 0, 0, 0⟩

instance : Add (TripleMatrix R M N) :=
  ⟨fun a b => ⟨a.ring + b.ring, a.left + b.left, a.right + b.right, a.point + b.point⟩⟩

instance : Neg (TripleMatrix R M N) := ⟨fun a => ⟨-a.ring, -a.left, -a.right, -a.point⟩⟩

instance : Ring (TripleMatrix R M N) where
  one := ⟨1, 0, 0, 1⟩
  mul a b := ⟨a.ring * b.ring, a.ring • b.left + b.point • a.left,
    op b.ring • a.right + a.point • b.right, a.point * b.point⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := TripleMatrix.ext (add_assoc ..) (add_assoc ..) (add_assoc ..) (add_assoc ..)
  zero_add _ := TripleMatrix.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := TripleMatrix.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := TripleMatrix.ext (add_comm ..) (add_comm ..) (add_comm ..) (add_comm ..)
  neg_add_cancel _ := TripleMatrix.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _)
  zero_mul a := TripleMatrix.ext (zero_mul _)
    (show (0 : R) • a.left + a.point • (0 : M) = 0 by simp)
    (show op a.ring • (0 : N) + (0 : ℤ) • a.right = 0 by simp) (zero_mul _)
  mul_zero a := TripleMatrix.ext (mul_zero _)
    (show a.ring • (0 : M) + (0 : ℤ) • a.left = 0 by simp)
    (show op (0 : R) • a.right + a.point • (0 : N) = 0 by simp) (mul_zero _)
  one_mul a := TripleMatrix.ext (one_mul _)
    (show (1 : R) • a.left + a.point • (0 : M) = a.left by simp)
    (show op a.ring • (0 : N) + (1 : ℤ) • a.right = a.right by simp) (one_mul _)
  mul_one a := TripleMatrix.ext (mul_one _)
    (show a.ring • (0 : M) + (1 : ℤ) • a.left = a.left by simp)
    (show op (1 : R) • a.right + a.point • (0 : N) = a.right by simp) (mul_one _)
  left_distrib a b c := TripleMatrix.ext (mul_add ..)
    (show a.ring • (b.left + c.left) + (b.point + c.point) • a.left =
      a.ring • b.left + b.point • a.left + (a.ring • c.left + c.point • a.left) by
        rw [smul_add, add_smul, add_add_add_comm])
    (show op (b.ring + c.ring) • a.right + a.point • (b.right + c.right) =
      op b.ring • a.right + a.point • b.right + (op c.ring • a.right + a.point • c.right) by
        rw [op_add, smul_add, add_smul, add_add_add_comm]) (mul_add ..)
  right_distrib a b c := TripleMatrix.ext (add_mul ..)
    (show (a.ring + b.ring) • c.left + c.point • (a.left + b.left) =
      a.ring • c.left + c.point • a.left + (b.ring • c.left + c.point • b.left) by
        rw [smul_add, add_smul, add_add_add_comm])
    (show op c.ring • (a.right + b.right) + (a.point + b.point) • c.right =
      op c.ring • a.right + a.point • c.right + (op c.ring • b.right + b.point • c.right) by
        rw [smul_add, add_smul, add_add_add_comm]) (add_mul ..)
  mul_assoc a b c := TripleMatrix.ext (mul_assoc ..)
    (show (a.ring * b.ring) • c.left + c.point • (a.ring • b.left + b.point • a.left) =
      a.ring • (b.ring • c.left + c.point • b.left) + (b.point * c.point) • a.left by
        simp only [smul_add, mul_smul, smul_comm c.point, add_assoc])
    (show op c.ring • (op b.ring • a.right + a.point • b.right) + (a.point * b.point) • c.right =
      op (b.ring * c.ring) • a.right + a.point • (op c.ring • b.right + b.point • c.right) by
        simp only [smul_add, mul_smul, op_mul, smul_comm a.point, add_assoc]) (mul_assoc ..)

theorem ring_zsmul (r : ℤ) (a : TripleMatrix R M N) : (r • a).ring = r • a.ring :=
  map_zsmul (AddMonoidHom.mk' ring fun _ _ => rfl) r a

theorem right_zsmul (r : ℤ) (a : TripleMatrix R M N) : (r • a).right = r • a.right :=
  map_zsmul (AddMonoidHom.mk' right fun _ _ => rfl) r a

@[simp] theorem ring_mul (a b : TripleMatrix R M N) : (a * b).ring = a.ring * b.ring := rfl

@[simp] theorem left_mul (a b : TripleMatrix R M N) :
    (a * b).left = a.ring • b.left + b.point • a.left := rfl

@[simp] theorem right_mul (a b : TripleMatrix R M N) :
    (a * b).right = op b.ring • a.right + a.point • b.right := rfl

@[simp] theorem point_mul (a b : TripleMatrix R M N) : (a * b).point = a.point * b.point := rfl

/-- The matrices between `s` and `t` of degree `k`: those with no entry but that in the ring if both
hold, in the left module if `s` alone does, in the right module, which has degree one, if `t` alone
does, and the integral one if neither does. -/
def piece (s t : Prop) (k : ℕ) : AddSubgroup (TripleMatrix R M N) where
  carrier := {a | (¬(s ∧ t ∧ k = 0) → a.ring = 0) ∧ (¬(s ∧ ¬t ∧ k = 0) → a.left = 0) ∧
    (¬(¬s ∧ t ∧ k = 1) → a.right = 0) ∧ (¬(¬s ∧ ¬t ∧ k = 0) → a.point = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  add_mem' ha hb :=
    ⟨fun h => (congrArg₂ (· + ·) (ha.1 h) (hb.1 h)).trans (add_zero _),
      fun h => (congrArg₂ (· + ·) (ha.2.1 h) (hb.2.1 h)).trans (add_zero _),
      fun h => (congrArg₂ (· + ·) (ha.2.2.1 h) (hb.2.2.1 h)).trans (add_zero _),
      fun h => (congrArg₂ (· + ·) (ha.2.2.2 h) (hb.2.2.2 h)).trans (add_zero _)⟩
  neg_mem' ha := ⟨fun h => neg_eq_zero.2 (ha.1 h), fun h => neg_eq_zero.2 (ha.2.1 h),
    fun h => neg_eq_zero.2 (ha.2.2.1 h), fun h => neg_eq_zero.2 (ha.2.2.2 h)⟩

theorem mul_mem_piece {s u t : Prop} {k l : ℕ} {a b : TripleMatrix R M N} (ha : a ∈ piece s u k)
    (hb : b ∈ piece u t l) : a * b ∈ piece s t (k + l) := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨g1, g2, g3, g4⟩ := hb
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · by_cases s <;> by_cases u <;> by_cases t <;> by_cases k = 0 <;> by_cases l = 0 <;> simp_all

variable {s t : Prop} {k : ℕ} {a : TripleMatrix R M N}

open Classical in
/-- The unit of the matrices that begin and end at `s`. -/
def unitAt (s : Prop) : TripleMatrix R M N := ⟨if s then 1 else 0, 0, 0, if s then 0 else 1⟩

theorem unitAt_mul (ha : a ∈ piece s t k) : unitAt s * a = a := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  by_cases s <;> by_cases t <;> ext <;> simp_all [unitAt]

theorem mul_unitAt (ha : a ∈ piece s t k) : a * unitAt t = a := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  by_cases s <;> by_cases t <;> ext <;> simp_all [unitAt]

theorem ring_mul_unitAt (ht : t) : (a * unitAt t).ring = a.ring := by
  simp [unitAt, ht]

theorem left_mul_unitAt (ht : ¬t) : (a * unitAt t).left = a.left := by
  simp [unitAt, ht]

theorem right_mul_unitAt (ht : t) : (a * unitAt t).right = a.right := by
  simp [unitAt, ht]

/-- The classes of the torus as diagonal matrices. -/
def classes (g : Multiplicative (ℤ × ℤ) →* R) :
    Multiplicative (ℤ × ℤ) →* TripleMatrix R M N where
  toFun γ := ⟨g γ, 0, 0, 1⟩
  map_one' := by rw [map_one]; rfl
  map_mul' γ δ := by ext <;> simp

variable (g : Multiplicative (ℤ × ℤ) →* R)

theorem classes_mul_unitAt (γ : Multiplicative (ℤ × ℤ)) :
    classes g γ * unitAt s = unitAt (M := M) (N := N) s * classes g γ := by
  by_cases s <;> ext <;> simp_all [unitAt, classes]

theorem classes_mul_unitAt_mem (γ : Multiplicative (ℤ × ℤ)) :
    classes g γ * unitAt s ∈ piece (M := M) (N := N) s s 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    by_cases s <;> simp_all [unitAt, classes]

theorem classes_mul_mem (γ : Multiplicative (ℤ × ℤ)) (ha : a ∈ piece s t k) :
    classes g γ * a ∈ piece s t k := by
  have h := mul_mem_piece (classes_mul_unitAt_mem (s := s) g γ) ha
  rwa [mul_assoc, unitAt_mul ha, zero_add] at h

theorem mul_classes_mem (γ : Multiplicative (ℤ × ℤ)) (ha : a ∈ piece s t k) :
    a * classes g γ ∈ piece s t k := by
  have h := mul_mem_piece ha (classes_mul_unitAt_mem (s := t) g γ)
  rwa [classes_mul_unitAt, ← mul_assoc, mul_unitAt ha, add_zero] at h

end TripleMatrix

end KnotContact

end
