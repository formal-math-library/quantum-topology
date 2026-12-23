import Canon.Lemmas.GarsideBaxter.Garside.GermGroup
import Mathlib.Tactic.Group

/-!
# The germ of a balanced lattice interval

In a group with a subadditive length, the elements `x` with `ℓ x + ℓ (x⁻¹ Δ) = ℓ Δ`, multiplied
when their lengths add, form a germ when the interval is balanced, a Garside germ when two of
its elements have a greatest common lower bound.

* `GarsideBaxter.BalancedInterval.belowSet`: the interval.
* `GarsideBaxter.BalancedInterval.toPreGerm`: its germ.
* `GarsideBaxter.LengthGerm.toGerm`: the Garside germ, when meets exist.
-/

namespace GarsideBaxter

/-- A balanced interval `[1, Δ]` of a group for a length. -/
structure BalancedInterval (W : Type*) [_root_.Group W] where
  /-- The length. -/
  len : W → ℕ
  /-- The top of the interval. -/
  delta : W
  len_one : len 1 = 0
  eq_one : ∀ {x}, len x = 0 → x = 1
  mul_le : ∀ x y, len (x * y) ≤ len x + len y
  balanced : ∀ x, len x + len (x⁻¹ * delta) = len delta ↔
    len (delta * x⁻¹) + len x = len delta

/-- A balanced lattice interval `[1, Δ]` of a group for a length. -/
structure LengthGerm (W : Type*) [_root_.Group W] extends BalancedInterval W where
  exists_meet : ∀ a b, len a + len (a⁻¹ * delta) = len delta →
    len b + len (b⁻¹ * delta) = len delta →
    ∃ d, len d + len (d⁻¹ * a) = len a ∧ len d + len (d⁻¹ * b) = len b ∧
      ∀ e, len e + len (e⁻¹ * a) = len a → len e + len (e⁻¹ * b) = len b →
        len e + len (e⁻¹ * d) = len d

namespace BalancedInterval

variable {W : Type*} [_root_.Group W] (I : BalancedInterval W)

/-- The interval. -/
def belowSet : Set W := {x | I.len x + I.len (x⁻¹ * I.delta) = I.len I.delta}

/-- The inequality dual to subadditivity. -/
theorem len_le_add (x y : W) : I.len y ≤ I.len x + I.len (x⁻¹ * y) := by
  simpa using I.mul_le x (x⁻¹ * y)

variable {I}

/-- A left part of an element of the interval is in the interval. -/
theorem mem_belowSet_of_left {x y : W} (hy : y ∈ I.belowSet)
    (h : I.len x + I.len (x⁻¹ * y) = I.len y) : x ∈ I.belowSet := by
  refine le_antisymm ?_ (I.len_le_add x I.delta)
  have h' := I.mul_le (x⁻¹ * y) (y⁻¹ * I.delta)
  rw [show x⁻¹ * y * (y⁻¹ * I.delta) = x⁻¹ * I.delta by group] at h'
  have : I.len y + I.len (y⁻¹ * I.delta) = I.len I.delta := hy
  omega

/-- A right part of an element of the interval is in the interval. -/
theorem mem_belowSet_of_right {a b : W} (hc : a * b ∈ I.belowSet)
    (h : I.len a + I.len b = I.len (a * b)) : b ∈ I.belowSet := by
  refine (I.balanced b).2 (le_antisymm ?_ ?_)
  · have h' := I.mul_le (I.delta * (a * b)⁻¹) a
    rw [show I.delta * (a * b)⁻¹ * a = I.delta * b⁻¹ by group] at h'
    have := (I.balanced (a * b)).1 hc
    omega
  · simpa using I.mul_le (I.delta * b⁻¹) b

variable (I)

/-- The top is in the interval. -/
theorem delta_mem : I.delta ∈ I.belowSet := by simp [belowSet, I.len_one]

/-- The identity is in the interval. -/
theorem one_mem : (1 : W) ∈ I.belowSet := by simp [belowSet, I.len_one]

/-- The germ of a balanced interval. -/
def toPreGerm : PreGerm I.belowSet where
  one := ⟨1, I.one_mem⟩
  top := ⟨I.delta, I.delta_mem⟩
  len x := I.len x
  IsMul a b c := (a : W) * b = c ∧ I.len a + I.len b = I.len (c : W)
  unique h h' := Subtype.ext (h.1.symm.trans h'.1)
  cancel_left h h' := Subtype.ext (mul_left_cancel (h.1.trans h'.1.symm))
  cancel_right h h' := Subtype.ext (mul_right_cancel (h.1.trans h'.1.symm))
  one_isMul a := ⟨one_mul _, by simp [I.len_one]⟩
  isMul_one a := ⟨mul_one _, by simp [I.len_one]⟩
  assoc {a b c d} := by
    constructor
    · rintro ⟨ab, ⟨h1, l1⟩, h2, l2⟩
      have hd : (a : W) * ((b : W) * c) = d := by rw [← mul_assoc, h1, h2]
      have u := I.mul_le a ((b : W) * c)
      have v := I.mul_le (b : W) c
      rw [hd] at u
      refine ⟨⟨_, mem_belowSet_of_right (a := (a : W)) (hd.symm ▸ d.2) ?_⟩, ⟨rfl, ?_⟩, hd, ?_⟩
      · rw [hd]; omega
      · change _ = I.len ((b : W) * c); omega
      · change _ + I.len ((b : W) * c) = _; omega
    · rintro ⟨bc, ⟨h1, l1⟩, h2, l2⟩
      have hd : (a : W) * b * c = d := by rw [mul_assoc, h1, h2]
      have u := I.mul_le ((a : W) * b) c
      have v := I.mul_le (a : W) b
      rw [hd] at u
      refine ⟨⟨_, mem_belowSet_of_left (y := (d : W)) d.2 ?_⟩, ⟨rfl, ?_⟩, hd, ?_⟩
      · rw [← hd, inv_mul_cancel_left, hd]; omega
      · change _ = I.len ((a : W) * b); omega
      · change I.len ((a : W) * b) + _ = _; omega
  len_add h := h.2.symm
  eq_one h := Subtype.ext (I.eq_one h)
  exists_rc a := ⟨⟨(a : W)⁻¹ * I.delta, mem_belowSet_of_right (a := (a : W))
    (by simp [I.delta_mem]) (by rw [mul_inv_cancel_left]; exact a.2)⟩, mul_inv_cancel_left _ _, a.2⟩
  exists_lc a := by
    have h := (I.balanced a).1 a.2
    exact ⟨⟨I.delta * (a : W)⁻¹, mem_belowSet_of_left I.delta_mem (by simpa using h)⟩,
      inv_mul_cancel_right _ _, h⟩

end BalancedInterval

namespace LengthGerm

open BalancedInterval

variable {W : Type*} [_root_.Group W] (I : LengthGerm W)

/-- The germ of a balanced lattice interval. -/
def toGerm : GarsideGerm I.belowSet where
  toPreGerm := I.toPreGerm
  exists_meet a b := by
    obtain ⟨d, hda, hdb, hd⟩ := I.exists_meet a b a.2 b.2
    have hdm := mem_belowSet_of_left a.2 hda
    refine ⟨⟨d, hdm⟩, ⟨⟨d⁻¹ * a, ?_⟩, mul_inv_cancel_left _ _, hda⟩,
      ⟨⟨d⁻¹ * b, ?_⟩, mul_inv_cancel_left _ _, hdb⟩, ?_⟩
    · exact mem_belowSet_of_right (a := d) (by simp) (by simpa using hda)
    · exact mem_belowSet_of_right (a := d) (by simp) (by simpa using hdb)
    rintro e ⟨x, hx, hxl⟩ ⟨y, hy, hyl⟩
    have h := hd e (by rw [← hx, inv_mul_cancel_left, hx]; exact hxl)
      (by rw [← hy, inv_mul_cancel_left, hy]; exact hyl)
    exact ⟨⟨(e : W)⁻¹ * d, mem_belowSet_of_right (a := (e : W)) (by simpa using hdm)
      (by simpa using h)⟩, mul_inv_cancel_left _ _, h⟩

end LengthGerm

end GarsideBaxter
