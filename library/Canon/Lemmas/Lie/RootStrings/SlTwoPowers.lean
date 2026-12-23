import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Powers of raising and lowering operators

Let `e`, `f` and `h` be elements of a ring with the relations of an `sl₂`-triple. On vectors of
weight `a - k` the operators `e ^ k * f ^ a` and `f ^ a * e ^ k` agree.
-/

namespace RootStrings

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V] {e f h : A}

/-- The weight of a power of a weight vector of the ring applied to a weight vector. -/
theorem weight_pow_smul {x : A} {c : ℤ} (hx : h * x - x * h = c • x) {v : V} {a : ℤ}
    (hv : h • v = a • v) (k : ℕ) : h • x ^ k • v = (a + k * c) • x ^ k • v := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', mul_smul, ← mul_smul h x, sub_eq_iff_eq_add'.1 hx, add_smul, mul_smul, ih,
      smul_comm x, smul_assoc]
    generalize x • x ^ k • v = w
    push_cast
    module

/-- The failure of a power of the raising operator to commute with the lowering operator. -/
theorem pow_raise_lower (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : ℤ) • e) {v : V}
    {c : ℤ} (hv : h • v = c • v) (k : ℕ) :
    e ^ (k + 1) • f • v = f • e ^ (k + 1) • v + ((k + 1) * (c + k)) • e ^ k • v := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_smul, ← mul_smul, sub_eq_iff_eq_add'.1 hef, add_smul,
      mul_smul, hv]
    simp
  | succ k ih =>
    rw [pow_succ', mul_smul, ih, smul_add, ← mul_smul e f, sub_eq_iff_eq_add'.1 hef, add_smul,
      mul_smul, ← mul_smul e (e ^ (k + 1)), ← pow_succ', weight_pow_smul hhe hv, smul_comm e,
      ← mul_smul e (e ^ k), ← pow_succ']
    generalize e ^ (k + 1) • v = w
    generalize f • e ^ (k + 1 + 1) • v = u
    push_cast
    module

/-- The Casimir element of an `sl₂`-triple, multiplied by four. -/
def casimir (e f h : A) : A := (4 : ℤ) • (f * e) + h * h + (2 : ℤ) • h

theorem casimir_eq (hef : e * f - f * e = h) :
    casimir e f h = (4 : ℤ) • (e * f) + h * h + (-2 : ℤ) • h := by
  rw [casimir, sub_eq_iff_eq_add'.1 hef]
  module

theorem casimir_commute_raise (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : ℤ) • e) :
    Commute (casimir e f h) e := by
  have h1 : casimir e f h * e - e * casimir e f h =
      (-4 : ℤ) • ((e * f - f * e) * e) + h * (h * e - e * h) + (h * e - e * h) * h +
        (2 : ℤ) • (h * e - e * h) := by
    rw [casimir]
    noncomm_ring
  have h2 : (-4 : ℤ) • (h * e) + h * ((2 : ℤ) • e) + (2 : ℤ) • e * h + (2 : ℤ) • (2 : ℤ) • e =
      (-2 : ℤ) • (h * e - e * h) + (4 : ℤ) • e := by noncomm_ring
  rw [hef, hhe, h2, hhe, smul_smul, ← add_smul] at h1
  exact sub_eq_zero.1 (h1.trans (zero_smul ℤ e))

theorem casimir_commute_lower (hef : e * f - f * e = h) (hhf : h * f - f * h = (-2 : ℤ) • f) :
    Commute (casimir e f h) f := by
  have h1 : casimir e f h * f - f * casimir e f h =
      (4 : ℤ) • (f * (e * f - f * e)) + h * (h * f - f * h) + (h * f - f * h) * h +
        (2 : ℤ) • (h * f - f * h) := by
    rw [casimir]
    noncomm_ring
  have h2 : (4 : ℤ) • (f * h) + h * ((-2 : ℤ) • f) + (-2 : ℤ) • f * h + (2 : ℤ) • (-2 : ℤ) • f =
      (-2 : ℤ) • (h * f - f * h) + (-4 : ℤ) • f := by noncomm_ring
  rw [hef, hhf, h2, hhf, smul_smul, ← add_smul] at h1
  exact sub_eq_zero.1 (h1.trans (zero_smul ℤ f))

/-- On vectors of weight `a - k` the `k`-th power of the raising operator commutes with the `a`-th
power of the lowering operator. -/
theorem pow_raise_pow_lower [IsAddTorsionFree V] (hef : e * f - f * e = h)
    (hhe : h * e - e * h = (2 : ℤ) • e) (hhf : h * f - f * h = (-2 : ℤ) • f) (a : ℕ) :
    ∀ (k : ℕ) (v : V), h • v = ((a : ℤ) - k) • v → e ^ k • f ^ a • v = f ^ a • e ^ k • v := by
  have key (x : A) (v : V) {c : ℤ} (hv : h • v = c • v) {s : ℤ} (hs : casimir e f h =
      (4 : ℤ) • x + h * h + s • h) :
      (4 : ℤ) • x • v = casimir e f h • v - (c * (c + s)) • v := by
    rw [hs, add_smul, add_smul, mul_smul h h, hv, smul_comm h, hv, smul_assoc, smul_assoc, hv]
    generalize x • v = w
    module
  induction a with
  | zero => intro k v _; rw [pow_zero, one_smul, one_smul]
  | succ a ih =>
    intro k v hv
    rcases k with _ | k
    · rw [pow_zero, one_smul, one_smul]
    have hv' : h • v = ((a : ℤ) - k) • v := by rw [hv]; push_cast; congr 1; ring
    have h1 := key (e * f) _ (weight_pow_smul hhf hv' a) (casimir_eq hef)
    have h2 := key (f * e) _ (weight_pow_smul hhe hv' k) rfl
    refine smul_right_injective V (show (4 : ℤ) ≠ 0 by decide) ?_
    calc (4 : ℤ) • e ^ (k + 1) • f ^ (a + 1) • v
        = e ^ k • (4 : ℤ) • (e * f) • f ^ a • v := by
          rw [smul_comm (e ^ k), smul_smul, smul_smul, smul_smul, pow_succ e, pow_succ' f]
          noncomm_ring
      _ = f ^ a • (4 : ℤ) • (f * e) • e ^ k • v := by
          rw [h1, h2, smul_sub, smul_sub, ← mul_smul (e ^ k), ← mul_smul (f ^ a),
            ← ((casimir_commute_raise hef hhe).pow_right k).eq,
            ← ((casimir_commute_lower hef hhf).pow_right a).eq, mul_smul (casimir e f h),
            mul_smul (casimir e f h), smul_comm (e ^ k) (_ : ℤ), smul_comm (f ^ a) (_ : ℤ),
            ih k v hv']
          congr 2
          ring
      _ = (4 : ℤ) • f ^ (a + 1) • e ^ (k + 1) • v := by
          rw [smul_comm (f ^ a), smul_smul, smul_smul, smul_smul, pow_succ f, pow_succ' e]
          noncomm_ring

end RootStrings
