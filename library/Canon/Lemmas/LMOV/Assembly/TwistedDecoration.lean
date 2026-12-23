/-
The decoration of a twisted power sum and its exponents.
-/
import Canon.Lemmas.LMOV.Assembly.TwistLimit
import Canon.Lemmas.LMOV.Cable.TorusInsertion

/-!
# Twisted power sums

The twisted power sum on `b` strands is the combination of the idempotents of the shapes `ν` with
the coefficients `χ_ν y ^ (t μ_ν)`, where `μ_ν` has the parity of `b - 1` and `b μ_ν` is twice the
content sum wherever `χ_ν` is not zero.  At the twist `t` it has, under every trace, the value of
the cabled torus braid with the twisted power sum of a divisor of `b` on one bundle.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.mul_twistExponent`: twice the content sum.
* `LMOV.Assembly.blockTrace_components_powerSum`: without twist the block traces are the
  characters.
* `LMOV.Assembly.twisted_eq_sum_torus`: the coefficients are those of the torus insertion.
-/

noncomputable section

namespace LMOV.Assembly

open Finset Congruence HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

/-- The exponent of the twist at the shape `ν` on `b` strands. -/
def twistExponent (b : ℕ) (ν : YoungDiagram) : ℤ :=
  2 * (((b.choose 2 : ℤ) + contentSum ν) / b) - (b - 1)

/-- The exponents have the parity of `b - 1`. -/
theorem two_dvd_twistExponent_sub (b : ℕ) (ν : YoungDiagram) :
    2 ∣ twistExponent b ν - ((b : ℤ) - 1) :=
  ⟨((b.choose 2 : ℤ) + contentSum ν) / b - (b - 1), by rw [twistExponent]; ring⟩

/-- At a shape with a character `b` times the exponent is twice the content sum. -/
theorem mul_twistExponent {b : ℕ} {ν : YoungDiagram} (hν : ν.card = b)
    (h : cycleCharacter b ν ≠ 0) : (b : ℤ) * twistExponent b ν = 2 * contentSum ν := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [cycleCharacter] at h
    · omega⟩
  obtain ⟨q, hq⟩ := Cable.dvd_of_cycleCharacter_ne_zero (k := k) (g := 1) one_pos
    (by rw [hν, mul_one]) (by rwa [mul_one])
  rw [mul_one] at hq
  have hc : 2 * ((k + 1).choose 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact_mod_cast Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one k |>.trans (by rw [mul_comm]))
  rw [twistExponent, hq, Int.mul_ediv_cancel_left _ (by omega)]
  push_cast at hc hq ⊢
  linear_combination (-2) * hq + hc

variable {R : Type*} [CommRing R] {K : Type} [Field K] [CharZero K] (f : R →+* K)
  [DecidableEq YoungDiagram] (s : Rˣ)
  (ht : Admissible (Units.map (f : R →* K) s ^ 2)) (b : ℕ → ℕ)

/-- The idempotents of the shapes of the size of a class. -/
def shapeComponent (c : ℕ) (ν : diagramsOfSize (b c)) : Hk (Units.map (f : R →* K) s) (b c) :=
  Congruence.shapeIdem ht (b c) ν

/-- The characters at the cycle of the size of a class. -/
def cycleCoeff (c : ℕ) (ν : diagramsOfSize (b c)) : K :=
  (cycleCharacter (b c) ν : K)

/-- The exponents of the twist at the shapes. -/
def shapeExponent (c : ℕ) (ν : diagramsOfSize (b c)) : ℤ :=
  twistExponent (b c) ν

omit [CharZero K] in
/-- Without twist the block traces are the characters. -/
theorem blockTrace_components_powerSum (c : ℕ) {μ : YoungDiagram} (hμ : μ.card = b c) :
    Matrix.blockTrace (seminormalRep ht (b c)
      (components (cycleCoeff (K := K) b) (shapeComponent f s ht b) c)) Std.shape μ =
      (cycleCharacter (b c) μ : K) := by
  classical
  have key : ∀ ν : diagramsOfSize (b c),
      Matrix.blockTrace (seminormalRep ht (b c) (shapeComponent f s ht b c ν)) Std.shape μ =
        if μ = ν.1 then 1 else 0 := fun ν => by
    obtain ⟨U, hU, e⟩ := exists_shapeIdem_eq ht (mem_diagramsOfSize.1 ν.2)
    rw [shapeComponent, e, seminormalRep_matUnit ht rfl, Matrix.blockTrace, sum_filter,
      Fintype.sum_eq_single U fun V hV => by simp [Matrix.single_apply_of_row_ne (Ne.symm hV)]]
    simp [hU, eq_comm]
  have hlin : ∀ F : diagramsOfSize (b c) → Hk (Units.map (f : R →* K) s) (b c),
      Matrix.blockTrace (seminormalRep ht (b c) (∑ ν, F ν)) Std.shape μ =
        ∑ ν, Matrix.blockTrace (seminormalRep ht (b c) (F ν)) Std.shape μ := fun F => by
    simp only [Matrix.blockTrace, map_sum, Matrix.sum_apply]
    exact sum_comm
  rw [components, hlin, Fintype.sum_eq_single ⟨μ, mem_diagramsOfSize.2 hμ⟩ fun ν hν => ?_]
  · simp only [Matrix.blockTrace, map_smul, Matrix.smul_apply, smul_eq_mul, ← mul_sum]
    have := key ⟨μ, mem_diagramsOfSize.2 hμ⟩
    rw [Matrix.blockTrace, if_pos rfl] at this
    rw [this, mul_one]
    rfl
  · simp only [Matrix.blockTrace, map_smul, Matrix.smul_apply, smul_eq_mul, ← mul_sum]
    have := key ν
    rw [Matrix.blockTrace, if_neg fun e => hν (Subtype.ext e.symm)] at this
    rw [this, mul_zero]

omit [CharZero K] [DecidableEq YoungDiagram] in
/-- The twisted decoration is the combination of the torus insertion: `m` bundles of `g` strands
with `r` turns, `r g = n t`. -/
theorem twisted_eq_sum_torus {n t r m g : ℕ} {c : ℕ} (hm : 0 < m) (hb : b c = m * g)
    (hr : r * g = n * t) :
    twisted f (s ^ n) (cycleCoeff b) (shapeExponent b) (shapeComponent f s ht b) t c =
      ∑ ν ∈ diagramsOfSize (b c), ((cycleCharacter (b c) ν : K) *
        zp (Units.map (f : R →* K) s) ((r : ℤ) * (2 * contentSum ν / (m : ℤ)))) •
          Congruence.shapeIdem ht (b c) ν := by
  rw [← sum_coe_sort (diagramsOfSize (b c))]
  refine sum_congr rfl fun ν _ => ?_
  rw [shapeComponent, cycleCoeff]
  rcases eq_or_ne (cycleCharacter (b c) ν) 0 with h | h
  · simp only [h, Rat.cast_zero, zero_mul, zero_smul]
  have h2 := mul_twistExponent (mem_diagramsOfSize.1 ν.2) h
  have hq : 2 * contentSum ν.1 / (m : ℤ) = g * twistExponent (b c) ν := by
    rw [← h2]
    generalize twistExponent (b c) ν.1 = x
    rw [hb]
    push_cast
    rw [mul_assoc, Int.mul_ediv_cancel_left _ (by omega)]
  rw [hq, shapeExponent, zp, ← map_zpow, Units.coe_map, MonoidHom.coe_coe, ← zpow_natCast s n,
    ← zpow_mul, ← mul_assoc (n : ℤ), ← mul_assoc (r : ℤ)]
  congr 5
  rw [show (r : ℤ) * g = n * t from mod_cast hr]

end LMOV.Assembly

end
