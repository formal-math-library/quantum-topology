/-
The rotations around the exceptional fibres and the amplitude of a class.
-/
import Canon.Lemmas.Gauge.Holonomy.AdjointTrace
import Canon.Lemmas.Gauge.SeifertLeadingTerm.CoreTrace
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Parameters
import Canon.Lemmas.Gauge.SeifertTorsion.Rotation

/-!
# The rotations around the exceptional fibres

For a flat connection with the data of a class the circle around the `i`-th end acts on the Lie
algebra by a rotation `P i` of order dividing `β i` with an axis.  Its power with the exponent
`b i` modulo `β i` is the rotation of the core, so the product
`∏ (3 - trace (P i ^ c i)) / β i` is the square of the amplitude of the class.

* `Gauge.SeifertLeadingTerm.isAxis_and_three_sub_trace_pow`: one rotation.
* `Manifold3.SeifertBlocks.exists_isAxis_and_sqrt_prod_eq`: the amplitude.
-/

open scoped Manifold ContDiff Matrix
open Matrix (specialUnitaryGroup)
open Real

noncomputable section

namespace Gauge.SeifertLeadingTerm

/-- An element of trace `2 cos (π v q / p)`, where `q b + p a = -1` and `0 < v < p`, acts as a
rotation of order dividing `p`, whose power by `b` modulo `p` has the half trace
`cos (π v / p)` up to the sign. -/
theorem isAxis_and_three_sub_trace_pow (g : specialUnitaryGroup (Fin 2) ℂ) {p v : ℕ} {q a b : ℤ}
    (hdet : q * b + p * a = -1) (hv : 0 < v) (hvp : v < p)
    (hg : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) = (2 * cos (π * v * q / p) : ℝ)) :
    (∃ w, SeifertTorsion.IsAxis (adjointMatrix g) w p) ∧
      adjointMatrix g ^ (b % (p : ℤ)).toNat ≠ 1 ∧
      3 - (adjointMatrix g ^ (b % (p : ℤ)).toNat).trace = (2 * |sin (π * v / p)|) ^ 2 := by
  set θ := π * v * q / p with hθ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpow : ∀ k : ℕ, adjointMatrix g ^ k =
      adjointMatrix (g ^ k : specialUnitaryGroup (Fin 2) ℂ) := by
    intro k
    induction k with
    | zero => simp [adjointMatrix_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← adjointMatrix_mul]
  have htr : ∀ k : ℕ, (Matrix.trace ((g ^ k : specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)).re = 2 * cos (k * θ) := by
    intro k
    have h := Matrix.trace_zpow_of_trace_eq hg k
    rw [zpow_natCast] at h
    rw [h, Complex.ofReal_re]
    push_cast
    rfl
  have hc : ((b % (p : ℤ)).toNat : ℝ) = b - p * (b / (p : ℤ) : ℤ) := by
    have h : (((b % (p : ℤ)).toNat : ℕ) : ℤ) = b - p * (b / (p : ℤ)) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      exact Int.emod_def b p
    exact_mod_cast h
  have hdet' : (q : ℝ) * b + p * a = -1 := by exact_mod_cast hdet
  have hsq : cos ((b % (p : ℤ)).toNat * θ) ^ 2 = cos (π * v / p) ^ 2 := by
    have h : ((b % (p : ℤ)).toNat : ℝ) * θ =
        -(π * v / p) - (((v : ℤ) * (a + q * (b / (p : ℤ))) : ℤ) : ℝ) * π := by
      rw [hc, hθ]
      generalize (b / (p : ℤ)) = k
      push_cast
      field_simp
      linear_combination hdet'
    rw [h, cos_sub_int_mul_pi, cos_neg, mul_pow, ← zpow_natCast, ← zpow_mul,
      (Even.mul_left (by decide) _).neg_one_zpow, one_mul]
  have hsin : sin (π * v / p) ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hvp) pi_pos
  have hval : 3 - (adjointMatrix g ^ (b % (p : ℤ)).toNat).trace = (2 * |sin (π * v / p)|) ^ 2 := by
    rw [hpow, trace_adjointMatrix, htr, mul_pow, mul_pow, sq_abs, sin_sq, hsq]
    ring
  refine ⟨?_, fun h => ?_, hval⟩
  · have hne : (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re ^ 2 ≠ 4 := by
      intro h
      have h1 := adjointMatrix_eq_one g h
      have h2 := hval
      rw [h1, one_pow, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, sub_self] at h2
      exact hsin (abs_eq_zero.1 (by nlinarith [abs_nonneg (sin (π * v / p))]))
    obtain ⟨w, hw, hn, hfix⟩ := exists_adjointMatrix_axis g hne
    refine ⟨w, ⟨?_, det_adjointMatrix g, hw, hn, hfix, ?_, by omega⟩⟩
    · exact mul_eq_one_comm.1 (adjointMatrix_mul_transpose g)
    · rw [hpow]
      refine adjointMatrix_eq_one _ ?_
      rw [htr, hθ, show (p : ℝ) * (π * v * q / p) = (((v : ℤ) * q : ℤ) : ℝ) * π by
        push_cast; field_simp, mul_pow, cos_int_mul_pi, ← zpow_natCast ((-1 : ℝ) ^ _), ← zpow_mul,
        (Even.mul_left (by decide) _).neg_one_zpow]
      norm_num
  · rw [h, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, sub_self] at hval
    exact hsin (abs_eq_zero.1 (by nlinarith [abs_nonneg (sin (π * v / p))]))

end Gauge.SeifertLeadingTerm

namespace Manifold3.SeifertBlocks

open Gauge.SeifertLeadingTerm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- **The rotations and the amplitude.**  With the data of a class the rotations of the circles
around the ends are as the torsion of the Seifert cells asks, and that torsion has the amplitude
as square root. -/
theorem exists_isAxis_and_sqrt_prod_eq (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
    (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)) {d : ℕ × (Fin 3 → ℕ)}
    (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    (hring : ∀ i, Matrix.trace (τ.toFun (B.ringLoop i) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * halfTrace (fun i => (β i).toNat) (fun i => -α i) d.2 i : ℝ)) :
    let P := fun i => Gauge.adjointMatrix (τ.toFun (B.ringLoop i))
    (∀ i, ∃ w, Gauge.SeifertTorsion.IsAxis (P i) w (β i).toNat) ∧
      (∀ i, P i ^ (b i % β i).toNat ≠ 1) ∧
      Real.sqrt (∏ i, (3 - (P i ^ (b i % β i).toNat).trace) / ((β i).toNat : ℝ)) =
        amplitude (fun i => (β i).toNat) d := by
  intro P
  have hp : ∀ i, (((β i).toNat : ℕ) : ℤ) = β i := fun i => Int.toNat_of_nonneg (hβ i).le
  have key := fun i => isAxis_and_three_sub_trace_pow (τ.toFun (B.ringLoop i))
    (p := (β i).toNat) (v := d.2 i) (q := -α i) (a := a i) (b := b i)
    (by rw [hp]; linear_combination -(B.det i)) ((mem_classes.1 hd).2.1 i).1
    ((mem_classes.1 hd).2.1 i).2.1 (hring i)
  simp only [hp] at key
  refine ⟨fun i => (key i).1, fun i => (key i).2.1, ?_⟩
  rw [amplitude, Real.sqrt_eq_iff_mul_self_eq
    (Finset.prod_nonneg fun i _ => by rw [(key i).2.2]; positivity)
    (Finset.prod_nonneg fun i _ => by positivity), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(key i).2.2, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), sq]

end Manifold3.SeifertBlocks
