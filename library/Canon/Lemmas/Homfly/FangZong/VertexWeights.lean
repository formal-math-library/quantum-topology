/-
The factors of the brane of a torus knot as factors of markings of vertices.
-/
import Canon.AlgebraicGeometry.GromovWitten.Localization
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane
import Canon.Lemmas.Homfly.FangZong.Legs
import Canon.Lemmas.TopologicalVertex.HodgeSide.Vertex

/-!
# The weights of the brane of a torus knot on the legs of the vertices

At `p₀`, with weights `-(P+Q), P, Q`, an edge of degree `k` is a marking `k` on the leg `0` and a
disc of winding `μ` a marking `Q μ` on the leg `2`, whose flag parameter is `1 / μ`.  At `p₁`, with
weights `P+Q, -Q, -P`, an edge is a marking on the leg `0`.  The disc factor and the contribution
of an edge are the factors of these markings up to signs and the orders of the automorphism
groups.

## Main results

* `GromovWitten.TorusKnotBrane.diskFactor_eq_legWeight`: the disc factor.
* `GromovWitten.TorusKnotBrane.edgeContribution_eq_legWeight_mul`: the contribution of an edge.
* `GromovWitten.TorusKnotBrane.edgeContribution_eq_zero_of_add_dvd`: the vanishing edges.
* `GromovWitten.TorusKnotBrane.flagParameter_add_ne_zero`: away from them the two-pointed vertices
  have no pole.
-/

noncomputable section

open Homfly.TorusKnot TopologicalVertex.HodgeSide

namespace GromovWitten.TorusKnotBrane

variable {P Q : ℕ}

/-- The weights at either fixed point are not zero. -/
theorem tangentWeights_ne_zero (hP : 0 < P) (hQ : 0 < Q) (α : Fin 2) (i : Fin 3) :
    tangentWeights P Q α i ≠ 0 := by
  have h1 : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have h2 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have h3 : (P : ℚ) + Q ≠ 0 := by positivity
  have h4 : -(Q : ℚ) + -(P : ℚ) ≠ 0 := fun h => h3 (by linarith)
  fin_cases α <;> fin_cases i <;> simp [tangentWeights, h1, h2, h3, h4]

/-- The weights at either fixed point have sum zero. -/
theorem sum_tangentWeights (α : Fin 2) :
    tangentWeights P Q α 0 + tangentWeights P Q α 1 + tangentWeights P Q α 2 = 0 := by
  fin_cases α <;> simp [tangentWeights]

/-- A marking `Q μ` on the leg `2` of `p₀` has the parameter of a disc of winding `μ`. -/
theorem flagParameter_disc (hQ : 0 < Q) (μ : ℕ) :
    flagParameter (tangentWeights P Q 0) (2, Q * μ) = 1 / (μ : ℚ) := by
  have : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  simp [flagParameter, tangentWeights, div_mul_eq_div_div, div_self this]

/-- **The disc factor** is the factor of a marking `Q μ` on the leg `2` of `p₀`. -/
theorem diskFactor_eq_legWeight (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ) :
    diskFactor P Q μ =
      (-1) ^ (P * μ) / (μ : ℚ) * legWeight (tangentWeights P Q 0) 2 (Q * μ) := by
  have hQ0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hμ0 : (μ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hμ.ne'
  have hd : 0 < Q * μ := Nat.mul_pos hQ hμ
  have hf : tangentWeights P Q 0 (2 + 1) / tangentWeights P Q 0 2 = -1 - (P : ℚ) / Q := by
    simp [tangentWeights]
    field_simp
    ring
  have hs : (-1 : ℚ) ^ ((P + Q) * μ - 1) = (-1) ^ (P * μ) * (-1) ^ (Q * μ - 1) := by
    rw [← pow_add]
    congr 1
    rw [add_mul]
    omega
  have hdisc : diskFactor P Q μ = (-1 : ℚ) ^ ((P + Q) * μ - 1) / ((Q * μ : ℕ) : ℚ) *
      legFactor ((P : ℚ) / Q) (Q * μ) := by
    rw [← discFactor_eq_legFactor hQ hμ, diskFactor]
    congr 2
    refine Finset.prod_congr ?_ fun m _ => Nat.cast_add _ _
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hdisc, legWeight, hf, legFactor_neg_one_sub, hs]
  simp only [tangentWeights, if_true, Matrix.cons_val, Nat.cast_mul]
  field_simp

/-- **The contribution of an edge** is the product of the factors of the markings at its ends over
its degree, up to a sign. -/
theorem edgeContribution_eq_legWeight_mul (hP : 0 < P) {d : ℕ} (hd : 0 < d) :
    edgeContribution (tangentWeights P Q 0 0) (tangentWeights P Q 0 1) (tangentWeights P Q 0 2)
        (-1) (-1) d =
      (-1) ^ (d + 1) / (d : ℚ) * legWeight (tangentWeights P Q 0) 0 d *
        legWeight (tangentWeights P Q 1) 0 d := by
  have hS : (P : ℚ) + Q ≠ 0 := by positivity
  have h := edgeFactor_eq_legFactor_mul (T := -((P : ℚ) + Q)) (neg_ne_zero.2 hS) (P : ℚ) Q hd
  have hIcc : Finset.Icc 1 (1 * d - 1) = Finset.Ico 1 d := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hw0 : legWeight (tangentWeights P Q 0) 0 d =
      legFactor ((P : ℚ) / -((P : ℚ) + Q)) d / -((P : ℚ) + Q) := by
    simp [legWeight, tangentWeights]
  have hw1 : legWeight (tangentWeights P Q 1) 0 d =
      legFactor ((Q : ℚ) / -((P : ℚ) + Q)) d / -(-((P : ℚ) + Q)) := by
    rw [div_neg (a := (Q : ℚ)), ← neg_div, neg_neg]
    simp [legWeight, tangentWeights]
  rw [hw0, hw1, div_mul_eq_mul_div, div_mul_eq_mul_div, ← h, edgeContribution, lineBundleFactor,
    lineBundleFactor, if_neg (by omega), if_neg (by omega), show (-(-1 : ℤ)).toNat = 1 from rfl,
    hIcc]
  simp only [tangentWeights, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Finset.prod_mul_distrib]
  have hs : (-1 : ℚ) ^ d * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
  rw [div_pow]
  field_simp
  rcases neg_one_pow_eq_or ℚ d with hp | hp <;> rw [hp] <;> ring

/-- **The vanishing**: a marking on the leg of `p₁` has the factor `0` exactly when `P + Q`
divides it. -/
theorem legWeight_one_eq_zero_iff (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {d : ℕ}
    (hd : 0 < d) : legWeight (tangentWeights P Q 1) 0 d = 0 ↔ P + Q ∣ d := by
  rw [legWeight, div_eq_zero_iff, or_iff_left (tangentWeights_ne_zero hP hQ 1 0), add_comm P Q,
    ← legFactor_eq_zero_iff_add_dvd (K := ℚ) hQ hP hd hPQ.symm]
  simp [tangentWeights, add_comm]

/-- An edge vanishes where its degree is divisible by `P + Q`. -/
theorem edgeContribution_eq_zero_of_add_dvd (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {d : ℕ}
    (hd : 0 < d) (h : P + Q ∣ d) :
    edgeContribution (tangentWeights P Q 0 0) (tangentWeights P Q 0 1) (tangentWeights P Q 0 2)
      (-1) (-1) d = 0 := by
  rw [edgeContribution_eq_legWeight_mul hP hd, (legWeight_one_eq_zero_iff hP hQ hPQ hd).2 h,
    mul_zero]

/-- **The only pole** of a two-pointed vertex at `p₀` with edges and discs is a disc of winding
`μ` against an edge of degree `(P + Q) μ`. -/
theorem flagParameter_add_ne_zero (hP : 0 < P) (hQ : 0 < Q) {p q : Fin 3 × ℕ}
    (hp : p.1 = 0 ∧ 0 < p.2 ∧ ¬P + Q ∣ p.2 ∨ ∃ μ, 0 < μ ∧ p = (2, Q * μ))
    (hq : q.1 = 0 ∧ 0 < q.2 ∧ ¬P + Q ∣ q.2 ∨ ∃ μ, 0 < μ ∧ q = (2, Q * μ)) :
    flagParameter (tangentWeights P Q 0) p + flagParameter (tangentWeights P Q 0) q ≠ 0 := by
  have hS : (0 : ℚ) < P + Q := by positivity
  have hedge : ∀ r : Fin 3 × ℕ, r.1 = 0 →
      flagParameter (tangentWeights P Q 0) r = -(((P : ℚ) + Q) / r.2) := fun r hr => by
    simp [flagParameter, tangentWeights, hr]
    ring
  have hcross : ∀ (r : Fin 3 × ℕ) (μ : ℕ), r.1 = 0 → 0 < r.2 → ¬P + Q ∣ r.2 → 0 < μ →
      flagParameter (tangentWeights P Q 0) r +
        flagParameter (tangentWeights P Q 0) (2, Q * μ) ≠ 0 := fun r μ hr hk hdvd hμ h => by
    rw [hedge r hr, flagParameter_disc hQ, neg_add_eq_zero,
      div_eq_div_iff (Nat.cast_ne_zero.2 hk.ne') (Nat.cast_ne_zero.2 hμ.ne'), one_mul] at h
    exact hdvd ⟨μ, by exact_mod_cast h.symm⟩
  rcases hp with ⟨hp1, hp2, hp3⟩ | ⟨μ, hμ, rfl⟩ <;>
    rcases hq with ⟨hq1, hq2, hq3⟩ | ⟨ν, hν, rfl⟩
  · rw [hedge p hp1, hedge q hq1, ← neg_add, neg_ne_zero]
    have ha : (0 : ℚ) < p.2 := Nat.cast_pos.2 hp2
    have hb : (0 : ℚ) < q.2 := Nat.cast_pos.2 hq2
    positivity
  · exact hcross p ν hp1 hp2 hp3 hν
  · rw [add_comm]
    exact hcross q μ hq1 hq2 hq3 hμ
  · rw [flagParameter_disc hQ, flagParameter_disc hQ]
    have ha : (0 : ℚ) < μ := Nat.cast_pos.2 hμ
    have hb : (0 : ℚ) < ν := Nat.cast_pos.2 hν
    positivity

/-- At `p₁` the two-pointed vertices have no pole. -/
theorem flagParameter_add_ne_zero_one (hP : 0 < P) {p q : Fin 3 × ℕ} (hp : p.1 = 0 ∧ 0 < p.2)
    (hq : q.1 = 0 ∧ 0 < q.2) :
    flagParameter (tangentWeights P Q 1) p + flagParameter (tangentWeights P Q 1) q ≠ 0 := by
  have hS : (0 : ℚ) < P + Q := by positivity
  have ha : (0 : ℚ) < p.2 := Nat.cast_pos.2 hp.2
  have hb : (0 : ℚ) < q.2 := Nat.cast_pos.2 hq.2
  simp only [flagParameter, tangentWeights, hp.1, hq.1, one_ne_zero, if_false,
    Matrix.cons_val_zero]
  positivity

end GromovWitten.TorusKnotBrane

end
