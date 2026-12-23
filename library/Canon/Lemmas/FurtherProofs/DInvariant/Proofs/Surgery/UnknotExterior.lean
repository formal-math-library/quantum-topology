import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.UnknotCharts

/-!
# The exterior of the unknot inside `S¹ × S²`

The exterior of the radial tube of the great circle `x₂ = x₃ = 0` of `S³` is the solid torus
`x₂² + x₃² ≥ 1/2`, with boundary torus `x₂² + x₃² = 1/2`, and the longitude of the tube is the
curve `u ↦ (u, 1)/√2`.  The charts of `Canon.Lemmas.Surgery.UnknotCharts` restrict to closed
embeddings of this exterior and of the solid torus `D² × S¹` into `S¹ × S²`, onto the lower and
the upper hemisphere times the circle; they agree along the boundary torus, and the boundary
circle `∂D² × {1}` of the solid torus is glued onto the longitude.

## Main results

* `FurtherProofs.DInvariant.Surgery.Unknot.exists_tubeFun_eq`, `tubeFun_radSq_lt_iff`,
  `tubeFun_radSq_eq_iff`: the radial tube covers the complement of the other great circle, and the
  radius of its points. -/

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Surgery.Unknot

/-- A point of `S³` off the great circle `x₀ = x₁ = 0` lies on the radial tube. -/
lemma exists_tubeFun_eq {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y.1 2 ^ 2 + y.1 3 ^ 2 < 1) : ∃ (z : Circle) (w : ℂ), tubeFun z w = y := by
  have h4 := sphere4_sq y
  set a : ℝ := y.1 0 ^ 2 + y.1 1 ^ 2 with ha
  have hapos : 0 < a := by linarith
  set s : ℝ := Real.sqrt a with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hapos
  have hs2 : s ^ 2 = a := Real.sq_sqrt hapos.le
  have hzmem : (⟨y.1 0 / s, y.1 1 / s⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    rw [mem_circle_iff]
    show (y.1 0 / s) ^ 2 + (y.1 1 / s) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, hs2, ← ha]
    exact div_self hapos.ne'
  have hn : nsq (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = (y.1 2 ^ 2 + y.1 3 ^ 2) / a := by
    show (y.1 2 / s) ^ 2 + (y.1 3 / s) ^ 2 = _
    rw [div_pow, div_pow, ← add_div, hs2]
  have hhyp : hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = 1 / s := by
    unfold hyp
    rw [hn]
    have : 1 + (y.1 2 ^ 2 + y.1 3 ^ 2) / a = (1 / s) ^ 2 := by
      rw [div_pow, hs2]; field_simp; linarith
    rw [this, Real.sqrt_sq (by positivity)]
  refine ⟨⟨⟨y.1 0 / s, y.1 1 / s⟩, hzmem⟩, ⟨y.1 2 / s, y.1 3 / s⟩, ?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · show (y.1 0 / s) / hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = y.1 0
    rw [hhyp]; field_simp
  · show (y.1 1 / s) / hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = y.1 1
    rw [hhyp]; field_simp
  · show (y.1 2 / s) / hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = y.1 2
    rw [hhyp]; field_simp
  · show (y.1 3 / s) / hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = y.1 3
    rw [hhyp]; field_simp

/-- The squared radius of a point of the tube is below `1/2` exactly when `|w| < 1`. -/
lemma tubeFun_radSq_lt_iff (z : Circle) (w : ℂ) :
    (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2 < 1 / 2 ↔ ‖w‖ < 1 := by
  have hn := nsq_nonneg w
  rw [tubeFun_radSq, div_lt_div_iff₀ (by positivity) (by norm_num), nsq_eq_norm_sq]
  have h0 := norm_nonneg w
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The squared radius of a point of the tube is `1/2` exactly when `|w| = 1`. -/
lemma tubeFun_radSq_eq_iff (z : Circle) (w : ℂ) :
    (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2 = 1 / 2 ↔ ‖w‖ = 1 := by
  have hn := nsq_nonneg w
  rw [tubeFun_radSq, div_eq_div_iff (by positivity) (by norm_num), nsq_eq_norm_sq]
  have h0 := norm_nonneg w
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

end FurtherProofs.DInvariant.Surgery.Unknot

end
