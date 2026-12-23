import Canon.Lemmas.Knot.TorusKnotWinding
import Canon.Published3.Knot.MilnorMap

/-!
# Milnor's map and the winding map of a torus knot

The function whose direction gives the winding map of a torus knot is the polynomial
`z₁ᵖ - z₂ᵠ` after the scaling by `√2`, with the conjugate of a coordinate where the exponent is
negative.  The winding map itself is Milnor's map of this polynomial on the sphere of radius `√2`.

## Main results

* `Published3.Links.torusKnot_milnorFun`
* `Published3.Links.torusKnot_windingMap`
-/

noncomputable section

open Metric MvPolynomial Knot Knot.TorusKnotTube
open scoped ComplexConjugate

namespace Published3.Links

/-- A complex number, or its conjugate if the sign `m` is negative. -/
private def turned (m : ℤ) (z : ℂ) : ℂ := if 0 ≤ m then z else conj z

private theorem turned_turned (m : ℤ) (z : ℂ) : turned m (turned m z) = z := by
  unfold turned
  split_ifs <;> simp

private theorem norm_turned (m : ℤ) (z : ℂ) : ‖turned m z‖ = ‖z‖ := by
  unfold turned
  split_ifs <;> simp

private theorem continuous_turned (m : ℤ) : Continuous (turned m) := by
  unfold turned
  split_ifs
  exacts [continuous_id, Complex.continuous_conj]

private theorem signedPow_eq (m : ℤ) (z : ℂ) : signedPow m z = turned m z ^ m.natAbs := by
  unfold signedPow turned
  split_ifs <;> rfl

/-- The function `milnorFun p q` of a torus knot is the polynomial `z₁ᵖ - z₂ᵠ` at the point
`(√2 z₁, √2 z₂)`; a negative exponent counts as its absolute value at the conjugate. -/
theorem torusKnot_milnorFun (p q : ℤ) (x : EuclideanSpace ℝ (Fin 4)) :
    milnorFun p q x = eval
      ![if 0 ≤ p then (⟨√2 * x 0, √2 * x 1⟩ : ℂ) else ⟨√2 * x 0, -(√2 * x 1)⟩,
        if 0 ≤ q then (⟨√2 * x 2, √2 * x 3⟩ : ℂ) else ⟨√2 * x 2, -(√2 * x 3)⟩]
      (torusKnotPolynomial p.natAbs q.natAbs) := by
  have h (a b : ℝ) : ((√2 : ℝ) : ℂ) * ⟨a, b⟩ = ⟨√2 * a, √2 * b⟩ := by
    apply Complex.ext <;> simp
  simp only [milnorFun, signedPow_eq, turned, h, torusKnotPolynomial, map_sub, map_pow, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- The homeomorphism of the unit sphere of `ℝ⁴` with the sphere of radius `√2` of `ℂ²` that scales
by `√2` and conjugates a coordinate where the sign is negative. -/
private def enlarge (p q : ℤ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) √2 where
  toFun x := ⟨!₂[turned p ⟨√2 * x.1 0, √2 * x.1 1⟩, turned q ⟨√2 * x.1 2, √2 * x.1 3⟩], by
    have h := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_turned,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linear_combination 2 * h + (x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2) * h2⟩
  invFun z := ⟨!₂[(turned p (z.1 0)).re / √2, (turned p (z.1 0)).im / √2,
      (turned q (z.1 1)).re / √2, (turned q (z.1 1)).im / √2], by
    have h := mem_sphere_zero_iff_norm.1 z.2
    have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
    rw [EuclideanSpace.norm_eq, Real.sqrt_inj (by positivity) zero_le_two, Fin.sum_univ_two,
      ← norm_turned p (z.1 0), ← norm_turned q (z.1 1), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, h2, Matrix.cons_val]
    linear_combination h / 2⟩
  left_inv x := by
    have h0 : √2 ≠ 0 := by positivity
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [turned_turned, h0]
  right_inv z := by
    have h0 : √2 ≠ 0 := by positivity
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [turned_turned, mul_div_cancel₀ _ h0]
  continuous_toFun := by
    have h (i : Fin 4) : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => √2 * x.1 i :=
      continuous_const.mul
        ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
    have hc (i j : Fin 4) : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (⟨√2 * x.1 i, √2 * x.1 j⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp ((h i).prodMk (h j))
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [(continuous_turned p).comp (hc 0 1), (continuous_turned q).comp (hc 2 3)]
  continuous_invFun := by
    have h (m : ℤ) (i : Fin 2) :
        Continuous fun z : sphere (0 : EuclideanSpace ℂ (Fin 2)) √2 => turned m (z.1 i) :=
      (continuous_turned m).comp
        ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [(Complex.continuous_re.comp (h p 0)).div_const _,
      (Complex.continuous_im.comp (h p 0)).div_const _,
      (Complex.continuous_re.comp (h q 1)).div_const _,
      (Complex.continuous_im.comp (h q 1)).div_const _]

/-- The function `milnorFun` on the unit sphere is the polynomial at the enlarged point. -/
private theorem eval_enlarge (p q : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    eval (enlarge p q x).1 (torusKnotPolynomial p.natAbs q.natAbs) = milnorFun p q x.1 :=
  (torusKnot_milnorFun p q x.1).symm

/-- A point of the unit sphere lies on the torus knot exactly when `milnorFun` vanishes there. -/
private theorem notMem_range_iff (p q : ℤ) (h : Int.gcd p q = 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∉ Set.range (torusKnot p q h 0) ↔ milnorFun p q x.1 ≠ 0 := by
  refine ⟨milnorFun_ne_zero h, fun h0 => ?_⟩
  rintro ⟨t, rfl⟩
  refine h0 ?_
  rw [coe_torusKnot, milnorFun_torusPoint, mul_one_div_cancel (by positivity), one_pow, one_pow]
  push_cast
  rw [one_mul, one_mul, sub_eq_zero]
  congr 1
  ring

/-- The winding map of a torus knot is Milnor's map of `z₁ᵖ - z₂ᵠ` on the sphere of radius `√2`: the
scaling by `√2` carries the complement of the torus knot onto the complement of the zeros, and the
one map to the other.  A negative exponent counts as its absolute value at the conjugate of the
coordinate. -/
theorem torusKnot_windingMap (p q : ℤ) (h : Int.gcd p q = 1) :
    ∃ e : ↥(Set.range (torusKnot p q h 0))ᶜ ≃ₜ {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) √2 //
        eval z.1 (torusKnotPolynomial p.natAbs q.natAbs) ≠ 0},
      (∀ x, (e x).1.1 =
        !₂[if 0 ≤ p then (⟨√2 * x.1.1 0, √2 * x.1.1 1⟩ : ℂ) else ⟨√2 * x.1.1 0, -(√2 * x.1.1 1)⟩,
          if 0 ≤ q then (⟨√2 * x.1.1 2, √2 * x.1.1 3⟩ : ℂ) else ⟨√2 * x.1.1 2, -(√2 * x.1.1 3)⟩]) ∧
      ∀ x, windingMap p q h x = milnorMap (torusKnotPolynomial p.natAbs q.natAbs) √2 (e x) := by
  refine ⟨(enlarge p q).subtype fun x => ?_, fun x => rfl, fun x => ?_⟩
  · rw [eval_enlarge]
    exact notMem_range_iff p q h x
  · ext
    change milnorFun p q x.1.1 / ‖milnorFun p q x.1.1‖ = _
    rw [← eval_enlarge]
    rfl

end Published3.Links
