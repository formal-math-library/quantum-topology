import Canon.Lemmas.Hyperbolic.InfiniteCone.Interp
import Canon.Published3.Hyperbolic.RayPoint

/-!
# The point of the upper half-space with given hyperboloid coordinates

The proofs use the point `ofCoord a b u` of the upper half-space with the coordinates `(a, u, b)` on
the hyperboloid, `a` being the time coordinate. It is the official point on the ray of the vector
with these coordinates.

## Main results

* `rayPoint_eq_ofCoord`: the point on the ray of a future vector.
* `exists_rayPoint_eq_ofCoord`: coordinates that need not belong to the hyperboloid.
-/

open Hyperbolic.UpperHalfSpace Hyperboloid

namespace Published3.Links.HyperboloidCoordinates

/-- **The point with given coordinates.** The point of the upper half-space on the ray of a future
vector is the point with the coordinates of its central projection to the hyperboloid. -/
theorem rayPoint_eq_ofCoord (X : Hyperbolic.futureCone 3) (Y : Fin 4 → ℝ)
    (hY : Y = Hyperbolic.centralProjection X) :
    (Hyperbolic.rayPoint X).coe = !₂[(ofCoord (Y 0) (Y 3) ⟨Y 1, Y 2⟩).z.re,
      (ofCoord (Y 0) (Y 3) ⟨Y 1, Y 2⟩).z.im, (ofCoord (Y 0) (Y 3) ⟨Y 1, Y 2⟩).t] := by
  have hr : 0 < √(-lorentzForm 3 X) := Real.sqrt_pos.2 (neg_pos.2 X.2.1)
  have hX : (X : Fin 4 → ℝ) 3 < (X : Fin 4 → ℝ) 0 := Hyperbolic.lt_of_mem_futureCone X.2 2
  have hY' (i : Fin 4) : Y i = (√(-lorentzForm 3 X))⁻¹ * (X : Fin 4 → ℝ) i := congrFun hY i
  have h : 0 < Y 0 - Y 3 := by
    rw [hY', hY', ← mul_sub]
    exact mul_pos (inv_pos.2 hr) (sub_pos.2 hX)
  have h' := (sub_pos.2 hX).ne'
  rw [ofCoord, dif_pos h, mk_z, mk_t, Complex.smul_re, Complex.smul_im]
  ext i
  fin_cases i
  · change ((X : Fin 4 → ℝ) 0 - (X : Fin 4 → ℝ) 3)⁻¹ * (X : Fin 4 → ℝ) 1 = (Y 0 - Y 3)⁻¹ * Y 1
    rw [hY', hY', hY']
    field_simp
  · change ((X : Fin 4 → ℝ) 0 - (X : Fin 4 → ℝ) 3)⁻¹ * (X : Fin 4 → ℝ) 2 = (Y 0 - Y 3)⁻¹ * Y 2
    rw [hY', hY', hY']
    field_simp
  · change ((X : Fin 4 → ℝ) 0 - (X : Fin 4 → ℝ) 3)⁻¹ * √(-lorentzForm 3 X) = (Y 0 - Y 3)⁻¹
    rw [hY', hY']
    field_simp

/-- For arbitrary coordinates with `b < a` the point `ofCoord a b u` is the one on the ray of the
point of the hyperboloid with the same `u` and the same difference `a - b`. -/
theorem exists_rayPoint_eq_ofCoord {a b : ℝ} (h : b < a) (u : ℂ) :
    ∃ X : Hyperbolic.futureCone 3, (X : Fin 4 → ℝ) ∈ sheet 3 ∧
      (X : Fin 4 → ℝ) 0 - (X : Fin 4 → ℝ) 3 = a - b ∧
      (X : Fin 4 → ℝ) 1 = u.re ∧ (X : Fin 4 → ℝ) 2 = u.im ∧
      (Hyperbolic.rayPoint X).coe =
        !₂[(ofCoord a b u).z.re, (ofCoord a b u).z.im, (ofCoord a b u).t] := by
  have hc := sub_pos.2 h
  set c := a - b
  let v : Fin 4 → ℝ := ![((1 + Complex.normSq u) / c + c) / 2, u.re, u.im,
    ((1 + Complex.normSq u) / c - c) / 2]
  have hv : v ∈ sheet 3 := by
    constructor
    · rw [Hyperbolic.lorentzForm_eq]
      simp only [Fin.sum_univ_three, v, Complex.normSq_apply]
      simp
      field_simp
      ring
    · have := Complex.normSq_nonneg u
      change 0 < ((1 + Complex.normSq u) / c + c) / 2
      positivity
  have h1 : v 0 - v 3 = a - b := by
    change ((1 + Complex.normSq u) / c + c) / 2 - ((1 + Complex.normSq u) / c - c) / 2 = c
    ring
  refine ⟨⟨v, Hyperbolic.sheet_subset_futureCone hv⟩, hv, h1, rfl, rfl, ?_⟩
  rw [rayPoint_eq_ofCoord ⟨v, Hyperbolic.sheet_subset_futureCone hv⟩ v ?_]
  · rw [ofCoord, ofCoord, dif_pos (h1 ▸ hc), dif_pos hc]
    simp only [h1]
    rfl
  · change v = (√(-lorentzForm 3 v))⁻¹ • v
    rw [hv.1, neg_neg, Real.sqrt_one, inv_one, one_smul]

end Published3.Links.HyperboloidCoordinates
