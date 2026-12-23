/-
A link whose two components have different numbers of maxima: a hump beside a round circle.
-/
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.MorseLinks

/-!
# The link of a hump and of a round circle

The two-component link `Kontsevich.humpBesideCircle` consists of the hump, with two maxima of the
height, and of a round circle in a parallel vertical plane, with one maximum. On the Kontsevich
integral of a link with two components, multiplying or dividing by the integral `Z(K)` of a knot `K`
with the height and the complex coordinate of the hump gives different series along the two circles.

## Main results

* `Kontsevich.numCritical_humpBesideCircle`: the height has four critical points on the hump and
  two on the round circle.
* `Kontsevich.connectedSum_inverse_ne`, `Kontsevich.connectedSum_inverse_sq_ne`: the powers of
  `Z(K)` by which the two circles are divided cannot be exchanged.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The unit circle of the vertical plane `Im z = 1`. -/
def shiftedCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, 1, Real.sin s]

theorem contDiff_shiftedCurve : ContDiff ℝ ∞ shiftedCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact contDiff_const
  · exact Real.contDiff_sin

theorem periodic_shiftedCurve : Function.Periodic shiftedCurve (2 * Real.pi) := by
  intro s
  simp only [shiftedCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_shiftedCurve (s : ℝ) :
    HasDerivAt shiftedCurve (!₂[-Real.sin s, 0, Real.cos s] : EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos s
  · exact hasDerivAt_const s (1 : ℝ)
  · exact Real.hasDerivAt_sin s

theorem deriv_shiftedCurve_ne_zero (s : ℝ) : deriv shiftedCurve s ≠ 0 := by
  rw [(hasDerivAt_shiftedCurve s).deriv, ← (hasDerivAt_roundCurve s).deriv]
  exact deriv_roundCurve_ne_zero s

/-- The link of the hump and of the unit circle of the vertical plane `Im z = 1`. -/
def humpBesideCircle : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff (fun i => ![humpCurve, shiftedCurve] i)
    (fun i => by
      fin_cases i
      · exact contDiff_humpCurve
      · exact contDiff_shiftedCurve)
    (fun i => by
      fin_cases i
      · exact periodic_humpCurve
      · exact periodic_shiftedCurve)
    (fun i => by
      fin_cases i
      · exact deriv_humpCurve_ne_zero
      · exact deriv_shiftedCurve_ne_zero)
    (fun i j s t h => by
      have ne : ∀ s t, humpCurve s ≠ shiftedCurve t := fun s t h =>
        zero_ne_one (congrFun (congrArg WithLp.ofLp h) 1 : (0 : ℝ) = 1)
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, humpCurve_injective h⟩
      · exact absurd h (ne s t)
      · exact absurd h.symm (ne t s)
      · exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq
          (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 2)⟩)

theorem height_humpBesideCircle_zero : humpBesideCircle.height 0 = humpHeight := rfl

theorem height_humpBesideCircle_one : humpBesideCircle.height 1 = Real.sin := rfl

/-- The hump beside a round circle is a Morse link. -/
theorem isMorse_humpBesideCircle : humpBesideCircle.IsMorse := by
  intro i s
  fin_cases i
  · exact deriv_deriv_humpHeight_ne_zero
  · exact isMorse_roundUnknot 0 s

/-- The height has four critical points on the hump and two on the round circle beside it. -/
theorem numCritical_humpBesideCircle :
    numCritical humpBesideCircle 0 = 4 ∧ numCritical humpBesideCircle 1 = 2 :=
  ⟨ncard_critical_humpHeight_Ico, numCritical_roundUnknot⟩

section Powers

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
  (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ))
  (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)

include hh hz

/-- The integral `Z(K)` joined to one circle of the Kontsevich integral of a link with two
components and joined to the other circle are different series: in degree two they differ by the
diagrams of two crossing chords on the first and on the second circle. -/
theorem connectedSum_integral_ne : Completed.connectedSum 0 (integral K) (integral L) ≠
    Completed.connectedSum 1 (integral K) (integral L) := by
  have h2 : ∀ i : Fin 2, (Completed.connectedSum i (integral K) (integral L) 2 :
      ReducedSpace ℂ 2) = (integral L 2 : ReducedSpace ℂ 2) + (1 / 24 : ℂ) •
        ReducedSpace.ofWords ℂ (sumWords i ![[0, 1, 0, 1]] fun _ => []) := fun i => by
    have e2 : Finset.HasAntidiagonal.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} := by
      decide
    rw [Completed.connectedSum_apply, e2, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only
    rw [integral_knot_apply_zero, integral_knot_apply_one, integral_apply_zero L,
      integral_apply_two_of_eq_hump K hh hz, map_zero,
      LinearMap.zero_apply, zero_add, ReducedSpace.one_eq_of, ReducedSpace.connectedSum_of_empty,
      map_smul, LinearMap.smul_apply, ReducedSpace.connectedSum_of_mk]
  intro h
  have h' := congrArg (fun x : Completed ℂ 2 => (x 2 : ReducedSpace ℂ 2)) h
  simp only [h2, add_right_inj] at h'
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross ℂ (0 : Fin 2)
  have h3 := congrArg ε h'
  rw [map_smul, map_smul, ReducedSpace.ofWords_of_isCode ℂ (by decide),
    ReducedSpace.ofWords_of_isCode ℂ (by decide), hε, hε, if_pos (by decide),
    if_neg (by decide)] at h3
  norm_num at h3

/-- Dividing by `Z(K)` along one circle or along the other gives different series. -/
theorem connectedSum_inverse_ne :
    Completed.connectedSum 0 (Ring.inverse (integral K)) (integral L) ≠
      Completed.connectedSum 1 (Ring.inverse (integral K)) (integral L) := by
  intro h
  have hZ := Ring.mul_inverse_cancel _ (isUnit_integral K)
  have h' := congrArg (fun x => Completed.connectedSum 0 (integral K)
    (Completed.connectedSum 1 (integral K) x)) h
  simp only [Completed.connectedSum_connectedSum_comm 1 0] at h'
  simp only [← Completed.connectedSum_mul, hZ, Completed.connectedSum_one] at h'
  exact connectedSum_integral_ne K hh hz L h'.symm

/-- Dividing by `Z(K) ^ 2` along one circle and by `Z(K)` along the other gives another series than
the division with exchanged powers. -/
theorem connectedSum_inverse_sq_ne :
    Completed.connectedSum 0 (Ring.inverse (integral K) ^ 2)
        (Completed.connectedSum 1 (Ring.inverse (integral K)) (integral L)) ≠
      Completed.connectedSum 0 (Ring.inverse (integral K))
        (Completed.connectedSum 1 (Ring.inverse (integral K) ^ 2) (integral L)) := by
  intro h
  have hZ := Ring.mul_inverse_cancel _ (isUnit_integral K)
  have h1 : integral K ^ 2 * Ring.inverse (integral K) = integral K := by
    rw [pow_two, mul_assoc, hZ, mul_one]
  have h2 : integral K ^ 2 * Ring.inverse (integral K) ^ 2 = 1 := by
    rw [← mul_pow, hZ, one_pow]
  have h' := congrArg (fun x => Completed.connectedSum 0 (integral K ^ 2)
    (Completed.connectedSum 1 (integral K ^ 2) x)) h
  simp only [Completed.connectedSum_connectedSum_comm 1 0] at h'
  simp only [← Completed.connectedSum_mul, h1, h2, Completed.connectedSum_one] at h'
  exact connectedSum_integral_ne K hh hz L h'.symm

end Powers

end Kontsevich

end
