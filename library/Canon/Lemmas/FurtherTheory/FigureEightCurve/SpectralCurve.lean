/-
The spectral curve of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Family
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Genus
import Canon.Lemmas.FurtherTheory.LogCurve.GenusOne
import Canon.Lemmas.StatementNotions.EynardOrantin.Exists

/-!
# The spectral curve of the figure-eight knot

The elliptic curve of the figure-eight knot, with the square of the eigenvalue of the meridian and
the eigenvalue of the longitude, is a spectral curve.

## Main results

* `FurtherTheory.FigureEightCurve.exists_isMarking`: it has a symplectic basis of cycles.
* `FurtherTheory.FigureEightCurve.meromorphicOrderAt_du_pos_iff`: the ramification points.
* `FurtherTheory.FigureEightCurve.nonempty_spectralCurve`: with each such basis it is a spectral
  curve.
-/

noncomputable section

open Set Topology Filter TopologicalRecursion EynardOrantin
open scoped Manifold

namespace FurtherTheory.FigureEightCurve

/-- The curve has a symplectic basis of cycles. -/
theorem exists_isMarking : ∃ A B : Fin 1 → ℝ → Surface, IsMarking A B := by
  obtain ⟨A, B, hAB, -⟩ := Marking.exists_isMarking_notMem genus_eq_one Set.countable_empty
  exact ⟨A, B, hAB⟩

/-- In the coordinates `(s, w)` of each piece `du` is `ds / (2 s)` up to a sign. -/
theorem exists_chartCoeff_du_eq {k : Bool} {r : Surface} (h : r ∈ piece k) :
    ∃ ε : ℂ, ε ≠ 0 ∧ chartCoeff (fun p => dlog meridianSq p / 2) r =ᶠ[𝓝 (chartAt ℂ r r)] fun z =>
      ε * (deriv (fun z => (coords k ((chartAt ℂ r).symm z)).1) z /
        (coords k ((chartAt ℂ r).symm z)).1) := by
  obtain ⟨hs, -, h3⟩ := analyticAt_coords h
  cases k
  · refine ⟨1 / 2, by norm_num, (chartCoeff_du _ _).trans ?_⟩
    filter_upwards [h3.eventually_nhds] with z hz
    have h1 : meridianSq ∘ (chartAt ℂ r).symm =ᶠ[𝓝 z]
        fun z => (coords false ((chartAt ℂ r).symm z)).1 :=
      hz.mono fun y hy => meridianSq_of_mem_false hy
    show deriv (meridianSq ∘ (chartAt ℂ r).symm) z / (meridianSq ∘ (chartAt ℂ r).symm) z / 2 = _
    rw [h1.deriv_eq, h1.eq_of_nhds]
    ring
  · refine ⟨-1 / 2, by norm_num, (chartCoeff_du _ _).trans ?_⟩
    filter_upwards [h3.eventually_nhds, hs.eventually_analyticAt] with z hz hsz
    have h1 : meridianSq ∘ (chartAt ℂ r).symm =ᶠ[𝓝 z]
        fun z => ((coords true ((chartAt ℂ r).symm z)).1)⁻¹ :=
      hz.mono fun y hy => (meridianSq_of_mem_true hy).1
    show deriv (meridianSq ∘ (chartAt ℂ r).symm) z / (meridianSq ∘ (chartAt ℂ r).symm) z / 2 = _
    by_cases h0 : (coords true ((chartAt ℂ r).symm z)).1 = 0
    · rw [h1.eq_of_nhds, h0, inv_zero, div_zero, div_zero, zero_div, mul_zero]
    · rw [h1.deriv_eq, h1.eq_of_nhds, (hsz.differentiableAt.hasDerivAt.fun_inv h0).deriv]
      field_simp

/-- The zeros of `du` are the points with `w = 0`. -/
theorem meromorphicOrderAt_du_pos_iff {k : Bool} {r : Surface} (h : r ∈ piece k) :
    0 < meromorphicOrderAt (chartCoeff (fun p => dlog meridianSq p / 2) r) (chartAt ℂ r r) ↔
      (coords k r).2 = 0 := by
  obtain ⟨hs, hw, h3⟩ := analyticAt_coords h
  obtain ⟨h1, h2⟩ := deriv_of_sq_eq_poly hs hw (h3.mono fun z hz => coords_sq hz)
    (deriv_coords_ne_zero h)
  obtain ⟨ε, hε, hdu⟩ := exists_chartCoeff_du_eq h
  rw [meromorphicOrderAt_congr (mem_nhdsWithin_of_mem_nhds hdu)]
  have hr : (chartAt ℂ r).symm (chartAt ℂ r r) = r := (chartAt ℂ r).left_inv (mem_chart_source ℂ r)
  simp only [hr] at h1 h2
  have h4 := coords_sq h
  by_cases h0 : (coords k r).1 = 0
  · have hw0 : (coords k r).2 ≠ 0 := fun hw0 => by norm_num [h0, hw0, poly] at h4
    rw [fun_meromorphicOrderAt_mul (.const _ _) (hs.deriv.meromorphicAt.fun_div hs.meromorphicAt),
      fun_meromorphicOrderAt_div hs.deriv.meromorphicAt hs.meromorphicAt,
      hs.deriv.meromorphicOrderAt_eq, hs.meromorphicOrderAt_eq,
      hs.deriv.analyticOrderAt_eq_zero.2 (h1 hw0),
      hs.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by rwa [hr]) (h1 hw0),
      meromorphicOrderAt_const, if_neg hε, iff_false_right hw0]
    decide
  · rw [meromorphicOrderAt_pos_iff (analyticAt_const.fun_mul (hs.deriv.fun_div hs (by rwa [hr]))),
      mul_eq_zero, or_iff_right hε, div_eq_zero_iff, hr, or_iff_left h0]
    exact ⟨fun h5 => not_not.1 fun hw0 => h1 hw0 h5, fun hw0 => (h2 hw0).2.1⟩

/-- The derivative of the eigenvalue of the longitude where the first coordinate is stationary. -/
theorem hasDerivAt_longitudeValue {s w : ℂ → ℂ} {a w' : ℂ} (hs : HasDerivAt s 0 a)
    (hw : HasDerivAt w w' a) (h0 : s a ≠ 0) :
    HasDerivAt (fun z => longitudeValue (s z, w z)) ((s a ^ 2 - 1) / (2 * s a ^ 2) * w') a := by
  have hA : DifferentiableAt ℂ (fun s : ℂ => longitudePoly s / (2 * s ^ 2)) (s a) := by
    unfold longitudePoly
    fun_prop (disch := simpa using h0)
  have hB : DifferentiableAt ℂ (fun s : ℂ => (s ^ 2 - 1) / (2 * s ^ 2)) (s a) := by
    fun_prop (disch := simpa using h0)
  refine (((hA.hasDerivAt.comp a hs).add ((hB.hasDerivAt.comp a hs).mul hw)).congr_deriv
    (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  show (longitudePoly (s z) + (s z ^ 2 - 1) * w z) / (2 * s z ^ 2) = _
  rw [add_div, mul_div_right_comm]
  rfl

/-- With each symplectic basis of cycles the curve is a spectral curve. -/
theorem nonempty_spectralCurve {g : ℕ} {A B : Fin g → ℝ → Surface} (hAB : IsMarking A B) :
    Nonempty (SpectralCurve meridianSq longitude A B) := by
  obtain ⟨s, hs, hi⟩ := exists_finite_injOn
  refine (nonempty_spectralCurve_iff hAB (fun r => ⟨(meromorphicNFAt_meridianSq r).meromorphicAt,
    (meromorphicNFAt_longitude r).meromorphicAt⟩) ⟨s, hs, fun a ha b hb hab => hi ha hb ?_⟩
      (exists_regular_of_ne_zero (meromorphicNFAt_longitude complete) (by
        rw [longitude_complete]
        norm_num))).2 fun r hr => ?_
  · exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
  obtain ⟨k, h⟩ := exists_mem_piece r
  replace hr := (meromorphicOrderAt_du_pos_iff h).1 hr
  obtain ⟨hs, hw, h3⟩ := analyticAt_coords h
  obtain ⟨ε, hε, hdu⟩ := exists_chartCoeff_du_eq h
  have hrr : (chartAt ℂ r).symm (chartAt ℂ r r) = r := (chartAt ℂ r).left_inv (mem_chart_source ℂ r)
  have hs0 : (coords k r).1 ≠ 0 := fun h0 => by
    have h4 := coords_sq h
    norm_num [h0, hr, poly] at h4
  obtain ⟨hw', hs', hs''⟩ := (deriv_of_sq_eq_poly hs hw (h3.mono fun z hz => coords_sq hz)
    (deriv_coords_ne_zero h)).2 (by rwa [hrr])
  have hℓ : longitude r ≠ 0 := by
    rw [longitude_eq h]
    exact left_ne_zero_of_mul_eq_one (longitudeValue_mul_neg hs0 (coords_sq h))
  change deriv (chartCoeff (fun p => dlog meridianSq p / 2) r) (chartAt ℂ r r) ≠ 0 ∧
    AnalyticAt ℂ (longitude ∘ (chartAt ℂ r).symm) (chartAt ℂ r r) ∧ _
  refine ⟨?_, ?_, hℓ, ?_⟩
  · have hs0' : (coords k ((chartAt ℂ r).symm (chartAt ℂ r r))).1 ≠ 0 := by rwa [hrr]
    rw [hdu.deriv_eq, ((hs.deriv.differentiableAt.hasDerivAt.fun_div hs.differentiableAt.hasDerivAt
      hs0').const_mul ε).deriv, hs', zero_mul, sub_zero]
    exact mul_ne_zero hε (div_ne_zero (mul_ne_zero hs'' hs0') (pow_ne_zero 2 hs0'))
  · refine AnalyticAt.congr ?_ (h3.mono fun z hz => (longitude_eq hz).symm)
    simp only [longitudeValue, longitudePoly]
    fun_prop (disch := simpa [hrr] using hs0)
  · have h5 := (hasDerivAt_longitudeValue (hs' ▸ hs.differentiableAt.hasDerivAt)
      hw.differentiableAt.hasDerivAt (by rwa [hrr])).congr_of_eventuallyEq
        (f₁ := longitude ∘ (chartAt ℂ r).symm) (h3.mono fun z hz => longitude_eq hz)
    have h6 : (coords k r).1 ^ 2 - 1 ≠ 0 := fun h6 => by
      have h7 := coords_sq h
      rcases sq_eq_one_iff.1 (sub_eq_zero.1 h6) with e | e <;> norm_num [e, hr, poly] at h7
    change logDeriv (longitude ∘ (chartAt ℂ r).symm) (chartAt ℂ r r) ≠ 0
    rw [logDeriv_apply, h5.deriv, Function.comp_apply, hrr]
    exact div_ne_zero (mul_ne_zero (div_ne_zero h6 (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs0)))
      hw') hℓ

end FurtherTheory.FigureEightCurve

end
