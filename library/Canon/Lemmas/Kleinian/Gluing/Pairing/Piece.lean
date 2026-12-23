/-
One piece of a piecewise linear map between bent surfaces, read at infinity.
-/
import Canon.Lemmas.Hyperbolic.Reflection.LinearCoordinates
import Canon.Lemmas.Kleinian.Gluing.Pairing.Distortion
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A piece of the pairing map

A null vector over a cone of future vectors in the common part of some orthogonal planes is the sum
of its foot in the cone and of a nonnegative combination of the inner normals.  A linear map of
the cone onto one in the common part of the corresponding planes of another bent surface gives a
map of these null vectors, the normal part being scaled so that the image is null.  If the forms
of the two cones are comparable the map changes the Euclidean distances by bounded factors.

## Main definitions and results

* `Kleinian.Gluing.Pairing.Piece`: a piece, with `source` and `map`.
* `Kleinian.Gluing.Pairing.Piece.map_map_symm`: the reversed piece gives the inverse.
* `Kleinian.Gluing.Pairing.Piece.continuousOn_map`: continuity, also at null vertices.
* `Kleinian.Gluing.Pairing.Piece.neg_lorentz_map_le`: the distortion of the distances.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (κ : Type*) [Fintype κ]

/-- A piece: coordinates (foot, normal part) on `ℝ⁴` for both surfaces and a cone of feet on which
the two forms are comparable. -/
structure Piece where
  /-- The coordinates of the first surface. -/
  chart : (E × (κ → ℝ)) ≃ₗ[ℝ] (Fin 4 → ℝ)
  /-- The coordinates of the second surface. -/
  chart' : (E × (κ → ℝ)) ≃ₗ[ℝ] (Fin 4 → ℝ)
  /-- The form of the feet on the first surface. -/
  form : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  /-- The form of the feet on the second surface. -/
  form' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  /-- The normals are orthonormal and orthogonal to the feet. -/
  lorentz_chart : ∀ x y, lorentz (chart x) (chart y) = -form x.1 y.1 + ∑ i, x.2 i * y.2 i
  /-- The same on the second surface. -/
  lorentz_chart' : ∀ x y, lorentz (chart' x) (chart' y) = -form' x.1 y.1 + ∑ i, x.2 i * y.2 i
  /-- The cone of feet. -/
  cone : Set E
  /-- It is closed. -/
  isClosed_cone : IsClosed cone
  /-- It is a cone. -/
  smul_mem : ∀ a ∈ cone, ∀ r : ℝ, 0 ≤ r → r • a ∈ cone
  /-- The factor of comparison. -/
  L : ℝ
  /-- The forms are comparable. -/
  comparable : Comparable L form form' cone
  /-- The feet are future vectors. -/
  future : ∀ a ∈ cone, a ≠ 0 → 0 < chart (a, 0) 0
  /-- The feet of the second surface are future vectors. -/
  future' : ∀ a ∈ cone, a ≠ 0 → 0 < chart' (a, 0) 0

namespace Piece

variable {E κ} (P : Piece E κ)

/-- The reversed piece. -/
def symm : Piece E κ where
  chart := P.chart'
  chart' := P.chart
  form := P.form'
  form' := P.form
  lorentz_chart := P.lorentz_chart'
  lorentz_chart' := P.lorentz_chart
  cone := P.cone
  isClosed_cone := P.isClosed_cone
  smul_mem := P.smul_mem
  L := P.L
  comparable := P.comparable.symm
  future := P.future'
  future' := P.future

/-- The null vectors over the cone. -/
def source : Set (Fin 4 → ℝ) :=
  {v | (P.chart.symm v).1 ∈ P.cone ∧ (∀ i, 0 ≤ (P.chart.symm v).2 i) ∧ lorentz v v = 0}

/-- The factor by which the normal part is scaled. -/
def scale (a : E) : ℝ := √(P.form' a a / P.form a a)

/-- The map on null vectors. -/
def map (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  P.chart' ((P.chart.symm v).1, P.scale (P.chart.symm v).1 • (P.chart.symm v).2)

/-- The coordinates of the image. -/
theorem chart'_symm_map (v : Fin 4 → ℝ) :
    P.chart'.symm (P.map v) =
      ((P.chart.symm v).1, P.scale (P.chart.symm v).1 • (P.chart.symm v).2) :=
  P.chart'.symm_apply_apply _

/-- The form at the foot of a null vector is the square of the length of its normal part. -/
theorem form_eq_sum_sq {v : Fin 4 → ℝ} (hv : lorentz v v = 0) :
    P.form (P.chart.symm v).1 (P.chart.symm v).1 = ∑ i, (P.chart.symm v).2 i ^ 2 := by
  have h := P.lorentz_chart (P.chart.symm v) (P.chart.symm v)
  rw [LinearEquiv.apply_symm_apply, hv] at h
  simp only [sq]
  linarith

/-- The product of the normal parts of two null vectors is at most the geometric mean of the
forms at their feet. -/
theorem sum_mul_le {v w : Fin 4 → ℝ} (hv : lorentz v v = 0) (hw : lorentz w w = 0) :
    ∑ i, (P.chart.symm v).2 i * (P.chart.symm w).2 i ≤
      √(P.form (P.chart.symm v).1 (P.chart.symm v).1 *
        P.form (P.chart.symm w).1 (P.chart.symm w).1) := by
  rw [P.form_eq_sum_sq hv, P.form_eq_sum_sq hw]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Where the form vanishes at the foot the normal part vanishes. -/
theorem snd_eq_zero {v : Fin 4 → ℝ} (hv : lorentz v v = 0)
    (h : P.form (P.chart.symm v).1 (P.chart.symm v).1 = 0) : (P.chart.symm v).2 = 0 := by
  rw [P.form_eq_sum_sq hv, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h
  exact funext fun i => by simpa using h i (Finset.mem_univ i)

/-- The squared length of the scaled normal part is the second form at the foot. -/
theorem scale_sq_mul {v : Fin 4 → ℝ} (hv : v ∈ P.source) :
    P.scale (P.chart.symm v).1 ^ 2 * ∑ i, (P.chart.symm v).2 i ^ 2 =
      P.form' (P.chart.symm v).1 (P.chart.symm v).1 := by
  obtain ⟨ha, -, h0⟩ := hv
  set a := (P.chart.symm v).1
  rw [← P.form_eq_sum_sq h0, scale,
    Real.sq_sqrt (div_nonneg (P.comparable.nonneg' a ha a ha) (P.comparable.nonneg a ha a ha))]
  rcases eq_or_ne (P.form a a) 0 with h | h
  · have h1 := P.comparable.le a ha a ha
    rw [h, mul_zero] at h1
    rw [h, mul_zero, le_antisymm h1 (P.comparable.nonneg' a ha a ha)]
  · exact div_mul_cancel₀ _ h

/-- The image of a null vector over the cone is one over the cone of the second surface. -/
theorem map_mem_source {v : Fin 4 → ℝ} (hv : v ∈ P.source) : P.map v ∈ P.symm.source := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · show (P.chart'.symm (P.map v)).1 ∈ P.cone
    rw [chart'_symm_map]
    exact hv.1
  · show 0 ≤ (P.chart'.symm (P.map v)).2 i
    rw [chart'_symm_map]
    exact mul_nonneg (Real.sqrt_nonneg _) (hv.2.1 i)
  · have h := P.scale_sq_mul hv
    rw [Finset.mul_sum] at h
    rw [map, P.lorentz_chart']
    simp only [Pi.smul_apply, smul_eq_mul, ← h]
    rw [neg_add_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **The reversed piece gives the inverse.** -/
theorem map_map_symm {v : Fin 4 → ℝ} (hv : v ∈ P.source) : P.symm.map (P.map v) = v := by
  obtain ⟨ha, -, h0⟩ := hv
  show P.chart ((P.chart'.symm (P.map v)).1,
    P.symm.scale (P.chart'.symm (P.map v)).1 • (P.chart'.symm (P.map v)).2) = v
  rw [chart'_symm_map, smul_smul]
  have key : (P.symm.scale (P.chart.symm v).1 * P.scale (P.chart.symm v).1) •
      (P.chart.symm v).2 = (P.chart.symm v).2 := by
    rcases eq_or_ne (P.form (P.chart.symm v).1 (P.chart.symm v).1) 0 with h | h
    · rw [P.snd_eq_zero h0 h, smul_zero]
    · have h' : P.form' (P.chart.symm v).1 (P.chart.symm v).1 ≠ 0 := fun h' => by
        have h1 := P.comparable.ge _ ha _ ha
        rw [h', mul_zero] at h1
        exact h (le_antisymm h1 (P.comparable.nonneg _ ha _ ha))
      have hp : 0 ≤ P.form (P.chart.symm v).1 (P.chart.symm v).1 :=
        P.comparable.nonneg _ ha _ ha
      have hp' : 0 ≤ P.form' (P.chart.symm v).1 (P.chart.symm v).1 :=
        P.comparable.nonneg' _ ha _ ha
      simp only [scale, symm]
      rw [← Real.sqrt_mul (div_nonneg hp hp'), div_mul_div_cancel₀ h', div_self h, Real.sqrt_one,
        one_smul]
  rw [key]
  exact P.chart.apply_symm_apply v

/-- The map is positively homogeneous. -/
theorem map_smul {r : ℝ} (hr : r ≠ 0) (v : Fin 4 → ℝ) : P.map (r • v) = r • P.map v := by
  have hs : P.scale (r • (P.chart.symm v).1) = P.scale (P.chart.symm v).1 := by
    simp only [scale, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hr, mul_div_mul_left _ _ hr]
  have hv : P.chart.symm (r • v) = r • P.chart.symm v := LinearEquiv.map_smul _ r v
  simp only [map, hv, Prod.smul_fst, Prod.smul_snd, hs]
  rw [← LinearEquiv.map_smul, Prod.smul_mk, smul_comm r]

/-- Positive multiples of null vectors over the cone are over it. -/
theorem smul_mem_source {v : Fin 4 → ℝ} (hv : v ∈ P.source) {r : ℝ} (hr : 0 ≤ r) :
    r • v ∈ P.source := by
  refine ⟨?_, fun i => ?_, by simp [hv.2.2]⟩
  · simpa using P.smul_mem _ hv.1 r hr
  · simpa using mul_nonneg hr (hv.2.1 i)

/-- The null vectors over the cone form a closed set. -/
theorem isClosed_source : IsClosed P.source := by
  have hc : Continuous fun v => P.chart.symm v := LinearMap.continuous_of_finiteDimensional
    (P.chart.symm : (Fin 4 → ℝ) →ₗ[ℝ] E × (κ → ℝ))
  refine (P.isClosed_cone.preimage (continuous_fst.comp hc)).inter (IsClosed.inter ?_ ?_)
  · show IsClosed {v | ∀ i, 0 ≤ (P.chart.symm v).2 i}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const ((continuous_apply i).comp (continuous_snd.comp hc))
  · exact isClosed_eq ((continuous_form lorentz).comp (continuous_id.prodMk continuous_id))
      continuous_const

/-- A nonzero null vector over the cone points to the future. -/
theorem zero_lt_of_mem {v : Fin 4 → ℝ} (hv : v ∈ P.source) (hne : v ≠ 0) : 0 < v 0 := by
  obtain ⟨ha, -, h0⟩ := hv
  set a := (P.chart.symm v).1
  have ha0 : a ≠ 0 := fun h => hne (by
    have hc := P.snd_eq_zero h0 (by simp [show (P.chart.symm v).1 = 0 from h])
    rw [← P.chart.apply_symm_apply v, ← Prod.mk.eta (p := P.chart.symm v), hc,
      show (P.chart.symm v).1 = 0 from h]
    exact map_zero P.chart)
  set u := P.chart (a, 0)
  have hu0 : 0 < u 0 := P.future a ha ha0
  have huu : lorentz u u ≤ 0 := by
    simp only [u, P.lorentz_chart]
    simpa using P.comparable.nonneg a ha a ha
  have huv : lorentz u v = -P.form a a := by
    have e := P.lorentz_chart (a, 0) (P.chart.symm v)
    rw [LinearEquiv.apply_symm_apply] at e
    simpa [u, a] using e
  rcases eq_or_ne (P.form a a) 0 with hp | hp
  · have : v = u := by
      rw [← P.chart.apply_symm_apply v, ← Prod.mk.eta (p := P.chart.symm v),
        P.snd_eq_zero h0 hp]
    rwa [this]
  · by_contra hv0
    have hp' : 0 < P.form a a := (P.comparable.nonneg a ha a ha).lt_of_ne' hp
    rw [lorentz_apply] at h0 huu huv
    have hc : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤ (u 0 * v 0) ^ 2 := by
      rw [mul_pow]
      refine le_trans ?_ (mul_le_mul (show u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 ≤ u 0 ^ 2 by nlinarith)
        (show v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ v 0 ^ 2 by nlinarith) (by positivity) (sq_nonneg _))
      nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
        sq_nonneg (u 2 * v 3 - u 3 * v 2)]
    have hle : u 0 * v 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0.le (not_lt.1 hv0)
    have := abs_le_of_sq_le_sq (b := -(u 0 * v 0)) (by simpa using hc) (by linarith)
    linarith [(abs_le.1 this).1]

/-- The image of a nonzero null vector is not zero. -/
theorem map_ne_zero {v : Fin 4 → ℝ} (hv : v ∈ P.source) (hne : v ≠ 0) : P.map v ≠ 0 := fun h => by
  have := P.map_map_symm hv
  rw [h] at this
  exact hne (by
    rw [← this, map, map_zero]
    simp)

/-- The map is continuous on the null vectors over the cone. -/
theorem continuousOn_map [FiniteDimensional ℝ E] : ContinuousOn P.map P.source := by
  have hc : Continuous fun v => P.chart.symm v := LinearMap.continuous_of_finiteDimensional
    (P.chart.symm : (Fin 4 → ℝ) →ₗ[ℝ] E × (κ → ℝ))
  have hc' : Continuous P.chart' := LinearMap.continuous_of_finiteDimensional
    (P.chart' : E × (κ → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
  have hf : ∀ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
      Continuous fun v => B (P.chart.symm v).1 (P.chart.symm v).1 := fun B =>
    (continuous_form B).comp ((continuous_fst.comp hc).prodMk (continuous_fst.comp hc))
  refine hc'.comp_continuousOn ((continuous_fst.comp hc).continuousOn.prodMk
    (continuousOn_pi.2 fun i v hv => ?_))
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsnd : Continuous fun v => (P.chart.symm v).2 i :=
    (continuous_apply i).comp (continuous_snd.comp hc)
  rcases eq_or_ne (P.form (P.chart.symm v).1 (P.chart.symm v).1) 0 with h | h
  · have h0 : (P.chart.symm v).2 i = 0 := by rw [P.snd_eq_zero hv.2.2 h]; rfl
    rw [ContinuousWithinAt, h0, mul_zero]
    refine squeeze_zero_norm' (a := fun w => √P.L * |(P.chart.symm w).2 i|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, scale, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (P.comparable.sqrt_div_le hw.1) (abs_nonneg _)
    · have := ((hsnd.abs.const_mul √P.L).tendsto v).mono_left
        (nhdsWithin_le_nhds (s := P.source))
      simpa [h0] using this
  · exact ((((hf P.form').continuousAt.div (hf P.form).continuousAt h)).sqrt.mul
      hsnd.continuousAt).continuousWithinAt

/-- **The distortion.** The products of null vectors over the cone change at most by a bounded
factor. -/
theorem neg_lorentz_map_le {v w : Fin 4 → ℝ} (hv : v ∈ P.source) (hw : w ∈ P.source) :
    -lorentz (P.map v) (P.map w) ≤ 3 * P.L ^ 2 * -lorentz v w := by
  have h := P.comparable.sub_le hv.1 hw.1 (P.sum_mul_le hv.2.2 hw.2.2)
  have e : lorentz v w = -P.form (P.chart.symm v).1 (P.chart.symm w).1 +
      ∑ i, (P.chart.symm v).2 i * (P.chart.symm w).2 i := by
    rw [← P.lorentz_chart, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [map, map, P.lorentz_chart', e]
  simp only [scale, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h ⊢
  calc _ = P.form' (P.chart.symm v).1 (P.chart.symm w).1 - ∑ i,
        √(P.form' (P.chart.symm v).1 (P.chart.symm v).1 /
            P.form (P.chart.symm v).1 (P.chart.symm v).1) *
          √(P.form' (P.chart.symm w).1 (P.chart.symm w).1 /
            P.form (P.chart.symm w).1 (P.chart.symm w).1) *
          ((P.chart.symm v).2 i * (P.chart.symm w).2 i) := by
        rw [neg_add, neg_neg, sub_eq_add_neg]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith

end Piece

end Kleinian.Gluing.Pairing
