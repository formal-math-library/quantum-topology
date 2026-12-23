/-
Poles over a half turn about the marked point.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Topology.Instances.Matrix

/-!
# Poles over a half turn about the marked point

The half turn `z ↦ -1 / z` of the upper half-plane about `i` is `-1` in the coordinate
`(z - i) / (z + i)`.  A frame `A` off `i` that is invariant under it is glued to a frame on a disc
round `i` by the matrix with the entry `a / s + b / s ^ 2` above the diagonal, `s = z - i`, exactly
for `a + i b = 0`: only then is this polar part even in that coordinate.

## Main definitions and results

* `FurtherNotions.ThetaIdentification.halfTurn`: the half turn.
* `FurtherNotions.ThetaIdentification.polarFrame`: the frames for `a + i b = 0`;
  `FurtherNotions.ThetaIdentification.add_I_mul_eq_zero`: there are none otherwise.
-/

open scoped MatrixGroups Topology
open Filter UpperHalfPlane

noncomputable section

namespace FurtherNotions.ThetaIdentification

/-- The half turn of the upper half-plane about `i`. -/
def halfTurn : SL(2, ℝ) :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩

/-- The translate by the half turn. -/
theorem coe_halfTurn_smul (z : ℍ) : ((halfTurn • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [halfTurn, div_neg]

/-- The matrix with the polar part `a / s + b / s ^ 2` above the diagonal. -/
def polarLoop (a b s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, a * s⁻¹ + b * (s ^ 2)⁻¹; 0, 1]

/-- A frame off `i` with a pole of order two there, even under the half turn. -/
def polarFrame (b z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, b / 4 * ((z + Complex.I) / (z - Complex.I)) ^ 2; 0, 1]

/-- A point of the upper half-plane is not `-i`. -/
theorem coe_add_I_ne_zero (z : ℍ) : (z : ℂ) + Complex.I ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 := z.im_pos
  simp at h1
  linarith

/-- The frame is invariant under the half turn. -/
theorem polarFrame_smul (b : ℂ) (z : ℍ) :
    polarFrame b ((halfTurn • z : ℍ) : ℂ) = polarFrame b z := by
  have h1 : -(z : ℂ)⁻¹ + Complex.I = Complex.I * (z : ℂ)⁻¹ * (z + Complex.I) := by
    field_simp [z.ne_zero]
    linear_combination -Complex.I_sq
  have h2 : -(z : ℂ)⁻¹ - Complex.I = -(Complex.I * (z : ℂ)⁻¹) * (z - Complex.I) := by
    field_simp [z.ne_zero]
    linear_combination -Complex.I_sq
  have h3 : Complex.I * (z : ℂ)⁻¹ ≠ 0 := mul_ne_zero Complex.I_ne_zero (inv_ne_zero z.ne_zero)
  rw [polarFrame, polarFrame, coe_halfTurn_smul, h1, h2, neg_mul, div_neg, mul_div_mul_left _ _ h3,
    neg_sq]

/-- The frame is glued to a constant one when the residue `a` is `-i b`. -/
theorem polarFrame_mul_polarLoop (b : ℂ) {s : ℂ} (hs : s ≠ 0) :
    polarFrame b (Complex.I + s) * polarLoop (-Complex.I * b) b s = !![1, b / 4; 0, 1] := by
  have h : b / 4 * ((Complex.I + s + Complex.I) / (Complex.I + s - Complex.I)) ^ 2 +
      (-Complex.I * b * s⁻¹ + b * (s ^ 2)⁻¹) = b / 4 := by
    rw [add_sub_cancel_left]
    field_simp
    linear_combination 4 * b * Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polarFrame, polarLoop, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination h

/-- **The polar part is even**: when the loop with the polar part `a / s + b / s ^ 2` glues a frame
off `i` that is invariant under the half turn to a frame on a disc round `i`, then
`a + i b = 0`. -/
theorem add_I_mul_eq_zero {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (hA : ∀ z : ℍ, (z : ℂ) ≠ Complex.I → A ((halfTurn • z : ℍ) : ℂ) = A z)
    (hB : ContinuousAt B 0) (hB0 : (B 0).det = 1)
    (hBA : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s = A (Complex.I + s) * polarLoop a b s) :
    a + Complex.I * b = 0 := by
  -- the half turn in the coordinate at `i`
  let φ : ℂ → ℂ := fun s => -(Complex.I + s)⁻¹ - Complex.I
  have hI : Complex.I + 0 ≠ 0 := by simp
  have him : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im := by
    refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun _ => (0 : ℝ))
      (g := fun s : ℂ => (Complex.I + s).im) continuousAt_const ?_ (by simp))
    exact (Complex.continuous_im.comp (continuous_const.add continuous_id)).continuousAt
  have hφi : ∀ s, 0 < (Complex.I + s).im →
      φ s = -(Complex.I * s) / (Complex.I + s) := fun s hs => by
    have h0 : Complex.I + s ≠ 0 := fun h => by simp [h] at hs
    simp only [φ]
    field_simp
    linear_combination -Complex.I_sq
  have hφ0 : φ 0 = 0 := by rw [hφi 0 (by simp)]; simp
  have hφc : ContinuousAt φ 0 :=
    (((continuous_const.add continuous_id).continuousAt.inv₀ hI).neg).sub continuousAt_const
  have hφt : Tendsto φ (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hφc.tendsto
      rw [hφ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [him, eventually_mem_nhdsWithin] with s hs hs0
      rw [hφi s hs]
      have h0 : Complex.I + s ≠ 0 := fun h => by simp [h] at hs
      exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hs0)) h0
  have hent : ∀ i j, ContinuousAt (fun s => B s i j) 0 := fun i j =>
    continuousAt_pi.1 (continuousAt_pi.1 hB i) j
  have key : ∀ i, -2 * (a + Complex.I * b) * B 0 i 0 = 0 := fun i => by
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        (-2 * (a + Complex.I * b) + s * (Complex.I * a - b)) * B s i 0 =
          s * (B (φ s) i 1 - B s i 1) := by
      filter_upwards [hBA, hφt.eventually hBA, him, eventually_mem_nhdsWithin] with s h1 h2 hs hs0
      have hz : ((⟨Complex.I + s, hs⟩ : ℍ) : ℂ) ≠ Complex.I := fun h => hs0 (by simpa using h)
      have h3 : A (Complex.I + φ s) = A (Complex.I + s) := by
        refine Eq.trans ?_ (hA _ hz)
        rw [coe_halfTurn_smul]
        congr 1
        simp [φ]
      have h4 : (φ s)⁻¹ = -s⁻¹ + Complex.I := by
        have h0 : Complex.I + s ≠ 0 := fun h => by simp [h] at hs
        have hs0' : s ≠ 0 := hs0
        rw [hφi s hs]
        field_simp
        linear_combination -s * Complex.I_sq
      rw [h3] at h2
      have e0 : ∀ t x, (A x * polarLoop a b t) i 0 = A x i 0 := fun t x => by
        simp [polarLoop, Matrix.mul_apply, Fin.sum_univ_two]
      have e1 : ∀ t x, (A x * polarLoop a b t) i 1 =
          A x i 0 * (a * t⁻¹ + b * t⁻¹ ^ 2) + A x i 1 := fun t x => by
        simp [polarLoop, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1, h2, e0, e1, e1, h4]
      have hs0' : s ≠ 0 := hs0
      field_simp
      linear_combination -(s ^ 2 * b * A (Complex.I + s) i 0) * Complex.I_sq
    have hs0 : Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hl : Tendsto (fun s => (-2 * (a + Complex.I * b) + s * (Complex.I * a - b)) * B s i 0)
        (𝓝[≠] 0) (𝓝 ((-2 * (a + Complex.I * b) + 0 * (Complex.I * a - b)) * B 0 i 0)) :=
      (tendsto_const_nhds.add (hs0.mul tendsto_const_nhds)).mul
        ((hent i 0).tendsto.mono_left nhdsWithin_le_nhds)
    have hr : Tendsto (fun s => s * (B (φ s) i 1 - B s i 1)) (𝓝[≠] 0)
        (𝓝 (0 * (B 0 i 1 - B 0 i 1))) :=
      hs0.mul ((((hent i 1).tendsto.mono_left nhdsWithin_le_nhds).comp hφt).sub
        ((hent i 1).tendsto.mono_left nhdsWithin_le_nhds))
    have h := tendsto_nhds_unique (hl.congr' hev) hr
    rwa [zero_mul, zero_mul, add_zero] at h
  by_contra h
  have h0 : ∀ i, B 0 i 0 = 0 := fun i =>
    (mul_eq_zero.1 (key i)).resolve_left (mul_ne_zero (by norm_num) h)
  rw [Matrix.det_fin_two, h0, h0] at hB0
  simp at hB0

/-- The half turn fixes the marked point. -/
theorem halfTurn_smul_I : halfTurn • UpperHalfPlane.I = UpperHalfPlane.I :=
  UpperHalfPlane.ext (by rw [coe_halfTurn_smul]; simp)

end FurtherNotions.ThetaIdentification
