/-
The two-form on connections in a slice for the based gauge transformations.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LoopCalculus

/-!
# The two-form on connections in a slice

A tangent vector of the connections is a sum of a based gauge direction and of a variation along
a finite-dimensional slice.  The two-form on two such sums has as terms only pairings of gauge
directions with connections and its values on the slice, none of which needs the connections to
be continuous; this is how it extends to connections of low regularity.

## Main results

* `QuasiHamiltonian.IsVariation.add`, `QuasiHamiltonian.loopTwoForm_add_left`: linearity.
* `QuasiHamiltonian.loopTwoForm_based`: the contraction with a based gauge direction.
* `QuasiHamiltonian.loopTwoForm_slice`: the two-form in a slice.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace QuasiHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {br : E →L[ℝ] E →L[ℝ] E}
  {B : E →L[ℝ] E →L[ℝ] ℝ} {A α β γ x y z : ℝ → E}

/-- The sum of two variations. -/
theorem IsVariation.add (hx : IsVariation br A α x) (hy : IsVariation br A β y) :
    IsVariation br A (α + β) (x + y) where
  apply_zero := by simp [hx.apply_zero, hy.apply_zero]
  continuousOn := hx.continuousOn.add hy.continuousOn
  hasDerivAt s hs := by
    refine ((hx.hasDerivAt s hs).add (hy.hasDerivAt s hs)).congr_deriv ?_
    simp only [Pi.add_apply, map_add]
    abel

/-- The two-form is additive in each argument. -/
theorem loopTwoForm_add_left (hx : ContinuousOn x (Icc 0 1)) (hy : ContinuousOn y (Icc 0 1))
    (hz : ContinuousOn z (Icc 0 1)) (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) (hγ : ContinuousOn γ (Icc 0 1)) :
    loopTwoForm B (x + y) (α + β) z γ = loopTwoForm B x α z γ + loopTwoForm B y β z γ := by
  have cB : ∀ {f g : ℝ → E}, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      IntervalIntegrable (fun s => B (f s) (g s)) volume 0 1 := fun hf hg =>
    ((B.continuous.comp_continuousOn hf).clm_apply hg).intervalIntegrable_of_Icc zero_le_one
  rw [loopTwoForm, loopTwoForm, loopTwoForm, ← mul_add,
    ← intervalIntegral.integral_add ((cB hx hγ).sub (cB hz hα)) ((cB hy hγ).sub (cB hz hβ))]
  refine congrArg (2⁻¹ * ·) (integral_congr fun s _ => ?_)
  simp only [Pi.add_apply, map_add, add_apply]
  ring

/-- A based gauge direction `η` has variation `-η`, and the two-form pairs it with `-β`. -/
theorem loopTwoForm_based (hanti : ∀ a b, br a b = -br b a) (hs : ∀ a b, B a b = B b a)
    (hinv : ∀ s b c, B (br (A s) b) c + B b (br (A s) c) = 0) (hA : ContinuousOn A (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) (hy : IsVariation br A β y) {η ηd : ℝ → E}
    (hηc : ContinuousOn η (Icc 0 1)) (hηdc : ContinuousOn ηd (Icc 0 1))
    (hη : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt η (ηd s) s) (h0 : η 0 = 0) (h1 : η 1 = 0) :
    loopTwoForm B (-η) (fun s => br (η s) (A s) - ηd s) y β =
      -∫ s in (0 : ℝ)..1, B (β s) (η s) := by
  have h := loopTwoForm_gauge hanti hs hinv hA hβ hy hηc hηdc hη (c := 0) (by simp [h0])
    continuousOn_const fun s _ => by simp
  simpa [h1] using h

/-- **The two-form in a slice.** -/
theorem loopTwoForm_slice (hanti : ∀ a b, br a b = -br b a) (hs : ∀ a b, B a b = B b a)
    (hinv : ∀ s b c, B (br (A s) b) c + B b (br (A s) c) = 0) (hA : ContinuousOn A (Icc 0 1))
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hx : IsVariation br A α x) (hy : IsVariation br A β y) {η ηd θ θd : ℝ → E}
    (hηc : ContinuousOn η (Icc 0 1)) (hηdc : ContinuousOn ηd (Icc 0 1))
    (hη : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt η (ηd s) s) (hη0 : η 0 = 0) (hη1 : η 1 = 0)
    (hθc : ContinuousOn θ (Icc 0 1)) (hθdc : ContinuousOn θd (Icc 0 1))
    (hθ : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt θ (θd s) s) (hθ0 : θ 0 = 0) (hθ1 : θ 1 = 0) :
    loopTwoForm B (-η + x) ((fun s => br (η s) (A s) - ηd s) + α) (-θ + y)
        ((fun s => br (θ s) (A s) - θd s) + β) =
      -(∫ s in (0 : ℝ)..1, B (br (θ s) (A s) - θd s) (η s)) -
        (∫ s in (0 : ℝ)..1, B (β s) (η s)) + (∫ s in (0 : ℝ)..1, B (α s) (θ s)) +
        loopTwoForm B x α y β := by
  have cδ : ∀ {f fd : ℝ → E}, ContinuousOn f (Icc 0 1) → ContinuousOn fd (Icc 0 1) →
      ContinuousOn (fun s => br (f s) (A s) - fd s) (Icc 0 1) := fun hf hfd =>
    ((br.continuous.comp_continuousOn hf).clm_apply hA).sub hfd
  have cB : ∀ {f g : ℝ → E}, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      IntervalIntegrable (fun s => B (f s) (g s)) volume 0 1 := fun hf hg =>
    ((B.continuous.comp_continuousOn hf).clm_apply hg).intervalIntegrable_of_Icc zero_le_one
  have hvθ : IsVariation br A (fun s => br (θ s) (A s) - θd s) (-θ) := by
    simpa using IsVariation.gaugeDirection hanti hθc hθ (c := 0) (by simp [hθ0]) continuousOn_const
      fun s _ => by simp
  rw [loopTwoForm_add_left hηc.neg hx.continuousOn (hθc.neg.add hy.continuousOn) (cδ hηc hηdc) hα
      ((cδ hθc hθdc).add hβ),
    loopTwoForm_based hanti hs hinv hA ((cδ hθc hθdc).add hβ) (hvθ.add hy) hηc hηdc hη hη0 hη1,
    loopTwoForm_swap, loopTwoForm_add_left hθc.neg hy.continuousOn hx.continuousOn (cδ hθc hθdc) hβ
      hα, loopTwoForm_based hanti hs hinv hA hα hx hθc hθdc hθ hθ0 hθ1,
    loopTwoForm_swap (x := x) (α := α)]
  simp only [Pi.add_apply, map_add, add_apply]
  rw [intervalIntegral.integral_add (cB (cδ hθc hθdc) hηc) (cB hβ hηc)]
  ring

end QuasiHamiltonian
