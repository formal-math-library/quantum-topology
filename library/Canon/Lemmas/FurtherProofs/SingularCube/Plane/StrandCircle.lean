/-
A circle is born beside a strand, a tube joins them, and the circle dies.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.TubeSaddles
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Generators
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Profile

/-!
# A circle beside a strand

The tube which joins a circle with a strand is a saddle and its inverse.  The saddles cancel with
the birth and the death of the circle.

## Main definition

* `FurtherProofs.SingularCube.bandStrand`: the function of the strand.

## Main result

* `FurtherProofs.SingularCube.LinkGroups.exists_death_tube_birth_of_strand`
-/

open Set Filter Function Manifold
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### The functions -/

/-- The function of the strand. -/
def bandStrand (w : ℂ) : ℝ := w.re - √(1 + w.im ^ 2)

theorem contDiff_bandStrand : ContDiff ℝ ∞ bandStrand :=
  Complex.reCLM.contDiff.sub
    ((contDiff_const.add (Complex.imCLM.contDiff.pow 2)).sqrt fun w => by positivity)

theorem bandStrand_eq_zero_iff (w : ℂ) : bandStrand w = 0 ↔ 0 ≤ w.re ∧ bandSaddle 0 w = 0 := by
  rw [bandStrand, sub_eq_zero, bandSaddle_zero]
  constructor
  · intro h
    have h1 : 0 ≤ w.re := h ▸ Real.sqrt_nonneg _
    refine ⟨h1, ?_⟩
    rw [bandProfile_of_le (by linarith), h, Real.sq_sqrt (by positivity)]
    ring
  · rintro ⟨h1, h2⟩
    rw [bandProfile_of_le (by linarith)] at h2
    rw [show 1 + w.im ^ 2 = w.re ^ 2 by linarith, Real.sqrt_sq h1]

theorem fderiv_bandStrand_ne_zero (w : ℂ) : fderiv ℝ bandStrand w ≠ 0 := fun h => by
  have h1 := (h ▸ (contDiff_bandStrand.differentiable (by simp) w).hasFDerivAt :
    HasFDerivAt bandStrand (0 : ℂ →L[ℝ] ℝ) w).comp_hasDerivAt (f := fun x : ℝ => (⟨x, w.im⟩ : ℂ))
      w.re (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_id' w.re).prodMk (hasDerivAt_const w.re w.im)))
  have h2 := h1.unique ((hasDerivAt_id' w.re).sub_const (√(1 + w.im ^ 2)))
  exact zero_ne_one h2

/-- The profile of the other strand. -/
private def strandProfile (x : ℝ) : ℝ :=
  bandProfile x - 500 * (smoothTransition (-x) * smoothTransition (x + 22))

private theorem strandProfile_of_nonneg {x : ℝ} (hx : 0 ≤ x) : strandProfile x = x ^ 2 - 1 := by
  rw [strandProfile, smoothTransition.zero_of_nonpos (x := -x) (by linarith),
    bandProfile_of_le (by linarith)]
  ring

private theorem strandProfile_neg {x : ℝ} (hx : x < 0) : strandProfile x < 0 := by
  have h1 := mul_nonneg (smoothTransition.nonneg (-x)) (smoothTransition.nonneg (x + 22))
  rcases lt_or_ge (-1) x with h2 | h2
  · have h3 := bandProfile_le x
    rw [strandProfile]
    nlinarith
  rcases lt_or_ge x (-21) with h3 | h3
  · rw [strandProfile, bandProfile, smoothTransition.one_of_one_le (x := -x - 20) (by linarith)]
    nlinarith
  · rw [strandProfile, smoothTransition.one_of_one_le (x := -x) (by linarith),
      smoothTransition.one_of_one_le (by linarith)]
    nlinarith [bandProfile_le x]

private theorem strandProfile_pos_iff (x : ℝ) : 0 < strandProfile x ↔ 1 < x := by
  rcases lt_or_ge x 0 with h | h
  · exact iff_of_false (strandProfile_neg h).not_gt (by linarith)
  · rw [strandProfile_of_nonneg h, sub_pos, one_lt_sq_iff₀ h]

private theorem deriv_strandProfile_ne_zero {x : ℝ} (hx : strandProfile x = 0) :
    deriv strandProfile x ≠ 0 := by
  have h1 : 0 ≤ x := not_lt.1 fun h => (strandProfile_neg h).ne hx
  have h2 : 0 < x := h1.lt_of_ne fun h => by
    rw [← h, strandProfile_of_nonneg le_rfl] at hx
    norm_num at hx
  have h3 : strandProfile =ᶠ[𝓝 x] bandProfile := by
    filter_upwards [lt_mem_nhds h2] with y hy
    rw [strandProfile_of_nonneg hy.le, bandProfile_of_le (by linarith)]
  rw [h3.deriv_eq]
  exact deriv_bandProfile_ne_zero (h3.self_of_nhds ▸ hx)

/-- The profile after the band. -/
private def joinedProfile (x : ℝ) : ℝ := bandProfile x + 2 * smoothTransition (2 - x ^ 2)

private theorem exists_joinedProfile_eq (x : ℝ) :
    ∃ c > 0, joinedProfile x = c * (1 - 2 * smoothTransition (-x - 20)) := by
  have h1 := smoothTransition.nonneg (2 - x ^ 2)
  refine ⟨x ^ 2 - 1 + 2 * smoothTransition (2 - x ^ 2), ?_, ?_⟩
  · rcases le_or_gt (x ^ 2) 1 with h2 | h2
    · rw [smoothTransition.one_of_one_le (by linarith)]
      nlinarith
    · linarith
  · rw [joinedProfile, bandProfile]
    rcases le_or_gt (-20) x with h2 | h2
    · rw [smoothTransition.zero_of_nonpos (x := -x - 20) (by linarith)]
      ring
    · rw [smoothTransition.zero_of_nonpos (x := 2 - x ^ 2) (by nlinarith)]
      ring

private theorem joinedProfile_pos_iff (x : ℝ) : 0 < joinedProfile x ↔ -41 / 2 < x := by
  obtain ⟨c, hc, h⟩ := exists_joinedProfile_eq x
  rw [h, mul_pos_iff_of_pos_left hc]
  constructor
  · intro h1
    by_contra! h2
    have h3 := smoothTransition.monotone (show 1 / 2 ≤ -x - 20 by linarith)
    rw [Real.smoothTransition_half] at h3
    linarith
  · intro h1
    linarith [Real.smoothTransition_lt_half (x := -x - 20) (by linarith)]

private theorem deriv_joinedProfile_ne_zero {x : ℝ} (hx : joinedProfile x = 0) :
    deriv joinedProfile x ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_joinedProfile_eq x
  have h1 : x < -20 := by
    by_contra! h1
    rw [hx, smoothTransition.zero_of_nonpos (by linarith)] at h
    linarith
  have h2 : joinedProfile =ᶠ[𝓝 x] bandProfile := by
    filter_upwards [gt_mem_nhds h1] with y hy
    rw [joinedProfile, smoothTransition.zero_of_nonpos (by nlinarith)]
    ring
  rw [h2.deriv_eq]
  exact deriv_bandProfile_ne_zero (h2.self_of_nhds ▸ hx)

private theorem bandSaddle_one_eq_zero_iff (w : ℂ) :
    bandSaddle 1 w = 0 ↔ w.im ^ 2 = joinedProfile w.re := by
  have h1 := smoothTransition.nonneg (2 - w.re ^ 2)
  have h2 := smoothTransition.le_one (2 - w.re ^ 2)
  have h3 := smoothTransition.nonneg (9 - w.im ^ 2)
  have h4 := smoothTransition.le_one (9 - w.im ^ 2)
  rcases le_or_gt (2 - w.re ^ 2) 0 with h5 | h5
  · rw [bandSaddle, joinedProfile, smoothTransition.zero_of_nonpos h5]
    constructor <;> intro h <;> linarith
  rcases le_or_gt (w.im ^ 2) 8 with h6 | h6
  · rw [bandSaddle, joinedProfile, smoothTransition.one_of_one_le (x := 9 - w.im ^ 2) (by linarith)]
    constructor <;> intro h <;> linarith
  · have h7 := bandProfile_le w.re
    have h8 := mul_le_one₀ h2 h3 h4
    refine iff_of_false (fun h => ?_) fun h => ?_
    · rw [bandSaddle] at h
      linarith
    · rw [joinedProfile] at h
      linarith

/-! ### The cancellation -/

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {U L₀ : Set Y} {T : LinkGroups U L₀} {l : ℂ × ℝ → Y}

/-- **A circle is born beside a strand, a tube joins them, and the circle dies.** -/
theorem LinkGroups.exists_death_tube_birth_of_strand (hl : IsChartOff U l) {L₁ L : Set Y}
    (hL₁ : ∀ p, tubeChart l p ∈ L₁ ↔ bandStrand p.1 = 0 ∧ p.2 = 0)
    (hL : ∀ p, tubeChart l p ∈ L ↔ bandSaddle 0 p.1 = 0 ∧ p.2 = 0)
    (hLL₁ : ∀ y ∉ range l, y ∈ L₁ ↔ y ∈ L) {b : T.Group L₁ →+ T.Group L}
    {d : T.Group L →+ T.Group L₁} (hb : T.IsGrowth (tubeChart l) L₁ L b)
    (hd : T.IsGrowth (tubeChart l) L L₁ d) {θ : T.Group L →+ T.Group L}
    (hθ : T.IsMap (tubeSurface (columnBand l) L) (-3) 3 L L θ) :
    (∃ s : ℤˣ, ∀ x, d (θ (b x)) = s • x) ∧ ∃ s : ℤˣ, ∀ x, θ x = s • θ (b (d (θ x))) := by
  obtain ⟨L₃, m, m', hm, hm', hL₃, hLL₃, s, hs⟩ := T.exists_saddles_of_tube hl hL hθ
  have hS := smoothTransition.contDiff (n := ⊤)
  have hp := contDiff_bandProfile
  have hc₁ : ContDiff ℝ ∞ strandProfile := by
    unfold strandProfile
    fun_prop
  have hc₃ : ContDiff ℝ ∞ joinedProfile := by
    unfold joinedProfile
    fun_prop
  have hr (x : ℝ) (hx : 22 ≤ |x|) :
      strandProfile x = bandProfile x ∧ bandProfile x = joinedProfile x := by
    have h1 : smoothTransition (-x) * smoothTransition (x + 22) = 0 := by
      rcases le_abs.1 hx with h | h
      · exact mul_eq_zero_of_left (smoothTransition.zero_of_nonpos (by linarith)) _
      · exact mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos (by linarith))
    have h2 : 22 ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      gcongr
    rw [strandProfile, joinedProfile, h1, smoothTransition.zero_of_nonpos (by linarith)]
    simp
  have h₁ (w : ℂ) : bandStrand w = 0 ↔ w.im ^ 2 = strandProfile w.re := by
    rw [bandStrand_eq_zero_iff]
    rcases le_or_gt 0 w.re with h | h
    · rw [bandSaddle, bandProfile_of_le (by linarith), strandProfile_of_nonneg h]
      constructor
      · exact fun h1 => by linarith [h1.2]
      · exact fun h1 => ⟨h, by linarith⟩
    · exact iff_of_false (fun h1 => h1.1.not_gt h) fun h1 => by
        nlinarith [strandProfile_neg h]
  have h₂ (w : ℂ) : bandSaddle 0 w = 0 ↔ w.im ^ 2 = bandProfile w.re := by
    rw [bandSaddle]
    constructor <;> intro h <;> linarith
  obtain ⟨⟨u, hu⟩, v, hv⟩ := LinkGroups.exists_eq_smul_of_profile hl.tubeChart hc₁ hp hc₃
    (fun x => sub_le_self _ (mul_nonneg (by norm_num)
      (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))))
    (fun x => le_add_of_nonneg_right (mul_nonneg zero_le_two (smoothTransition.nonneg _))) hr
    (fun _ => deriv_strandProfile_ne_zero) (fun _ => deriv_bandProfile_ne_zero)
    (fun _ => deriv_joinedProfile_ne_zero) strandProfile_pos_iff joinedProfile_pos_iff
    (fun p => (hL₁ p).trans (and_congr_left' (h₁ _)))
    (fun p => (hL p).trans (and_congr_left' (h₂ _)))
    (fun p => (hL₃ p).trans (and_congr_left' (bandSaddle_one_eq_zero_iff _)))
    (fun y hy => ⟨hLL₁ y (range_tubeChart l ▸ hy), hLL₃ y hy⟩) hb hm hm' hd
  refine ⟨⟨s * u, fun x => ?_⟩, s * v, fun x => ?_⟩
  · rw [hs, map_units_smul, hu, smul_smul]
  · rw [hs (b _), hs x, map_units_smul d, map_units_smul b, map_units_smul m, hv]
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

end FurtherProofs.SingularCube
