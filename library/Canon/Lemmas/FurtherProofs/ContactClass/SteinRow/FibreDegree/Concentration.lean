/-
The pairing of a map to the circle with a map to the sphere, concentrated near one value.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.GaugeClutch
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.SeibergWitten.AreaPrimitive

/-!
# The pairing of two maps, concentrated near one value

The form of a map to the circle is a bump near one value plus the differential of a function, and
the pull-back of the area form by a map to the sphere is a bump near one point plus the exterior
derivative of a one-form.  On a closed three-manifold the pairing is therefore the integral of the
product of the two bumps.

## Main results

* `FurtherProofs.ContactClass.frameDeriv_arg`: the angle is a primitive off its cut.
* `FurtherProofs.ContactClass.frameCurl_height`: the forms `Q(z) (1 - z²) dφ`, `z` the height.
* `FurtherProofs.ContactClass.integral_pairing_eq_integral_bump`: the concentration.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Manifold Matrix MeasureTheory SeibergWitten HeegaardFloer

noncomputable section

namespace FurtherProofs.ContactClass

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {w : M → ℂ}

/-- The derivative along a frame of a real function of a real function. -/
theorem frameDeriv_comp_real (i : Fin 3) {g : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hg : DifferentiableAt ℝ g (f x)) (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    frameDeriv e i (fun y => g (f y)) x = deriv g (f x) * frameDeriv e i f x :=
  (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
    (hg.hasDerivAt.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv).trans (mul_comm _ _)

/-- The angle of a map to the circle is smooth off the cut and is there a primitive of its form. -/
theorem frameDeriv_arg (hw : ContMDiff I 𝓘(ℝ, ℂ) ∞ w) (hw1 : ∀ x, ‖w x‖ = 1) {x : M}
    (hx : w x ∈ Complex.slitPlane) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (w y).arg / (2 * π)) x ∧
      ∀ l, frameDeriv e l (fun y => (w y).arg / (2 * π)) x =
        angularForm I w x (fun _ => e l x) := by
  have hs : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (w y).arg / (2 * π)) x :=
    ContMDiffAt.congr_of_eventuallyEq
      (((Complex.imCLM.contDiff.div_const (2 * π)).contDiffAt.comp _
        ((Complex.contDiffAt_log hx).restrict_scalars ℝ)).comp_contMDiffAt (hw x))
      (Eventually.of_forall fun y => by simp [Complex.log_im])
  refine ⟨hs, fun l => ?_⟩
  have hexp : w = fun y => Complex.exp (2 * π * ((w y).arg / (2 * π) : ℝ) * Complex.I) := by
    funext y
    have h := Complex.norm_mul_exp_arg_mul_I (w y)
    rw [hw1, Complex.ofReal_one, one_mul] at h
    have h2 : (2 * π * ((w y).arg / (2 * π) : ℝ) : ℂ) = (w y).arg := by
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    rw [h2, h]
  have h := angularForm_exp_apply I (hs.mdifferentiableAt (by simp)) (fun _ => e l x)
  rw [← hexp] at h
  exact h.symm

/-- The angles of opposite numbers differ by a half turn. -/
theorem arg_div_two_pi {z : ℂ} (hz : z ≠ 0) : z.arg / (2 * π) = (-z).arg / (2 * π) + 1 / 2 ∨
    z.arg / (2 * π) = (-z).arg / (2 * π) - 1 / 2 := by
  have hpi := Real.pi_pos
  have h : (-z).arg = z.arg - π ∨ (-z).arg = z.arg + π := by
    rw [Complex.arg_neg_eq_arg_sub_pi_iff, Complex.arg_neg_eq_arg_add_pi_iff]
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases lt_trichotomy z.re 0 with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact absurd (Complex.ext h' h) hz
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    · exact Or.inl (Or.inl h)
  rcases h with h | h
  · left
    rw [h]
    field_simp
    ring
  · right
    rw [h]
    field_simp
    ring

/-- **The bump on the circle.**  For a step `S` from `0` to `1` near `0` the angle less its step is
smooth, and its differential is the form of the map less the bump `S'`. -/
theorem frameDeriv_arg_sub_step (hw : ContMDiff I 𝓘(ℝ, ℂ) ∞ w) (hw1 : ∀ x, ‖w x‖ = 1) {S : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) (hS0 : ∀ t ≤ -(1 / 8), S t = 0) (hS1 : ∀ t, 1 / 8 ≤ t → S t = 1) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => (w y).arg / (2 * π) - S ((w y).arg / (2 * π))) ∧
      ∀ x l, frameDeriv e l (fun y => (w y).arg / (2 * π) - S ((w y).arg / (2 * π))) x =
        (1 - deriv S ((w x).arg / (2 * π))) * angularForm I w x (fun _ => e l x) := by
  refine forall_and.1 fun x => ?_
  by_cases hx : w x ∈ Complex.slitPlane
  · obtain ⟨hs, hd⟩ := frameDeriv_arg (e := e) hw hw1 hx
    refine ⟨hs.sub (hS.contDiffAt.comp_contMDiffAt hs), fun l => ?_⟩
    have h := frameDeriv_comp_real (e := e) l (g := fun t => t - S t)
      (differentiableAt_fun_id.sub (hS.differentiable (by simp) _)) (hs.mdifferentiableAt (by simp))
    rw [deriv_fun_sub differentiableAt_fun_id (hS.differentiable (by simp) _), deriv_id'',
      hd l] at h
    exact h
  -- near the cut the function is the angle of the opposite map less a half
  have hne : ∀ y, w y ≠ 0 := fun y => norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero)
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hx
  have hre : 0 < (-w x).re := by
    rw [Complex.neg_re, neg_pos]
    exact lt_of_le_of_ne hx.1 fun h => hne x (Complex.ext h hx.2)
  obtain ⟨hs, hd⟩ := frameDeriv_arg (e := e) (w := fun y => -w y) hw.neg
    (fun y => by rw [norm_neg, hw1]) (Complex.mem_slitPlane_iff.2 (Or.inl hre))
  have hnear : ∀ y, |(-w y).arg / (2 * π)| < 3 / 8 → 1 / 8 < |(w y).arg / (2 * π)| ∧
      (w y).arg / (2 * π) - S ((w y).arg / (2 * π)) = (-w y).arg / (2 * π) - 1 / 2 := by
    intro y hy
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    rcases arg_div_two_pi (hne y) with h | h
    · rw [h, hS1 _ (by linarith)]
      exact ⟨lt_abs.2 (Or.inl (by linarith)), by ring⟩
    · rw [h, hS0 _ (by linarith)]
      exact ⟨lt_abs.2 (Or.inr (by linarith)), by ring⟩
  have h0 : |(-w x).arg / (2 * π)| < 3 / 8 := by
    rw [Complex.arg_eq_zero_iff.2 ⟨hre.le, by rw [Complex.neg_im, hx.2, neg_zero]⟩]
    norm_num
  have hev := (hs.continuousAt.abs.eventually (gt_mem_nhds h0)).mono fun y hy => (hnear y hy).2
  refine ⟨(hs.sub contMDiffAt_const).congr_of_eventuallyEq hev, fun l => ?_⟩
  have hS' : deriv S ((w x).arg / (2 * π)) = 0 := by
    rcases lt_abs.1 (hnear x h0).1 with h | h
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
      exact (lt_mem_nhds h).mono fun z hz => hS1 z hz.le
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
      exact (gt_mem_nhds (lt_neg.1 h)).mono fun z hz => hS0 z hz.le
  have h := frameDeriv_comp_real (e := e) l (g := fun t => t - 1 / 2)
    (differentiableAt_fun_id.sub_const _) (hs.mdifferentiableAt (by simp))
  rw [deriv_sub_const, deriv_id'', one_mul, hd l, angularForm_apply_frame] at h
  have hneg : frameDeriv e l (fun y => -w y) x = -frameDeriv e l w x :=
    frameDeriv_clm_apply e l (-ContinuousLinearMap.id ℝ ℂ) ((hw x).mdifferentiableAt (by simp))
  rw [hneg, map_neg, neg_mul_neg, ← angularForm_apply_frame] at h
  rw [hS', sub_zero, one_mul, ← h]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e l x))
    (Filter.EventuallyEq.mfderiv_eq hev)

end Pointwise

/-! ### The bump on the sphere -/

section Sphere

/-- For vectors `X`, `Y` orthogonal to a unit vector `n` the triple product with any `p` is `n · p`
times that with `n`, and the wedge of the height over `p` with the angle about `p`. -/
theorem height_wedge {n p X Y : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hp : p ⬝ᵥ p = 1) (hX : n ⬝ᵥ X = 0)
    (hY : n ⬝ᵥ Y = 0) : p ⬝ᵥ (X ⨯₃ Y) = (n ⬝ᵥ p) * (n ⬝ᵥ (X ⨯₃ Y)) ∧
      (X ⬝ᵥ p) * ((n ⨯₃ p) ⬝ᵥ Y) - (Y ⬝ᵥ p) * ((n ⨯₃ p) ⬝ᵥ X) =
        (1 - (n ⬝ᵥ p) ^ 2) * (n ⬝ᵥ (X ⨯₃ Y)) := by
  have h : p ⬝ᵥ (X ⨯₃ Y) = (n ⬝ᵥ p) * (n ⬝ᵥ (X ⨯₃ Y)) := by
    linear_combination (norm := (simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring))
      (-(p ⬝ᵥ (X ⨯₃ Y))) * hn + (p ⬝ᵥ (X ⨯₃ n)) * hY - (p ⬝ᵥ (Y ⨯₃ n)) * hX
  refine ⟨h, ?_⟩
  linear_combination (norm := (simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring))
    (-(n ⬝ᵥ p)) * h + (n ⬝ᵥ (X ⨯₃ Y)) * hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The exterior derivative of `a · db` is `da · db`. -/
theorem frameCurl_dotProduct_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {a b : M → Fin 3 → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (k : Fin 3)
    (x : M) : frameCurl he (fun l y => a y ⬝ᵥ frameDeriv e l b y) k x =
      frameDeriv e (k + 1) a x ⬝ᵥ frameDeriv e (k + 2) b x -
        frameDeriv e (k + 2) a x ⬝ᵥ frameDeriv e (k + 1) b x := by
  have hE := contMDiff_totalSpace_of_isLocalFrameOn he
  have hc : ∀ {f : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ f → ∀ i l y,
      frameDeriv e l (fun y => f y i) y = frameDeriv e l f y i := fun hf i l y =>
    frameDeriv_clm_apply e l (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
      ((hf y).mdifferentiableAt (by simp))
  have hs : ∀ {f : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ f → ∀ i,
      ContMDiff I 𝓘(ℝ) ∞ fun y => f y i := fun hf => contMDiff_pi_space.1 hf
  have h1 : (fun l y => a y ⬝ᵥ frameDeriv e l b y) =
      fun l y => ∑ i ∈ Finset.univ, a y i * frameDeriv e l (fun y => b y i) y := by
    simp only [hc hb]
    rfl
  rw [h1, frameCurl_finsetSum he _ (μ := fun i l y => a y i * frameDeriv e l (fun y => b y i) y)
    (fun i _ l => (((hs ha i).mul (contMDiff_frameDeriv (hE l) (hs hb i))) x).mdifferentiableAt
      (by simp)), dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frameCurl_mul he (((hs ha i) x).mdifferentiableAt (by simp))
    (fun l => ((contMDiff_frameDeriv (hE l) (hs hb i)) x).mdifferentiableAt (by simp)),
    frameCurl_frameDeriv he (hs hb i), mul_zero, zero_add, hc ha, hc ha, hc hb, hc hb]

/-- **The forms `Q(z) (1 - z²) dφ`**, `z` the height over `p` and `φ` the angle about `p`: the
exterior derivative is the area form times the derivative of `(1 - z²) Q(z)`. -/
theorem frameCurl_height (he : IsLocalFrameOn I E ∞ e univ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {p : Fin 3 → ℝ}
    (hp : p ⬝ᵥ p = 1) {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q) (k : Fin 3) (x : M) :
    frameCurl he (fun l y => (Q (n y ⬝ᵥ p) • (n y ⨯₃ p)) ⬝ᵥ frameDeriv e l n y) k x =
      deriv (fun z => (1 - z ^ 2) * Q z) (n x ⬝ᵥ p) * areaComponent e n (k + 1) (k + 2) x := by
  have hz : ContMDiff I 𝓘(ℝ) ∞ fun y => n y ⬝ᵥ p := contMDiff_dotProduct hn contMDiff_const
  have hQz : ContMDiff I 𝓘(ℝ) ∞ fun y => Q (n y ⬝ᵥ p) := hQ.comp_contMDiff hz
  have hnp := contMDiff_cross hn (contMDiff_const (c := p))
  have hnd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) n x := (hn x).mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun _ : M => p) x := mdifferentiableAt_const
  have hd : ∀ l, frameDeriv e l (fun y => Q (n y ⬝ᵥ p) • (n y ⨯₃ p)) x =
      Q (n x ⬝ᵥ p) • (frameDeriv e l n x ⨯₃ p) +
        (deriv Q (n x ⬝ᵥ p) * (frameDeriv e l n x ⬝ᵥ p)) • (n x ⨯₃ p) := fun l => by
    rw [frameDeriv_fun_smul e l ((hQz x).mdifferentiableAt (by simp))
      ((hnp x).mdifferentiableAt (by simp)), frameDeriv_fun_cross e l hnd hpd,
      frameDeriv_comp_real l (hQ.differentiable (by simp) _) ((hz x).mdifferentiableAt (by simp)),
      frameDeriv_fun_dotProduct e l hnd hpd, frameDeriv_fun_const]
    simp
  have htan : ∀ l, n x ⬝ᵥ frameDeriv e l n x = 0 := fun l => by
    have h := frameDeriv_fun_dotProduct e l hnd hnd
    rw [show (fun y => n y ⬝ᵥ n y) = fun _ => (1 : ℝ) from funext hn1, frameDeriv_fun_const,
      dotProduct_comm (frameDeriv e l n x)] at h
    linarith
  obtain ⟨h1, h2⟩ := height_wedge (hn1 x) hp (htan (k + 1)) (htan (k + 2))
  have h3 : deriv (fun z => (1 - z ^ 2) * Q z) (n x ⬝ᵥ p) =
      -(2 * (n x ⬝ᵥ p)) * Q (n x ⬝ᵥ p) + (1 - (n x ⬝ᵥ p) ^ 2) * deriv Q (n x ⬝ᵥ p) := by
    rw [deriv_fun_mul (by fun_prop) (hQ.differentiable (by simp) _)]
    simp
  rw [frameCurl_dotProduct_frameDeriv he (a := fun y => Q (n y ⬝ᵥ p) • (n y ⨯₃ p))
    (hQz.smul hnp) hn, hd, hd, h3, areaComponent]
  have h4 : (frameDeriv e (k + 1) n x ⨯₃ p) ⬝ᵥ frameDeriv e (k + 2) n x -
      (frameDeriv e (k + 2) n x ⨯₃ p) ⬝ᵥ frameDeriv e (k + 1) n x =
        -(2 * (p ⬝ᵥ (frameDeriv e (k + 1) n x ⨯₃ frameDeriv e (k + 2) n x))) := by
    simp [dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  linear_combination Q (n x ⬝ᵥ p) * h4 - 2 * Q (n x ⬝ᵥ p) * h1 + deriv Q (n x ⬝ᵥ p) * h2

end Sphere

/-! ### The concentration -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {w : M → ℂ} {n : M → Fin 3 → ℝ}

/-- **Concentration.**  On a closed three-manifold the pairing of a map to the circle with a map to
the sphere is the integral of its product with a bump near `1` and a bump near `p`. -/
theorem integral_pairing_eq_integral_bump (he : IsLocalFrameOn I E ∞ e univ)
    (hw : ContMDiff I 𝓘(ℝ, ℂ) ∞ w) (hw1 : ∀ x, ‖w x‖ = 1) (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {p : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) {S χ : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) (hS0 : ∀ t ≤ -(1 / 8), S t = 0) (hS1 : ∀ t, 1 / 8 ≤ t → S t = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ᶠ z in 𝓝 1, χ z = 1) :
    ∫ x, ∑ k, angularForm I w x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x
        ∂frameVolume e =
      ∫ x, deriv S ((w x).arg / (2 * π)) * (deriv (fun z => (1 + z) * χ z) (n x ⬝ᵥ p) *
        ∑ k, angularForm I w x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x)
        ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨hhs, hhd⟩ := frameDeriv_arg_sub_step (e := e) hw hw1 hS hS0 hS1
  set h : M → ℝ := fun y => (w y).arg / (2 * π) - S ((w y).arg / (2 * π))
  set η : Fin 3 → M → ℝ := fun k y => angularForm I w y (fun _ => e k y)
  set κ : Fin 3 → M → ℝ := fun k y => areaComponent e n (k + 1) (k + 2) y
  have hηs : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (η k) := contMDiff_angularForm_frame he hw
  have hκs : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (κ k) := fun k => contMDiff_areaComponent he hn _ _
  -- the primitive of the area form less its bump
  set Q : ℝ → ℝ := fun z => (1 - χ z) / (1 - z)
  have hQ : ContDiff ℝ ∞ Q := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z = 1
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hz ▸ hχ1.mono fun y hy => by simp [Q, hy])
    · exact (contDiffAt_const.sub hχ.contDiffAt).div (contDiffAt_const.sub contDiffAt_id)
        (sub_ne_zero.2 (Ne.symm hz))
  have hQ1 : ∀ z, deriv (fun z => (1 - z ^ 2) * Q z) z = 1 - deriv (fun z => (1 + z) * χ z) z := by
    intro z
    have h1 : (fun z => (1 - z ^ 2) * Q z) = fun z => (1 + z) - (1 + z) * χ z := funext fun z => by
      by_cases hz : z = 1
      · simp [hz, hχ1.self_of_nhds]
      · have := sub_ne_zero.2 (Ne.symm hz)
        simp only [Q]
        field_simp
        ring
    have hχd := hχ.differentiable (by simp)
    rw [h1, deriv_fun_sub (f := fun z => 1 + z) (by fun_prop) (by fun_prop)]
    simp
  set μ : Fin 3 → M → ℝ := fun l y => (Q (n y ⬝ᵥ p) • (n y ⨯₃ p)) ⬝ᵥ frameDeriv e l n y
  have hμs : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (μ l) := fun l => contMDiff_dotProduct
    ((hQ.comp_contMDiff (contMDiff_dotProduct hn contMDiff_const)).smul
      (contMDiff_cross hn contMDiff_const))
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l) hn)
  obtain ⟨i1, h1⟩ := integral_sum_frameDeriv_mul_eq_zero he hhs hκs fun x =>
    sum_frameDeriv_areaComponent he hn (Eventually.of_forall hn1)
  obtain ⟨i2, h2⟩ := integral_sum_mul_frameCurl he hηs hμs (frameCurl_angularForm he hw hw1)
  obtain ⟨i3, h3⟩ := integral_sum_mul_frameCurl he (η := fun l => frameDeriv e l h)
    (fun l => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l) hhs) hμs
    (frameCurl_frameDeriv he hhs)
  have i0 : Integrable (fun x => ∑ k, η k x * κ k x) (frameVolume e) :=
    (continuous_finsetSum _ fun k _ => (hηs k).continuous.mul
      (hκs k).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x, deriv S ((w x).arg / (2 * π)) * (deriv (fun z => (1 + z) * χ z) (n x ⬝ᵥ p) *
      ∑ k, η k x * κ k x) = (∑ k, η k x * κ k x - ∑ k, frameDeriv e k h x * κ k x) -
        (∑ k, η k x * frameCurl he μ k x - ∑ k, frameDeriv e k h x * frameCurl he μ k x) := by
    intro x
    simp only [hhd, μ, frameCurl_height he hn hn1 hp hQ, hQ1, η, κ, Fin.sum_univ_three]
    ring
  refine (((integral_congr_ae (Eventually.of_forall hpt)).trans
    (integral_sub (i0.sub i1) (i2.sub i3))).trans ?_).symm
  rw [integral_sub i0 i1, integral_sub i2 i3, h1, h2, h3, sub_zero, sub_zero, sub_zero]

end FurtherProofs.ContactClass
