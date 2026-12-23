/-
The rotation and the twist of a lower circle in a chart around its base point.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartTwist
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Angles around the base point of a lower circle

In a chart which straightens a lower circle near its base point, the rotation and the twist along
this circle are angles on the plane slit on one side of the base point. The angles before and after
the base point differ by half-integers on either side of the circle.

## Main results

* `exists_slitAngles`: these angles.
* `turnVector_mfderiv_eq_mul`: the velocity of a circle along a curve in a chart.
-/

open Set Filter Kuperberg
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

section Plane

variable {b r ε θ : ℝ} {f : ℂ → ℂ} {aR aL A : ℂ → ℝ} {R L : ℝ → ℝ}

/-- **Continuous angles on the slit planes with given values on the axis.** -/
theorem exists_isAngleOn_slit_eq (hf : Continuous f) (h0 : ∀ z : ℂ, z ≠ b → f z ≠ 0)
    (hR : IsAngleOn (fun x : ℝ => f x) R (Ioi b)) (hL : IsAngleOn (fun x : ℝ => f x) L (Iio b)) :
    ∃ aR aL, IsAngleOn f aR (rightSlit b) ∧ IsAngleOn f aL (leftSlit b) ∧
      (∀ x : ℝ, b < x → aR x = R x) ∧ ∀ x : ℝ, x < b → aL x = L x := by
  obtain ⟨⟨aR, haR⟩, aL, haL⟩ := exists_isAngleOn_slit hf h0
  obtain ⟨m, hm⟩ := (haR.comp Complex.continuous_ofReal.continuousOn fun x (hx : b < x) =>
    .inr (by simpa using hx)).exists_int hR isPreconnected_Ioi
  obtain ⟨n, hn⟩ := (haL.comp Complex.continuous_ofReal.continuousOn fun x (hx : x < b) =>
    .inr (by simpa using hx)).exists_int hL isPreconnected_Iio
  exact ⟨_, _, haR.add_int m, haL.add_int n, fun x hx => (hm x hx).symm, fun x hx => (hn x hx).symm⟩

/-- **The limits of an angle on a half disc** are determined by estimates, when those of angles on
the slit planes are known up to integers. -/
theorem IsAngleOn.tendsto_halfDisc (hR : IsAngleOn f aR (rightSlit b))
    (hL : IsAngleOn f aL (leftSlit b)) (hA : IsAngleOn f A (halfDisc b r ε)) (hr : 0 < r)
    (hε : ε = 1 ∨ ε = -1) (hp : Tendsto (fun x : ℝ => aR ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0))
    (hq : Tendsto (fun x : ℝ => aL ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 θ)) (hθ : ∃ m : ℤ, θ = m + 1 / 2)
    (hA' : ∀ x ∈ Ioo 0 r, |A ((b + x : ℝ) : ℂ)| < 1 / 4 ∧ |A ((b - x : ℝ) : ℂ) - ε / 2| < 1 / 4) :
    Tendsto (fun x : ℝ => A ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x : ℝ => A ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (ε / 2)) := by
  have hnear : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  have hdisc : ∀ x : ℝ, x ∈ Ioo 0 r → ((b + x : ℝ) : ℂ) ∈ halfDisc b r ε ∧
      ((b - x : ℝ) : ℂ) ∈ halfDisc b r ε := fun x hx => by
    have h1 : ‖(((b + x : ℝ) : ℂ)) - b‖ = x := by
      rw [← Complex.ofReal_sub, Complex.norm_real, add_sub_cancel_left, Real.norm_of_nonneg hx.1.le]
    have h2 : ‖(((b - x : ℝ) : ℂ)) - b‖ = x := by
      rw [← Complex.ofReal_sub, Complex.norm_real, sub_sub_cancel_left, norm_neg,
        Real.norm_of_nonneg hx.1.le]
    refine ⟨⟨fun h => ?_, h1.trans_lt hx.2, by simp⟩, fun h => ?_, h2.trans_lt hx.2, by simp⟩
    · rw [h, sub_self, norm_zero] at h1
      exact hx.1.ne h1
    · rw [h, sub_self, norm_zero] at h2
      exact hx.1.ne h2
  obtain ⟨m, hm⟩ := (hR.comp (φ := fun x : ℝ => ((b + x : ℝ) : ℂ)) (U := Ioo 0 r)
    (Complex.continuous_ofReal.comp (continuous_const_add b)).continuousOn fun x hx =>
      .inr (by simpa using hx.1)).exists_int (hA.comp (φ := fun x : ℝ => ((b + x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_const_add b)).continuousOn fun x hx =>
      (hdisc x hx).1) isPreconnected_Ioo
  obtain ⟨n, hn⟩ := (hL.comp (φ := fun x : ℝ => ((b - x : ℝ) : ℂ)) (U := Ioo 0 r)
    (Complex.continuous_ofReal.comp (continuous_sub_left b)).continuousOn fun x hx =>
      .inr (by simpa using hx.1)).exists_int (hA.comp (φ := fun x : ℝ => ((b - x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_sub_left b)).continuousOn fun x hx =>
      (hdisc x hx).2) isPreconnected_Ioo
  have h1 : Tendsto (fun x : ℝ => A ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (0 + m)) :=
    (hp.add_const (m : ℝ)).congr' (hnear.mono fun x hx => (hm x hx).symm)
  have h2 : Tendsto (fun x : ℝ => A ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (θ + n)) :=
    (hq.add_const (n : ℝ)).congr' (hnear.mono fun x hx => (hn x hx).symm)
  have h3 : |0 + (m : ℝ)| ≤ 1 / 4 := le_of_tendsto h1.abs (hnear.mono fun x hx => (hA' x hx).1.le)
  have h4 : |θ + n - ε / 2| ≤ 1 / 4 := le_of_tendsto (h2.sub_const (ε / 2)).abs
    (hnear.mono fun x hx => (hA' x hx).2.le)
  have hint : ∀ k : ℤ, |(k : ℝ)| ≤ 1 / 4 → k = 0 := fun k hk => by
    have h5 : |(k : ℝ)| < 1 := hk.trans_lt (by norm_num)
    rwa [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h5
  rw [zero_add] at h1 h3
  rw [hint m h3, Int.cast_zero] at h1
  refine ⟨h1, ?_⟩
  obtain ⟨l, rfl⟩ := hθ
  rcases hε with rfl | rfl
  · have h5 := hint (l + n) (by push_cast; convert h4 using 2; ring)
    convert h2 using 2
    have h6 : (l : ℝ) + n = 0 := by exact_mod_cast h5
    linarith
  · have h5 := hint (l + n + 1) (by push_cast; convert h4 using 2; ring)
    convert h2 using 2
    have h6 : (l : ℝ) + n + 1 = 0 := by exact_mod_cast h5
    linarith

end Plane

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M} {c : Circle → M}

/-- The velocity of a circle along a curve in a chart, seen from the combing. -/
theorem turnVector_mfderiv_eq_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → M}
    {ζ : ℝ → E} {φ : ℝ → ℝ} {w : E} {x φ' : ℝ} (hψ : MDifferentiableAt 𝓘(ℝ, E) I ψ (ζ x))
    (hζ : HasDerivAt ζ w x) (hφ : HasDerivAt φ φ' x)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (φ x))
    (heq : ∀ᶠ y in 𝓝 x, ψ (ζ y) = c (Circle.exp (φ y))) :
    turnVector F h (ψ (ζ x)) (mfderiv 𝓘(ℝ, E) I ψ (ζ x) w) =
      φ' * turnVector F h (c (Circle.exp (φ x)))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (φ x) (1 : ℝ)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun y => ψ (ζ y)) x
      ((mfderiv 𝓘(ℝ, E) I ψ (ζ x)).comp (ContinuousLinearMap.toSpanSingleton ℝ w)) :=
    hψ.hasMFDerivAt.comp x hζ.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun y => c (Circle.exp (φ y))) x
      ((mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (φ x)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ φ')) :=
    HasMFDerivAt.comp x (f := φ) (g := fun s : ℝ => c (Circle.exp s)) hc.hasMFDerivAt
      hφ.hasFDerivAt.hasMFDerivAt
  have h3 := (h1.congr_of_eventuallyEq (f₁ := fun y => c (Circle.exp (φ y))) (heq.mono fun y hy =>
    hy.symm))
  have h4 : (mfderiv 𝓘(ℝ, E) I ψ (ζ x) w : EuclideanSpace ℝ (Fin 3)) =
      φ' • mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (φ x) (1 : ℝ) := by
    have h5 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (hasMFDerivAt_unique h3 h2)
    change mfderiv 𝓘(ℝ, E) I ψ (ζ x) ((1 : ℝ) • w) =
      mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (φ x) ((1 : ℝ) • φ') at h5
    rw [one_smul, one_smul] at h5
    refine h5.trans ((congrArg _ (mul_one φ').symm).trans ?_)
    exact (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (φ x)).map_smul φ' (1 : ℝ)
  have key : ∀ p q : M, p = q → ∀ v : EuclideanSpace ℝ (Fin 3),
      turnVector F h p v = turnVector F h q v := by
    rintro p _ rfl v
    rfl
  rw [← turnVector_smul]
  exact (key _ _ heq.self_of_nhds _).trans (congrArg (turnVector F h (c (Circle.exp (φ x)))) h4)

/-- The points of the first axis. -/
theorem hasDerivAt_planePoint_ofReal (x : ℝ) :
    HasDerivAt (fun x : ℝ => planePoint x) (EuclideanSpace.single 0 1) x := by
  have h1 := planePoint.hasFDerivAt.comp_hasDerivAt x (Complex.ofRealCLM.hasDerivAt (x := x))
  refine h1.congr_deriv ?_
  ext i
  fin_cases i <;> simp [planePoint_apply]

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **The rotation and the twist of a lower circle around its base point.** -/
theorem exists_slitAngles (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : IsSurfaceChart o h ψ) {θ ψ₀ : ℝ} {ϑ η : ℝ → ℝ}
    (hc : IsLowerCircle o F h c θ ϑ η ψ₀) {a : ℝ → ℝ} {b : ℝ}
    (ha : Differentiable ℝ a) (ha' : ∀ x, 0 < deriv a x) (hb : a b = 0) (hπ : ∀ x, |a x| < 2 * π)
    (hψc : ∀ x : ℝ, ψ (planePoint x) = c (Circle.exp (a x)))
    (hzero : ∀ z, IsCombingZero F h (ψ (planePoint z)) → z = b)
    (hS : ∃ r > 0, ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ A, IsAngleOn (chartTurn F h ψ 0) A (halfDisc b r ε) ∧
      ∀ x ∈ Ioo 0 r, |A ((b + x : ℝ) : ℂ)| < 1 / 4 ∧ |A ((b - x : ℝ) : ℂ) - ε / 2| < 1 / 4) :
    ∃ aR aL cR cL : ℂ → ℝ, IsAngleOn (chartTurn F h ψ 0) aR (rightSlit b) ∧
      IsAngleOn (chartTurn F h ψ 0) aL (leftSlit b) ∧
      IsAngleOn (chartNormal F h ψ) cR (rightSlit b) ∧
      IsAngleOn (chartNormal F h ψ) cL (leftSlit b) ∧
      (∀ x : ℝ, b < x → aR x = ϑ (a x) ∧ cR x = η (a x)) ∧
      (∀ x : ℝ, x < b → aL x = ϑ (a x + 2 * π) ∧ cL x = η (a x + 2 * π)) ∧
      ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ z : ℂ, 0 < ε * z.im →
        aL z = aR z + (θ - ε / 2) ∧ cL z = cR z + (-θ - ε / 2) := by
  obtain ⟨⟨hcs, hϑc, hηc, hang, hϑ0, hϑ1, hη0, hη1, -, hN1, hN2, hN0⟩, ⟨m, hm⟩, -⟩ := hc
  have hmono : StrictMono a := strictMono_of_deriv_pos ha'
  have hR : ∀ x : ℝ, b < x → a x ∈ Ioo 0 (2 * π) := fun x hx =>
    ⟨hb ▸ hmono hx, (le_abs_self _).trans_lt (hπ x)⟩
  have hL : ∀ x : ℝ, x < b → a x + 2 * π ∈ Ioo 0 (2 * π) := fun x hx =>
    ⟨by linarith [neg_abs_le (a x), hπ x], by linarith [hb ▸ hmono hx]⟩
  have hperiod : ∀ x, Circle.exp (a x + 2 * π) = Circle.exp (a x) := fun x => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hcd : ∀ τ : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) τ := fun τ =>
    hcs.mdifferentiableAt (by simp)
  have hψd : ∀ v, MDifferentiableAt (𝓡 3) I ψ v := fun v => hψ.1.mdifferentiableAt (by simp)
  -- the values on the axis
  have hturnR : ∀ x : ℝ, chartTurn F h ψ 0 x = (deriv a x : ℝ) *
      turnVector F h (c (Circle.exp (a x)))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (a x) (1 : ℝ)) := fun x =>
    turnVector_mfderiv_eq_mul (hψd _) (hasDerivAt_planePoint_ofReal x) (ha x).hasDerivAt (hcd _)
      (Eventually.of_forall hψc)
  have hturnL : ∀ x : ℝ, chartTurn F h ψ 0 x = (deriv a x : ℝ) *
      turnVector F h (c (Circle.exp (a x + 2 * π)))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (a x + 2 * π) (1 : ℝ)) := fun x =>
    turnVector_mfderiv_eq_mul (φ := fun x => a x + 2 * π) (hψd _) (hasDerivAt_planePoint_ofReal x)
      ((ha x).hasDerivAt.add_const _) (hcd _)
      (Eventually.of_forall fun y => (hψc y).trans (by rw [hperiod]))
  have hac : Continuous a := ha.continuous
  have hϑR : IsAngleOn (fun x : ℝ => chartTurn F h ψ 0 x) (fun x => ϑ (a x)) (Ioi b) := by
    refine ⟨hϑc.comp hac.continuousOn hR, fun x hx => ?_⟩
    have h1 := isAngle_turnVector_velocity.2 (hang (a x) (hR x hx)).1
    obtain ⟨r, hr, e⟩ := isAngle_iff.1 h1
    refine isAngle_iff.2 ⟨deriv a x * r, mul_pos (ha' x) hr, ?_⟩
    rw [hturnR, e]
    push_cast
    ring
  have hϑL : IsAngleOn (fun x : ℝ => chartTurn F h ψ 0 x) (fun x => ϑ (a x + 2 * π)) (Iio b) := by
    refine ⟨hϑc.comp (hac.add continuous_const).continuousOn hL, fun x hx => ?_⟩
    have h1 := isAngle_turnVector_velocity.2 (hang (a x + 2 * π) (hL x hx)).1
    obtain ⟨r, hr, e⟩ := isAngle_iff.1 h1
    refine isAngle_iff.2 ⟨deriv a x * r, mul_pos (ha' x) hr, ?_⟩
    rw [hturnL, e]
    push_cast
    ring
  have hηR : IsAngleOn (fun x : ℝ => chartNormal F h ψ x) (fun x => η (a x)) (Ioi b) := by
    refine ⟨hηc.comp hac.continuousOn hR, fun x hx => ?_⟩
    have h1 := (hang (a x) (hR x hx)).2
    rwa [← hψc] at h1
  have hηL : IsAngleOn (fun x : ℝ => chartNormal F h ψ x) (fun x => η (a x + 2 * π)) (Iio b) := by
    refine ⟨hηc.comp (hac.add continuous_const).continuousOn hL, fun x hx => ?_⟩
    have h1 := (hang (a x + 2 * π) (hL x hx)).2
    rwa [hperiod, ← hψc] at h1
  have hne : ∀ z : ℂ, z ≠ b → ¬IsCombingZero F h (ψ (planePoint z)) := fun z hz h0 =>
    hz (hzero z h0)
  obtain ⟨aR, aL, haR, haL, haR', haL'⟩ := exists_isAngleOn_slit_eq
    (continuous_chartTurn hF hh hψ.1 0) (fun z hz => chartTurn_ne_zero hF hh hψ (hne z hz)) hϑR hϑL
  obtain ⟨cR, cL, hcR, hcL, hcR', hcL'⟩ := exists_isAngleOn_slit_eq
    (continuous_chartNormal hF hh hψ.1) (fun z hz h0 => hne z hz (chartNormal_eq_zero_iff.1 h0))
    hηR hηL
  refine ⟨aR, aL, cR, cL, haR, haL, hcR, hcL, fun x hx => ⟨haR' x hx, hcR' x hx⟩,
    fun x hx => ⟨haL' x hx, hcL' x hx⟩, fun ε hε => ?_⟩
  -- the limits at the base point
  have hlimR : Tendsto (fun x : ℝ => a (b + x)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
    · have h1 := (hac.comp (continuous_const_add b)).tendsto 0
      simp only [Function.comp_apply, add_zero, hb] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · exact (hR (b + x) (by simpa using hx)).1
  have hlimL : Tendsto (fun x : ℝ => a (b - x) + 2 * π) (𝓝[>] 0) (𝓝[<] (2 * π)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
    · have h1 := ((hac.comp (continuous_sub_left b)).add_const (2 * π)).tendsto 0
      simp only [Function.comp_apply, sub_zero, hb, zero_add] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · exact (hL (b - x) (by simpa using hx)).2
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := eventually_mem_nhdsWithin
  have ep : Tendsto (fun x : ℝ => aR ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (hϑ0.comp hlimR).congr' (hpos.mono fun x hx => (haR' _ (by linarith)).symm)
  have eq : Tendsto (fun x : ℝ => aL ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 θ) :=
    (hϑ1.comp hlimL).congr' (hpos.mono fun x hx => (haL' _ (by linarith)).symm)
  have ep' : Tendsto (fun x : ℝ => cR ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ψ₀) :=
    (hη0.comp hlimR).congr' (hpos.mono fun x hx => (hcR' _ (by linarith)).symm)
  have eq' : Tendsto (fun x : ℝ => cL ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (ψ₀ + -1 * θ)) :=
    (hη1.comp hlimL).congr' (hpos.mono fun x hx => (hcL' _ (by linarith)).symm)
  obtain ⟨r, hr, hS⟩ := hS
  obtain ⟨A, hA, hA'⟩ := hS ε hε
  obtain ⟨hP, hQ⟩ := haR.tendsto_halfDisc haL hA hr hε ep eq ⟨m, hm⟩ hA'
  have hbz : ψ (planePoint b) = c 1 := by rw [hψc, hb, Circle.exp_zero]
  obtain ⟨s, hs, C, l, hC, hCP, hCQ⟩ := exists_halfDisc_chartNormal hF hh hψ
    (hbz ▸ ⟨hN1, hN2⟩) (by rw [hbz]; linarith) hA hr hP hQ
  intro z hz
  refine ⟨?_, ?_⟩
  · rw [haR.slit_eq haL hA hr hε ep eq hP hQ z hz]
    ring
  · rw [hcR.slit_eq hcL hC hs hε ep' eq' hCP hCQ z hz]
    ring

end FurtherProofs.KuperbergFramed
