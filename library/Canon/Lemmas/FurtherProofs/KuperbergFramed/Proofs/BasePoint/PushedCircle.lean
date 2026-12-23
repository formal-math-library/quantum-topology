/-
An upper circle which is pushed over the base point of a lower circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CombingTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.SlitAngles
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StrandAngle

/-!
# Rotation and twist of a pushed circle

A chart of the surface straightens a lower circle near its base point and a strand of an upper
circle next to it. The upper circle is pushed over the base point. Its rotation and its twist change
by one after the passage.

## Main definitions

* `strandAngle F h ψ X y`: the angle from the first direction of the chart to the graph of `X`.

## Main results

* `isAngleOn_strand`: the rotation along a strand.
* `exists_pushedCircle`: the rotation and the twist of the pushed circle.
-/

open Set Filter Kuperberg
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M} {β β' : Circle → M}
  {X c : ℝ → ℝ} {a : ℂ → ℝ} {S : Set ℂ}

/-- The velocity of the graph of a function of the second coordinate in the plane. -/
theorem hasDerivAt_planePoint_mk {f : ℝ → ℝ} {f' y : ℝ} (hf : HasDerivAt f f' y) :
    HasDerivAt (fun y : ℝ => planePoint ⟨f y, y⟩)
      (f' • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) y := by
  have h1 : HasDerivAt (fun y : ℝ => (f y : ℂ) + y * Complex.I) (f' + 1 * Complex.I) y :=
    hf.ofReal_comp.add ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)
  have h2 := planePoint.hasFDerivAt.comp_hasDerivAt y h1
  have h3 : (fun y : ℝ => planePoint ⟨f y, y⟩) =
      planePoint ∘ fun y : ℝ => (f y : ℂ) + y * Complex.I := by
    funext y
    rw [Function.comp_apply, Complex.mk_eq_add_mul_I]
  rw [h3]
  refine h2.congr_deriv ?_
  ext i
  fin_cases i <;> simp [planePoint_apply]

/-- The image of such a velocity, seen from the combing. -/
theorem turnVector_mfderiv_smul_add (r : ℝ) (z : ℂ) :
    turnVector F h (ψ (planePoint z)) (mfderiv (𝓡 3) I ψ (planePoint z)
      (r • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))) =
        r * chartTurn F h ψ 0 z + chartTurn F h ψ 1 z := by
  have h1 := (mfderiv (𝓡 3) I ψ (planePoint z)).map_add (r • EuclideanSpace.single 0 (1 : ℝ))
    (EuclideanSpace.single 1 (1 : ℝ))
  have h2 := (mfderiv (𝓡 3) I ψ (planePoint z)).map_smul r (EuclideanSpace.single 0 (1 : ℝ))
  refine (congrArg _ (h1.trans (congrArg (· + _) h2))).trans ?_
  rw [turnVector_add, turnVector_smul]
  rfl

/-- The angle from the first direction of a chart to the velocity of the graph of the function `X`
of the second coordinate, seen from the combing, in full turns. -/
noncomputable def strandAngle (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (h : M → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M) (X : ℝ → ℝ) (y : ℝ) : ℝ :=
  (deriv X y + chartTurn F h ψ 1 ⟨X y, y⟩ / chartTurn F h ψ 0 ⟨X y, y⟩ : ℂ).arg / (2 * π)

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The quotient of the directions is in the upper half plane. -/
theorem im_strandAngle_pos (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : IsSurfaceChart o h ψ) {z : ℂ} (hz : ¬IsCombingZero F h (ψ (planePoint z))) (r : ℝ) :
    0 < (r + chartTurn F h ψ 1 z / chartTurn F h ψ 0 z : ℂ).im := by
  have h1 : chartTurn F h ψ 1 z / chartTurn F h ψ 0 z =
      ((Complex.normSq (chartTurn F h ψ 0 z))⁻¹ : ℝ) *
        (conj (chartTurn F h ψ 0 z) * chartTurn F h ψ 1 z) := by
    rw [div_eq_mul_inv, Complex.inv_def]
    push_cast
    ring
  rw [Complex.add_im, Complex.ofReal_im, zero_add, h1, Complex.im_ofReal_mul]
  exact mul_pos (inv_pos.2 (Complex.normSq_pos.2 (chartTurn_ne_zero hF hh hψ hz)))
    (im_conj_chartTurn_pos hF hh hψ hz)

/-- The angle is less than a half turn. -/
theorem strandAngle_mem (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : IsSurfaceChart o h ψ) {y : ℝ} (hz : ¬IsCombingZero F h (ψ (planePoint ⟨X y, y⟩))) :
    strandAngle F h ψ X y ∈ Ioo (0 : ℝ) (1 / 2) := by
  have him := im_strandAngle_pos hF hh hψ hz (deriv X y)
  have h1 := (Complex.arg_nonneg_iff.2 him.le).lt_of_ne fun h =>
    him.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have h2 := Complex.arg_lt_pi_iff.2 (.inr him.ne')
  refine ⟨div_pos h1 (by positivity), ?_⟩
  rw [strandAngle, div_lt_div_iff₀ (by positivity) two_pos]
  linarith

/-- **The rotation along a strand** which is a graph in a chart. -/
theorem isAngleOn_strand (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : IsSurfaceChart o h ψ) (ha : IsAngleOn (chartTurn F h ψ 0) a S) (hX : ContDiff ℝ 1 X)
    (hS : ∀ y : ℝ, (⟨X y, y⟩ : ℂ) ∈ S)
    (hz : ∀ y : ℝ, ¬IsCombingZero F h (ψ (planePoint ⟨X y, y⟩)))
    (hβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => β (Circle.exp s)) (hc : Differentiable ℝ c)
    (hc' : ∀ y, 0 < deriv c y)
    (hψβ : ∀ y : ℝ, ψ (planePoint ⟨X y, y⟩) = β (Circle.exp (c y))) :
    IsAngleOn (fun y => turnVector F h (β (Circle.exp (c y)))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => β (Circle.exp s)) (c y) (1 : ℝ)))
      (fun y => a ⟨X y, y⟩ + strandAngle F h ψ X y) univ := by
  have hzc : Continuous fun y : ℝ => (⟨X y, y⟩ : ℂ) :=
    continuous_complex_mk hX.continuous continuous_id
  have hδ : IsAngleOn (fun y => (deriv X y + chartTurn F h ψ 1 ⟨X y, y⟩ /
      chartTurn F h ψ 0 ⟨X y, y⟩ : ℂ)) (strandAngle F h ψ X) univ :=
    isAngleOn_arg ((Complex.continuous_ofReal.comp (hX.continuous_deriv le_rfl)).add
      (((continuous_chartTurn hF hh hψ.1 1).comp hzc).div
        ((continuous_chartTurn hF hh hψ.1 0).comp hzc)
        fun y => chartTurn_ne_zero hF hh hψ (hz y))).continuousOn fun y _ =>
      Complex.mem_slitPlane_iff.2 (.inr (im_strandAngle_pos hF hh hψ (hz y) _).ne')
  refine ((ha.comp hzc.continuousOn fun y _ => hS y).mul hδ).of_pos fun y _ =>
    ⟨(deriv c y)⁻¹, inv_pos.2 (hc' y), ?_⟩
  have h1 := (turnVector_mfderiv_smul_add (F := F) (h := h) (ψ := ψ) (deriv X y)
    ⟨X y, y⟩).symm.trans (turnVector_mfderiv_eq_mul (F := F) (h := h)
      (hψ.1.mdifferentiableAt (by simp))
      (hasDerivAt_planePoint_mk (hX.differentiable (by norm_num) y).hasDerivAt) (hc y).hasDerivAt
      (hβ.mdifferentiableAt (by simp)) (Eventually.of_forall hψβ))
  have h2 : ((deriv c y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc' y).ne'
  have h3 : chartTurn F h ψ 0 ⟨X y, y⟩ * (deriv X y + chartTurn F h ψ 1 ⟨X y, y⟩ /
      chartTurn F h ψ 0 ⟨X y, y⟩) = deriv X y * chartTurn F h ψ 0 ⟨X y, y⟩ +
        chartTurn F h ψ 1 ⟨X y, y⟩ := by
    rw [mul_add, mul_div_cancel₀ _ (chartTurn_ne_zero hF hh hψ (hz y)), mul_comm]
  rw [h3, h1, Complex.ofReal_inv, inv_mul_cancel_left₀ h2]

/-- **An upper circle which is pushed over the base point `b` of a lower circle.** -/
theorem exists_pushedCircle (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : IsSurfaceChart o h ψ) {b : ℝ} (hb : b < 0)
    (hzero : ∀ z, IsCombingZero F h (ψ (planePoint z)) → z = b) {aR aL cR cL : ℂ → ℝ}
    (haR : IsAngleOn (chartTurn F h ψ 0) aR (rightSlit b))
    (haL : IsAngleOn (chartTurn F h ψ 0) aL (leftSlit b))
    (hcR : IsAngleOn (chartNormal F h ψ) cR (rightSlit b))
    (hcL : IsAngleOn (chartNormal F h ψ) cL (leftSlit b)) {m : ℤ}
    (hup : ∀ z : ℂ, 0 < z.im → aL z = aR z + (m - 1) ∧ cL z = cR z + -m)
    (hdown : ∀ z : ℂ, z.im < 0 → aL z = aR z + m ∧ cL z = cR z + (1 - m)) {θ ψ₀ : ℝ}
    {ϑ η : ℝ → ℝ} (hβ : IsUpperCircle o F h β θ ϑ η ψ₀)
    (hβ' : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => β' (Circle.exp s)) {c X : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hc : Differentiable ℝ c) (hc' : ∀ y, 0 < deriv c y) (hcI : ∀ y, c y ∈ Ioo 0 (2 * π))
    (hX : ContDiff ℝ 1 X) (hXY : ∀ y, Y ≤ |y| → X =ᶠ[𝓝 y] fun _ => 0) (hX0 : X 0 < b)
    (hψβ : ∀ y : ℝ, ψ (planePoint ⟨0, y⟩) = β (Circle.exp (c y)))
    (hψβ' : ∀ y : ℝ, ψ (planePoint ⟨X y, y⟩) = β' (Circle.exp (c y)))
    (hββ' : ∀ τ ∈ Icc 0 (2 * π), τ ∉ Ioo (c (-Y)) (c Y) →
      (fun s : ℝ => β' (Circle.exp s)) =ᶠ[𝓝 τ] fun s => β (Circle.exp s)) :
    ∃ ϑ' η', IsUpperCircle o F h β' (θ - 1) ϑ' η' ψ₀ ∧
      (∀ τ ∈ Ioo 0 (2 * π), τ ≤ c (-Y) → ϑ' τ = ϑ τ ∧ η' τ = η τ) ∧
      (∀ τ ∈ Ioo 0 (2 * π), c Y ≤ τ → ϑ' τ = ϑ τ - 1 ∧ η' τ = η τ - 1) ∧
      (∃ N : ℤ, 2 * (aR 0 - ϑ (c 0)) ∈ Ioo (-2 * N - 1 : ℝ) (-2 * N) ∧
        2 * (aL (X 0) - ϑ' (c 0)) ∈ Ioo (-2 * N - 1 + 2 * m : ℝ) (-2 * N + 2 * m)) ∧
      η' (c 0) - cL (X 0) = η (c 0) - cR 0 + (m - 1) := by
  obtain ⟨⟨hβs, hϑc, hηc, hang, hϑ0, hϑ1, hη0, hη1, hψ₀, hN1, hN2, hN0⟩, ⟨n, hn⟩, χ, hχ, hχ0⟩ := hβ
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hbase : β' 1 = β 1 := by
    have h1 := (hββ' 0 ⟨le_rfl, hπ.le⟩ fun h => h.1.not_ge (hcI _).1.le).eq_of_nhds
    simpa using h1
  have hψd : ∀ v, MDifferentiableAt (𝓡 3) I ψ v := fun v => hψ.1.mdifferentiableAt (by simp)
  have hXd : Differentiable ℝ X := hX.differentiable (by norm_num)
  -- the rotation and the twist as angles of functions
  set w : ℝ → ℂ := fun τ => turnVector F h (β (Circle.exp τ))
    (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => β (Circle.exp s)) τ (1 : ℝ)) with hw
  set w' : ℝ → ℂ := fun τ => turnVector F h (β' (Circle.exp τ))
    (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => β' (Circle.exp s)) τ (1 : ℝ)) with hw'
  set u : ℝ → ℂ := fun τ => ⟨frameGradient F h (β (Circle.exp τ)) 1,
    frameGradient F h (β (Circle.exp τ)) 2⟩ with hu
  set u' : ℝ → ℂ := fun τ => ⟨frameGradient F h (β' (Circle.exp τ)) 1,
    frameGradient F h (β' (Circle.exp τ)) 2⟩ with hu'
  have hϑ : IsAngleOn w ϑ (Ioo 0 (2 * π)) := ⟨hϑc, fun τ hτ =>
    isAngle_turnVector_velocity.2 (hang τ hτ).1⟩
  have hη : IsAngleOn u η (Ioo 0 (2 * π)) := ⟨hηc, fun τ hτ => (hang τ hτ).2⟩
  have hw'c : Continuous w' := continuous_combingTurn_frameImage hF hh hβ' (1 : ℝ)
  have hu'c : Continuous u' := continuous_complex_mk
    ((continuous_frameGradient hF hh 1).comp hβ'.continuous)
    ((continuous_frameGradient hF hh 2).comp hβ'.continuous)
  have hww : ∀ τ ∈ Ioo 0 (2 * π), τ ∉ Ioo (c (-Y)) (c Y) → w' τ = w τ ∧ u' τ = u τ := by
    intro τ hτ hτY
    have h1 := hββ' τ (Ioo_subset_Icc_self hτ) hτY
    have h2 : frameVelocity F β' τ = frameVelocity F β τ := frameVelocity_congr h1 rfl
    have h3 : β' (Circle.exp τ) = β (Circle.exp τ) := h1.eq_of_nhds
    constructor
    · refine Complex.ext ?_ ?_
      · show frameVelocity F β' τ 0 * _ = frameVelocity F β τ 0 * _
        rw [h2, h3]
      · show frameVelocity F β' τ 1 * _ - frameVelocity F β' τ 2 * _ =
          frameVelocity F β τ 1 * _ - frameVelocity F β τ 2 * _
        rw [h2, h3]
    · rw [hu', hu]
      simp only [h3]
  -- the two curves in the chart
  have hz : ∀ y : ℝ, (⟨0, y⟩ : ℂ) ∈ rightSlit b ∧ (⟨X y, y⟩ : ℂ) ∈ leftSlit b := fun y => by
    refine ⟨.inr hb, ?_⟩
    by_cases hy : y = 0
    · exact .inr (by rw [hy]; exact hX0)
    · exact .inl hy
  have hz0 : ∀ y : ℝ, ¬IsCombingZero F h (ψ (planePoint ⟨0, y⟩)) := fun y h0 =>
    hb.ne' (congrArg Complex.re (hzero _ h0))
  have hz1 : ∀ y : ℝ, ¬IsCombingZero F h (ψ (planePoint ⟨X y, y⟩)) := fun y h0 => by
    have h1 := hzero _ h0
    have h2 : y = 0 := congrArg Complex.im h1
    have h3 : X y = b := congrArg Complex.re h1
    rw [h2] at h3
    exact hX0.ne h3
  have hzc0 : Continuous fun y : ℝ => (⟨0, y⟩ : ℂ) :=
    continuous_complex_mk continuous_const continuous_id
  have hzc1 : Continuous fun y : ℝ => (⟨X y, y⟩ : ℂ) :=
    continuous_complex_mk hX.continuous continuous_id
  have hR := isAngleOn_strand hF hh hψ haR contDiff_const (fun y => (hz y).1) hz0 hβs hc hc' hψβ
  have hL := isAngleOn_strand hF hh hψ haL hX (fun y => (hz y).2) hz1 hβ' hc hc' hψβ'
  have hR' : IsAngleOn (fun y => u (c y)) (fun y => cR ⟨0, y⟩ + 0) univ := by
    simp only [add_zero]
    refine (hcR.comp (φ := fun y : ℝ => (⟨0, y⟩ : ℂ))
      (continuous_complex_mk continuous_const continuous_id).continuousOn fun y _ =>
        (hz y).1).congr fun y _ => ?_
    rw [hu, chartNormal, hψβ]
  have hL' : IsAngleOn (fun y => u' (c y)) (fun y => cL ⟨X y, y⟩ + 0) univ := by
    simp only [add_zero]
    refine (hcL.comp (φ := fun y : ℝ => (⟨X y, y⟩ : ℂ))
      (continuous_complex_mk hX.continuous continuous_id).continuousOn fun y _ =>
        (hz y).2).congr fun y _ => ?_
    rw [hu', chartNormal, hψβ']
  have hne : ∀ τ ∈ Ioo 0 (2 * π), w' τ ≠ 0 ∧ u' τ ≠ 0 := fun τ hτ => by
    by_cases hτY : τ ∈ Ioo (c (-Y)) (c Y)
    · obtain ⟨y, -, rfl⟩ := intermediate_value_Ioo (by linarith) hc.continuous.continuousOn hτY
      exact ⟨ne_zero_of_isAngle (hL.isAngle y (mem_univ y)),
        ne_zero_of_isAngle (hL'.isAngle y (mem_univ y))⟩
    · rw [(hww τ hτ hτY).1, (hww τ hτ hτY).2]
      exact ⟨ne_zero_of_isAngle (hϑ.isAngle τ hτ), ne_zero_of_isAngle (hη.isAngle τ hτ)⟩
  obtain ⟨ϑ', hϑ', hϑ1', hϑ2', hϑ3'⟩ := hϑ.exists_pushed hw'c.continuousOn
    (fun τ hτ => (hne τ hτ).1) (fun z hz => (hup z hz).1) (fun z hz => (hdown z hz).1) hY
    hc.continuous hcI (fun τ hτ hτY => (hww τ hτ hτY).1) (fun y hy => ⟨(hXY y hy).eq_of_nhds, by
      rw [strandAngle, strandAngle, (hXY y hy).deriv_eq, (hXY y hy).eq_of_nhds]⟩) hR hL
  obtain ⟨η', hη', hη1', hη2', hη3'⟩ := hη.exists_pushed hu'c.continuousOn
    (fun τ hτ => (hne τ hτ).2) (fun z hz => (hup z hz).2) (fun z hz => (hdown z hz).2) hY
    hc.continuous hcI (fun τ hτ hτY => (hww τ hτ hτY).2)
    (fun y hy => ⟨(hXY y hy).eq_of_nhds, rfl⟩) hR' hL'
  -- the ends
  have hlow : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ∈ Ioo 0 (2 * π) ∧ τ ≤ c (-Y) := by
    filter_upwards [Ioo_mem_nhdsGT (hcI (-Y)).1] with τ hτ
    exact ⟨⟨hτ.1, hτ.2.trans (hcI _).2⟩, hτ.2.le⟩
  have hupp : ∀ᶠ τ : ℝ in 𝓝[<] (2 * π), τ ∈ Ioo 0 (2 * π) ∧ c Y ≤ τ := by
    filter_upwards [Ioo_mem_nhdsLT (hcI Y).2] with τ hτ
    exact ⟨⟨(hcI _).1.trans hτ.1, hτ.2⟩, hτ.1.le⟩
  have hdiff : (m : ℝ) - 1 - m = -1 ∧ -(m : ℝ) - (1 - m) = -1 := ⟨by ring, by ring⟩
  rw [hdiff.1] at hϑ2'
  rw [hdiff.2] at hη2'
  refine ⟨ϑ', η', ⟨⟨hβ', hϑ'.continuousOn, hη'.continuousOn, fun τ hτ =>
      ⟨isAngle_turnVector_velocity.1 (hϑ'.isAngle τ hτ), hη'.isAngle τ hτ⟩,
      hϑ0.congr' (hlow.mono fun τ hτ => (hϑ1' τ hτ.1 hτ.2).symm),
      (hϑ1.add_const (-1)).congr' (hupp.mono fun τ hτ => (hϑ2' τ hτ.1 hτ.2).symm),
      hη0.congr' (hlow.mono fun τ hτ => (hη1' τ hτ.1 hτ.2).symm), ?_, hψ₀, hbase.symm ▸ hN1,
      hbase.symm ▸ hN2, hbase.symm ▸ hN0⟩, ⟨n - 1, ?_⟩, χ, hχ, hχ0.trans hbase.symm⟩,
    fun τ hτ h1 => ⟨hϑ1' τ hτ h1, hη1' τ hτ h1⟩, fun τ hτ h1 => ⟨hϑ2' τ hτ h1, hη2' τ hτ h1⟩,
    ?_, ?_⟩
  · rw [show ψ₀ + 1 * (θ - 1) = ψ₀ + 1 * θ + -1 by ring]
    exact (hη1.add_const (-1)).congr' (hupp.mono fun τ hτ => (hη2' τ hτ.1 hτ.2).symm)
  · rw [hn]
    push_cast
    ring
  · obtain ⟨N, hN⟩ := hR.exists_int (hϑ.comp hc.continuous.continuousOn fun y _ => hcI y)
      isPreconnected_univ
    have h1 := hN 0 (mem_univ _)
    obtain ⟨h2, h3⟩ := strandAngle_mem (X := fun _ => 0) hF hh hψ (hz0 0)
    obtain ⟨h4, h5⟩ := strandAngle_mem (X := X) hF hh hψ (hz1 0)
    have e1 : aR (⟨0, 0⟩ : ℂ) = aR 0 := rfl
    have e2 : aL (⟨X 0, 0⟩ : ℂ) = aL (X 0) := rfl
    rw [e1] at h1
    rw [e2] at hϑ3'
    refine ⟨N, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have e2 : cL (⟨X 0, 0⟩ : ℂ) = cL (X 0) := rfl
    rw [hη3', e2]
    ring

end FurtherProofs.KuperbergFramed
