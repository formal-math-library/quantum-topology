/-
Points in general position stay in general position when the surface is moved.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Stability
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Values
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit

/-!
# Points in general position on a family of surfaces

Holomorphic differentials of surfaces that depend continuously on a parameter have limits: scaled
to have norm one they are bounded on compact sets.  So three points of a surface of genus two in
general position stay so on the nearby surfaces.

## Main results

* `FurtherTheory.Faithful.Szego.exists_tendsto_differentials`: limits of differentials.
* `FurtherTheory.Faithful.Szego.eventually_isTriple`: points in general position stay so.
-/

open Complex Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn StableMappingClass.Moduli
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ]

/-- The norm of a differential does not change under the group. -/
theorem im_mul_norm_moebius {ι : Γ →* SL(2, ℝ)} {w : ℂ → ℂ} (hw : w ∈ differentials ι) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (γ : Γ) :
    (moebius (ι γ) z).im * ‖w (moebius (ι γ) z)‖ = z.im * ‖w z‖ := by
  have h0 := norm_ne_zero_iff.2 (automorphyFactor_ne_zero (ι γ) hz)
  have h1 : (moebius (ι γ) z).im = z.im / ‖automorphyFactor (ι γ) z‖ ^ 2 := by
    lift z to UpperHalfPlane using hz
    rw [moebius_coe, Complex.sq_norm]
    refine (UpperHalfPlane.im_smul_eq_div_normSq (ι γ : GL (Fin 2) ℝ) z).trans ?_
    simp
    rfl
  rw [h1, hw.2.1 γ z hz, norm_mul, norm_pow]
  field_simp

variable {Q : Type*} [TopologicalSpace Q] {q₀ : Q} {ι : Q → Γ →* SL(2, ℝ)}

/-- The transformations depend continuously on the parameter. -/
theorem tendsto_moebius (hι : ∀ γ i j, ContinuousAt (fun q => ι q γ i j) q₀) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun q => automorphyFactor (ι q γ) z) (𝓝 q₀) (𝓝 (automorphyFactor (ι q₀ γ) z)) ∧
      Tendsto (fun q => moebius (ι q γ) z) (𝓝 q₀) (𝓝 (moebius (ι q₀ γ) z)) := by
  have h1 : ∀ i j, ContinuousAt (fun q => ((ι q γ i j : ℝ) : ℂ)) q₀ := fun i j =>
    continuous_ofReal.continuousAt.comp (hι γ i j)
  have h2 : ∀ i, ContinuousAt (fun q => ((ι q γ i 0 : ℝ) : ℂ) * z + ((ι q γ i 1 : ℝ) : ℂ)) q₀ :=
    fun i => ((h1 i 0).mul continuousAt_const).add (h1 i 1)
  exact ⟨h2 1, (h2 0).div (h2 1) (denom_moebius_ne_zero _ hz)⟩

/-- **Limits of differentials.**  Differentials of nearby surfaces, suitably scaled, converge to a
differential that is not zero. -/
theorem exists_tendsto_differentials (h : IsProperCocompact (ι q₀))
    (hι : ∀ γ i j, ContinuousAt (fun q => ι q γ i j) q₀) {u : Ultrafilter Q} (hu : u ≤ 𝓝 q₀)
    {w : Q → ℂ → ℂ} (hw : ∀ᶠ q in u, w q ∈ differentials (ι q) ∧ w q ≠ 0) :
    ∃ c : Q → ℂ, ∃ W ∈ differentials (ι q₀), W ≠ 0 ∧
      ∀ z ∈ upperHalfPlaneSet, Tendsto (fun q => c q * w q z) u (𝓝 (W z)) := by
  obtain ⟨M, hM, hMU, hcov⟩ := exists_isCompact_moebius h hι
  -- scale the differentials so that their largest norm is one
  have hc : ∀ q, ∃ c p : ℂ, (w q ∈ differentials (ι q) ∧ w q ≠ 0) →
      (∀ z ∈ upperHalfPlaneSet, ∃ γ, moebius (ι q γ) z ∈ M) →
      c • w q ∈ differentials (ι q) ∧ p ∈ M ∧ p.im * ‖c * w q p‖ = 1 ∧
        ∀ z ∈ upperHalfPlaneSet, z.im * ‖c * w q z‖ ≤ 1 := by
    intro q
    by_cases h1 : (w q ∈ differentials (ι q) ∧ w q ≠ 0) ∧
      ∀ z ∈ upperHalfPlaneSet, ∃ γ, moebius (ι q γ) z ∈ M
    swap
    · exact ⟨0, 0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
    obtain ⟨⟨hq, hq0⟩, hq'⟩ := h1
    obtain ⟨z₀, hz₀⟩ : ∃ z, w q z ≠ 0 := Function.ne_iff.1 hq0
    have hz₀U : z₀ ∈ upperHalfPlaneSet := by_contra fun h => hz₀ (hq.2.2 _ h)
    obtain ⟨γ₀, hγ₀⟩ := hq' z₀ hz₀U
    obtain ⟨p, hp, hmax⟩ := hM.exists_isMaxOn ⟨_, hγ₀⟩ (f := fun z => z.im * ‖w q z‖)
      (continuous_im.continuousOn.mul (hq.1.continuousOn.mono hMU).norm)
    have hle : ∀ z ∈ upperHalfPlaneSet, z.im * ‖w q z‖ ≤ p.im * ‖w q p‖ := fun z hz => by
      obtain ⟨γ, hγ⟩ := hq' z hz
      rw [← im_mul_norm_moebius hq hz γ]
      exact hmax hγ
    have hpos : 0 < p.im * ‖w q p‖ := (mul_pos hz₀U (norm_pos_iff.2 hz₀)).trans_le (hle _ hz₀U)
    refine ⟨((p.im * ‖w q p‖)⁻¹ : ℝ), p, fun _ _ => ⟨Submodule.smul_mem _ _ hq, hp, ?_,
      fun z hz => ?_⟩⟩
    · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), mul_left_comm,
        inv_mul_cancel₀ hpos.ne']
    · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), mul_left_comm,
        inv_mul_le_one₀ hpos]
      exact hle z hz
  choose c p hcp using hc
  have hG : ∀ᶠ q in u, c q • w q ∈ differentials (ι q) ∧ p q ∈ M ∧
      (p q).im * ‖c q * w q (p q)‖ = 1 ∧
      ∀ z ∈ upperHalfPlaneSet, z.im * ‖c q * w q z‖ ≤ 1 := by
    filter_upwards [hw, hu hcov] with q h1 h2
    exact hcp q h1 h2.2
  -- the limit
  have hball : ∀ z ∈ upperHalfPlaneSet, ∀ v ∈ ball z (z.im / 2), z.im / 2 ≤ v.im :=
      fun z hz v hv => by
    have h1 := (abs_im_le_norm (v - z)).trans (mem_ball_iff_norm.1 hv).le
    rw [sub_im] at h1
    linarith [(abs_le.1 h1).1]
  have hlim : ∀ z ∈ upperHalfPlaneSet, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball z (z.im / 2)) ∧
      ∀ a : Q → ℂ, ∀ b ∈ ball z (z.im / 2), Tendsto a u (𝓝 b) →
        Tendsto (fun q => c q * w q (a q)) u (𝓝 (H b)) := fun z hz => by
    have hz0 : 0 < z.im := hz
    obtain ⟨H, hH, hH'⟩ := exists_limit_of_bounded u (G := fun q => c q • w q) (c := z)
      (R := z.im / 2) (M := 2 / z.im) (by
        filter_upwards [hG] with q hq
        have h1 : ball z (z.im / 2) ⊆ upperHalfPlaneSet := fun v hv =>
          (half_pos hz0).trans_le (hball z hz v hv)
        refine ⟨hq.1.1.mono h1, fun v hv => ?_⟩
        rw [le_div_iff₀ hz0]
        have h2 := hq.2.2.2 v (h1 hv)
        have h3 := mul_le_mul_of_nonneg_right (hball z hz v hv) (norm_nonneg (c q * w q v))
        rw [Pi.smul_apply, smul_eq_mul]
        linarith)
    refine ⟨H, hH, fun a b hb ha => ?_⟩
    have h1 := hH' (dist b z) hb (fun q v => v + (a q - b)) (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 ha ε hε] with q hq v _
      rw [id, dist_eq_norm, sub_add_cancel_left, norm_neg, ← dist_eq_norm]
      exact hq)
    simpa using h1.tendsto_at (x := b) (mem_closedBall.2 le_rfl)
  choose! H hH hH' using hlim
  have hself : ∀ z ∈ upperHalfPlaneSet, z ∈ ball z (z.im / 2) := fun z hz =>
    mem_ball_self (half_pos hz)
  classical
  set W : ℂ → ℂ := fun z => if z ∈ upperHalfPlaneSet then H z z else 0 with hW
  have hWa : ∀ (a : Q → ℂ), ∀ b ∈ upperHalfPlaneSet, Tendsto a u (𝓝 b) →
      Tendsto (fun q => c q * w q (a q)) u (𝓝 (W b)) := fun a b hb ha => by
    rw [hW]
    simp only [if_pos hb]
    exact hH' b hb a b (hself b hb) ha
  refine ⟨c, W, ⟨fun z hz => ?_, fun γ z hz => ?_, fun z hz => if_neg hz⟩, fun h0 => ?_,
    fun z hz => hWa _ z hz tendsto_const_nhds⟩
  · have hn := isOpen_ball.mem_nhds (hself z hz)
    refine (((hH z hz).differentiableAt hn).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hn, isOpen_upperHalfPlaneSet.mem_nhds hz] with v hv hvU
    exact tendsto_nhds_unique (hWa _ v hvU tendsto_const_nhds)
      (hH' z hz _ v hv tendsto_const_nhds)
  · obtain ⟨h1, h2⟩ := tendsto_moebius hι γ hz
    refine tendsto_nhds_unique (hWa _ _ (moebius_mem _ hz) (h2.mono_left hu))
      ((((h1.mono_left hu).pow 2).mul (hWa _ z hz tendsto_const_nhds)).congr' ?_)
    filter_upwards [hG] with q hq
    exact (hq.1.2.1 γ z hz).symm
  · obtain ⟨b, hb, hpb⟩ := isCompact_iff_ultrafilter_le_nhds.1 hM (u.map p)
      (le_principal_iff.2 (hG.mono fun q hq => hq.2.1))
    have h1 : Tendsto (fun q => (p q).im * ‖c q * w q (p q)‖) u (𝓝 (b.im * ‖W b‖)) :=
      ((continuous_im.tendsto b).comp hpb).mul (hWa p b (hMU hb) hpb).norm
    have h2 := tendsto_nhds_unique h1
      (tendsto_const_nhds.congr' (hG.mono fun q hq => hq.2.2.1.symm))
    rw [h0, Pi.zero_apply, norm_zero, mul_zero] at h2
    exact zero_ne_one h2

/-- On the nearby surfaces a differential that vanishes at the same two points is zero. -/
theorem eventually_eq_zero (h : IsProperCocompact (ι q₀))
    (hι : ∀ γ i j, ContinuousAt (fun q => ι q γ i j) q₀) {a b : ℂ} (ha : a ∈ upperHalfPlaneSet)
    (hb : b ∈ upperHalfPlaneSet) (h0 : ∀ w ∈ differentials (ι q₀), w a = 0 → w b = 0 → w = 0) :
    ∀ᶠ q in 𝓝 q₀, ∀ w ∈ differentials (ι q), w a = 0 → w b = 0 → w = 0 := by
  by_contra hn
  rw [not_eventually] at hn
  push Not at hn
  obtain ⟨u, hu⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 hn)
  rw [le_inf_iff, le_principal_iff] at hu
  have hw : ∀ q, (∃ w ∈ differentials (ι q), w a = 0 ∧ w b = 0 ∧ w ≠ 0) →
      ∃ w ∈ differentials (ι q), w a = 0 ∧ w b = 0 ∧ w ≠ 0 := fun q hq => hq
  choose! w hw using hw
  have hw' : ∀ᶠ q in u, w q ∈ differentials (ι q) ∧ w q a = 0 ∧ w q b = 0 ∧ w q ≠ 0 := by
    filter_upwards [hu.2] with q hq using hw q hq
  obtain ⟨c, W, hW, hW0, hlim⟩ := exists_tendsto_differentials h hι hu.1
    (hw'.mono fun q hq => ⟨hq.1, hq.2.2.2⟩)
  exact hW0 (h0 W hW
    (tendsto_nhds_unique (hlim a ha) (tendsto_const_nhds.congr' (hw'.mono fun q hq => by
      simp only [hq.2.1, mul_zero])))
    (tendsto_nhds_unique (hlim b hb) (tendsto_const_nhds.congr' (hw'.mono fun q hq => by
      simp only [hq.2.2.1, mul_zero]))))

/-- **Points in general position stay so**: on the nearby surfaces the same three points are in
general position. -/
theorem eventually_isTriple (h : IsProperCocompact (ι q₀))
    (hι : ∀ γ i j, ContinuousAt (fun q => ι q γ i j) q₀)
    (hdim : ∀ᶠ q in 𝓝 q₀, Module.finrank ℂ (differentials (ι q)) = 2) {x : Fin 3 → ℂ}
    {m : Fin 3 → ℂ → ℂ} (hx : IsTriple (ι q₀) x m) :
    ∀ᶠ q in 𝓝 q₀, ∃ m, IsTriple (ι q) x m := by
  have h0 : ∀ᶠ q in 𝓝 q₀, ∀ i j, i ≠ j → ∀ w ∈ differentials (ι q), w (x i) = 0 → w (x j) = 0 →
      w = 0 := eventually_all.2 fun i => eventually_all.2 fun j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun q h => absurd hij h
    · exact (eventually_eq_zero h hι (hx.mem i) (hx.mem j) (hx.eq_zero i j hij)).mono
        fun q hq _ => hq
  filter_upwards [hdim, h0] with q h1 h2
  exact exists_isTriple_of_eq_zero h1 hx.mem h2

end FurtherTheory.Faithful.Szego

end
