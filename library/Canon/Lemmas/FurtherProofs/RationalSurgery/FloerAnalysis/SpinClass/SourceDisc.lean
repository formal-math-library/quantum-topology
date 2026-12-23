/-
Small discs of the level whose trajectories come from the source.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.DiscTurning
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerExtension

/-!
# Discs from the source

About a point of the level whose trajectory comes from the source the trajectories through a
small cap of a sphere about the source cut a small disc.  The rest of the sphere is a disc, so a
function without zeros off the disc of the level which is `1` near the circles extends over it.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.exists_sourceFrame`: coordinates with the point on the axis.
* `FloerAnalysis.SpinClass.LowerFlow.exists_sourceDisc`: the disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function PoleDegree EulerVect ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- The length of a positive multiple. -/
theorem len_smul_pos {c : ℝ} (hc : 0 ≤ c) (Y : ℝ × ℂ) : len (c • Y) = c * len Y := by
  simp only [len, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc, smul_eq_mul]
  rw [show (c * Y.1) ^ 2 + (c * ‖Y.2‖) ^ 2 = c ^ 2 * (Y.1 ^ 2 + ‖Y.2‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- A unit vector has length one. -/
theorem len_unit {Y : ℝ × ℂ} (hY : Y ≠ 0) : len (unit Y) = 1 := by
  rw [PoleDegree.unit, len_smul_pos (inv_nonneg.2 (len_pos hY).le), inv_mul_cancel₀
    (len_pos hY).ne']

/-- The unit vector is continuous off the origin. -/
theorem continuousOn_unit : ContinuousOn PoleDegree.unit {(0 : ℝ × ℂ)}ᶜ :=
  ((continuous_len.continuousOn).inv₀ fun _ hY => (len_pos hY).ne').smul continuousOn_id

/-- The sup norm is at most the length. -/
theorem norm_le_len (Y : ℝ × ℂ) : ‖Y‖ ≤ len Y := by
  have h := len_sq Y
  have h0 : 0 ≤ len Y := Real.sqrt_nonneg _
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨abs_le.2 ⟨by nlinarith [norm_nonneg Y.2], by nlinarith [norm_nonneg Y.2]⟩,
    by nlinarith [norm_nonneg Y.2, sq_nonneg Y.1]⟩

namespace LowerFlow

open _root_.FloerAnalysis.SpinClass.LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {κ : (ℝ × ℂ) ≃L[ℝ] R3} (hκ : F.IsSourceFrame κ)

include hκ

omit [CompactSpace M] in
/-- Multiples go along the flow. -/
theorem flow_sourcePoint {Y : ℝ × ℂ} (hY : len Y ≤ 1) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    F.Θ (Real.log c) (F.sourcePoint κ Y) = F.sourcePoint κ (c • Y) := by
  obtain ⟨ρ, hρ, h⟩ := hκ
  rw [sourcePoint, F.flow_mem_ball₀ hρ (h Y hY).1 (Real.log_nonpos hc.le hc1), Real.exp_log hc,
    ← map_smul]
  rfl

omit [CompactSpace M] in
/-- Multiples exit alike. -/
theorem exit_smul {Y : ℝ × ℂ} (hY : len Y ≤ 1) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (F.sourcePoint κ (c • Y) ∈ F.crossing ↔ F.sourcePoint κ Y ∈ F.crossing) ∧
      (F.sourcePoint κ Y ∈ F.crossing →
        F.exit (F.sourcePoint κ (c • Y)) = F.exit (F.sourcePoint κ Y)) := by
  rw [← flow_sourcePoint hκ hY hc hc1]
  refine ⟨⟨fun h => ?_, fun h => F.flow_mem_crossing h _⟩, fun h => F.exit_flow h _⟩
  have := F.flow_mem_crossing h (-Real.log c)
  rwa [F.flow_neg] at this

omit [CompactSpace M] in
/-- Points which exit alike are on one ray. -/
theorem exists_smul_of_exit {Y Y' : ℝ × ℂ} (hY : len Y ≤ 1) (hY' : len Y' ≤ 1)
    (h : F.sourcePoint κ Y ∈ F.crossing) (h' : F.sourcePoint κ Y' ∈ F.crossing)
    (e : F.exit (F.sourcePoint κ Y) = F.exit (F.sourcePoint κ Y')) :
    ∃ c : ℝ, 0 < c ∧ Y = c • Y' := by
  wlog hle : F.time (F.sourcePoint κ Y') ≤ F.time (F.sourcePoint κ Y) generalizing Y Y'
  · obtain ⟨c, hc, hcY⟩ := this hY' hY h' h e.symm (le_of_not_ge hle)
    exact ⟨c⁻¹, inv_pos.2 hc, by rw [hcY, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
  set t := F.time (F.sourcePoint κ Y') - F.time (F.sourcePoint κ Y)
  have hf : F.Θ t (F.sourcePoint κ Y') = F.sourcePoint κ Y := by
    rw [show t = -F.time (F.sourcePoint κ Y) + F.time (F.sourcePoint κ Y') by ring, F.flow_add]
    show F.Θ _ (F.exit _) = _
    rw [← e]
    exact F.flow_neg _ _
  refine ⟨Real.exp t, Real.exp_pos t, κ.injective ?_⟩
  have h1 := flow_sourcePoint hκ hY' (Real.exp_pos t)
    (Real.exp_le_one_iff.2 (by simp only [t]; linarith))
  rw [Real.log_exp, hf] at h1
  have hl : len (Real.exp t • Y') ≤ 1 := by
    rw [len_smul_pos (Real.exp_pos t).le]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (Real.exp_le_one_iff.2 (by simp only [t]; linarith))).trans hY'
  exact F.e₀.symm.injOn (sourcePoint_spec hκ hY).1 (sourcePoint_spec hκ hl).1 h1

omit hκ

omit [CompactSpace M] in
variable (F) in
/-- A source frame with a given trajectory from the source on the axis. -/
theorem exists_sourceFrame {z : M} (hz : z ∈ F.level)
    (hlim : Tendsto (fun t => F.Θ t z) atBot (𝓝 F.a₀)) :
    ∃ κ : (ℝ × ℂ) ≃L[ℝ] R3, F.IsSourceFrame κ ∧ F.sourcePoint κ (1, 0) ∈ F.crossing ∧
      F.exit (F.sourcePoint κ (1, 0)) = z := by
  have ht : (0 : R3) ∈ F.e₀.target := F.e₀_a₀ ▸ F.e₀.map_source F.mem_e₀
  have hlow : ∀ᶠ y in 𝓝 (0 : R3), F.f (F.e₀.symm y) < F.c := by
    refine (F.f_smooth.continuous.continuousAt.comp (F.e₀.continuousAt_symm ht)).eventually
      (gt_mem_nhds ?_)
    show F.f (F.e₀.symm 0) < F.c
    rw [← F.e₀_a₀, F.e₀.left_inv F.mem_e₀]
    exact F.a₀_lt
  obtain ⟨ρ, hρ, hsub⟩ := eventually_nhds_iff_ball.1
    ((Filter.eventually_mem_set.2 (F.e₀.open_target.mem_nhds ht)).and hlow)
  have htarget : ball (0 : R3) ρ ⊆ F.e₀.target := fun y hy => (hsub y hy).1
  obtain ⟨t₀, hts, htb⟩ : ∃ t₀, F.Θ t₀ z ∈ F.e₀.source ∧ F.e₀ (F.Θ t₀ z) ∈ ball 0 ρ := by
    have h1 := hlim.eventually (F.e₀.open_source.mem_nhds F.mem_e₀)
    have h2 := ((F.e₀.continuousAt F.mem_e₀).tendsto.comp hlim).eventually (ball_mem_nhds _ hρ)
    rw [F.e₀_a₀] at h2
    exact (h1.and h2).exists
  set y := F.e₀ (F.Θ t₀ z)
  have hv : axes.symm y ≠ 0 := fun h => by
    have h1 : F.Θ t₀ z = F.a₀ := F.e₀.injOn hts F.mem_e₀ (by
      rw [F.e₀_a₀]; exact axes.symm.injective (h.trans (map_zero _).symm))
    have h2 := congrArg (F.Θ (-t₀)) h1
    rw [F.flow_neg, F.flow_of_zero F.field_a₀] at h2
    exact F.ne_zero_of_level hz (h2 ▸ F.field_a₀)
  obtain ⟨s, -, hs⟩ := exists_hasPoleDegree_lift (f := fun _ : ℂ => axes.symm y)
    continuousOn_const fun _ _ => hv
  obtain ⟨hsp, hs0⟩ := hs 0 (mem_closedBall_self zero_le_one)
  set N := Complex.normSq (s 0).1 + Complex.normSq (s 0).2
  have hN : 0 < N := normSq_add_pos hs0
  have hl : 0 < len (axes.symm y) := len_pos hv
  let T : (ℝ × ℂ) ≃L[ℝ] R3 := ((LinearEquiv.ofBijective (spinorRotation (s 0)).toLinearMap
    ⟨injective_spinorRotation hs0,
      LinearMap.injective_iff_surjective.1
        (injective_spinorRotation hs0)⟩).toContinuousLinearEquiv).trans
    axes
  set C := ‖(T : (ℝ × ℂ) →L[ℝ] R3)‖
  set k := min (ρ / (2 * (C + 1))) (len (axes.symm y) / N)
  have hk : 0 < k := lt_min (div_pos hρ (by positivity)) (div_pos hl hN)
  set κ : (ℝ × ℂ) ≃L[ℝ] R3 := T.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 k hk.ne'))
  have hκY : ∀ Y, κ Y = k • T Y := fun Y => rfl
  have hframe : F.IsSourceFrame κ := ⟨ρ, htarget, fun Y hY => by
    have hb : κ Y ∈ ball (0 : R3) ρ := by
      rw [mem_ball_zero_iff, hκY, norm_smul, Real.norm_of_nonneg hk.le]
      have h1 : ‖T Y‖ ≤ C * 1 := ((T : (ℝ × ℂ) →L[ℝ] R3).le_opNorm Y).trans
        (mul_le_mul_of_nonneg_left ((norm_le_len Y).trans hY) (norm_nonneg _))
      calc k * ‖T Y‖ ≤ ρ / (2 * (C + 1)) * (C + 1) :=
            mul_le_mul (min_le_left _ _) (h1.trans (by linarith)) (norm_nonneg _) (by positivity)
        _ < ρ := by
            have : (0 : ℝ) < C + 1 := by positivity
            field_simp
            linarith
    exact ⟨hb, (hsub _ hb).2⟩⟩
  set c := k * (N / len (axes.symm y))
  have hc : 0 < c := mul_pos hk (div_pos hN hl)
  have hc1 : c ≤ 1 := by
    calc c ≤ len (axes.symm y) / N * (N / len (axes.symm y)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (div_pos hN hl).le
      _ = 1 := by field_simp
  have hax : κ (1, 0) = c • y := by
    have h1 := spinorRotation_north hsp
    have h2 : spinorRotation (s 0) (1, 0) = (N / len (axes.symm y)) • axes.symm y := by
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [hκY, show T (1, 0) = axes (spinorRotation (s 0) (1, 0)) from rfl, h2, map_smul,
      axes.apply_symm_apply, smul_smul]
  have hpt : F.sourcePoint κ (1, 0) = F.Θ (Real.log c + t₀) z := by
    rw [sourcePoint, hax, F.flow_add, ← F.e₀.left_inv hts]
    show _ = F.Θ _ (F.e₀.symm y)
    rw [F.flow_mem_ball₀ htarget htb (Real.log_nonpos hc.le hc1), Real.exp_log hc]
  have hzc := F.mem_crossing_of_level hz
  exact ⟨κ, hframe, hpt ▸ F.flow_mem_crossing hzc _,
    by rw [hpt, F.exit_flow hzc, F.exit_level hz]⟩

variable (F) in
/-- **The disc.** -/
theorem exists_sourceDisc {z : M} (hz : z ∈ F.level)
    (hlim : Tendsto (fun t => F.Θ t z) atBot (𝓝 F.a₀)) {V : Set M} (hV : IsOpen V) (hzV : z ∈ V) :
    ∃ O D : Set M, z ∈ O ∧ O ⊆ D ∧ D ⊆ F.level ∩ V ∧ IsCompact D ∧
      (∃ U, IsOpen U ∧ O = U ∩ F.level) ∧ IsPreconnected (D \ O) ∧ (D \ O).Nonempty ∧
      (∀ f : M → ℂ, ContinuousOn f D → (∀ p ∈ D, f p ≠ 0) →
        ∃ l : M → ℂ, ContinuousOn l D ∧ ∀ p ∈ D, Complex.exp (l p) = f p) ∧
      ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
        ContinuousOn q (F.level \ O) → (∀ p ∈ F.level \ O, q p ≠ 0) →
        (∀ p ∈ (F.level \ O) ∩ W, q p = 1) →
        ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
          ∀ p ∈ F.level \ O, A p = q p := by
  obtain ⟨κ, hκ, hκc, hκz⟩ := F.exists_sourceFrame hz hlim
  -- the cap
  set P : ℂ → M := fun η => F.sourcePoint κ (unit (1, η)) with hP
  have hne1 : ∀ η : ℂ, ((1 : ℝ), η) ≠ 0 := fun η h => one_ne_zero (congrArg Prod.fst h)
  have hu : Continuous fun η : ℂ => unit ((1 : ℝ), η) :=
    continuousOn_unit.comp_continuous (by fun_prop) hne1
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun η =>
    ContinuousAt.comp (f := fun η : ℂ => unit ((1 : ℝ), η)) (x := η)
      (continuousAt_sourcePoint hκ (len_unit (hne1 η)).le) hu.continuousAt
  have hP0 : P 0 = F.sourcePoint κ (1, 0) := by
    show F.sourcePoint κ (unit (1, 0)) = _
    simp [PoleDegree.unit, len]
  obtain ⟨a₀, ha₀, hsmall⟩ : ∃ a₀ > (0 : ℝ), ∀ η : ℂ, ‖η‖ < a₀ →
      P η ∈ F.crossing ∧ F.exit (P η) ∈ V := by
    have h1 : ∀ᶠ η in 𝓝 (0 : ℂ), P η ∈ F.crossing :=
      hPc.continuousAt.eventually (F.isOpen_crossing.mem_nhds (hP0 ▸ hκc))
    have h2 : ∀ᶠ η in 𝓝 (0 : ℂ), F.exit (P η) ∈ V :=
      ((F.continuousAt_exit (hP0 ▸ hκc)).comp hPc.continuousAt).eventually
        (hV.mem_nhds (show F.exit (P 0) ∈ V by rw [hP0, hκz]; exact hzV))
    obtain ⟨a, ha, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    exact ⟨a, ha, fun η hη => h (by rwa [dist_zero_right])⟩
  set Q := 4 / a₀ + 2 with hQ
  have hQ2 : 2 ≤ Q := by simp only [hQ]; linarith [div_pos (show (0:ℝ) < 4 by norm_num) ha₀]
  have hQd : 0 < Q ^ 2 - 1 := by nlinarith
  set a := 2 * Q / (Q ^ 2 - 1) with ha
  have hapos : 0 < a := div_pos (by linarith) hQd
  have haa : a < a₀ := by
    rw [ha, div_lt_iff₀ hQd]
    have h4 : Q * a₀ = 4 + 2 * a₀ := by
      simp only [hQ]
      field_simp
    nlinarith
  set ψ : ℂ → M := fun η => F.exit (P η) with hψ
  have hcross : ∀ η ∈ closedBall (0 : ℂ) a, P η ∈ F.crossing := fun η hη =>
    (hsmall η ((mem_closedBall_zero_iff.1 hη).trans_lt haa)).1
  have hψc : ContinuousOn ψ (closedBall 0 a) := fun η hη =>
    ((F.continuousAt_exit (hcross η hη)).comp hPc.continuousAt).continuousWithinAt
  have hray : ∀ η η' : ℂ, ∀ c : ℝ, unit ((1 : ℝ), η) = c • unit ((1 : ℝ), η') → η = η' :=
    fun η η' c e => by
      have h1 := congrArg Prod.fst e
      have h2 := congrArg Prod.snd e
      simp only [PoleDegree.unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, smul_smul]
        at h1 h2
      rw [← h1] at h2
      exact smul_right_injective ℂ (inv_ne_zero (len_pos (hne1 η)).ne') h2
  have hinj : InjOn ψ (closedBall 0 a) := fun η hη η' hη' e => by
    obtain ⟨c, -, hc⟩ := exists_smul_of_exit hκ (len_unit (hne1 η)).le (len_unit (hne1 η')).le
      (hcross η hη) (hcross η' hη') e
    exact hray η η' c hc
  set D := ψ '' closedBall 0 a
  set O := ψ '' ball 0 a
  have hDO : D \ O = ψ '' sphere 0 a := by
    rw [← hinj.image_sdiff_subset ball_subset_closedBall, closedBall_sdiff_ball]
  -- open in the level
  set C : Set (ℝ × ℂ) := {Y | len Y < 1 ∧ 0 < Y.1 ∧ ‖Y.2‖ < a * Y.1}
  have hC : IsOpen C := (isOpen_lt continuous_len continuous_const).inter
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) (continuous_const.mul continuous_fst)))
  have hopen : ∃ U, IsOpen U ∧ O = U ∩ F.level := by
    refine ⟨⋃ t : ℝ, F.Θ t ⁻¹' (F.e₀.symm '' (κ '' C)), isOpen_iUnion fun t =>
      (F.e₀.isOpen_image_symm_of_subset_target (κ.toHomeomorph.isOpenMap _ hC) ?_).preimage
        (F.continuous_flow_at t), Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨Y, hY, rfl⟩
      exact (sourcePoint_spec hκ hY.1.le).1
    · rintro _ ⟨η, hη, rfl⟩
      have hη' := ball_subset_closedBall hη
      have hlev := F.exit_mem_level (hcross η hη')
      refine ⟨mem_iUnion.2 ⟨Real.log (1 / 2) + -F.time (P η), κ ((1 / 2 : ℝ) • unit ((1 : ℝ), η)),
        ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩, hlev⟩
      · rw [len_smul_pos (by norm_num), len_unit (hne1 η)]
        norm_num
      · simp [PoleDegree.unit, len_pos (hne1 η)]
      · have := mem_ball_zero_iff.1 hη
        have hp := len_pos (hne1 η)
        simp [PoleDegree.unit, abs_of_pos hp]
        field_simp
        linarith
      · show F.sourcePoint κ _ = F.Θ _ (F.exit (P η))
        rw [F.flow_add, exit, F.flow_neg,
          flow_sourcePoint hκ (len_unit (hne1 η)).le (by norm_num) (by norm_num)]
    · rintro q ⟨hq, hql⟩
      obtain ⟨t, _, ⟨Y, ⟨hY1, hY2, hY3⟩, rfl⟩, e⟩ := mem_iUnion.1 hq
      have hqc := F.mem_crossing_of_level hql
      have he : F.exit (F.sourcePoint κ Y) = q := by
        show F.exit (F.e₀.symm (κ Y)) = q
        rw [e, F.exit_flow hqc, F.exit_level hql]
      have hη : Y.2 / (Y.1 : ℂ) ∈ ball (0 : ℂ) a := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hY2.le,
          div_lt_iff₀ hY2]
        exact hY3
      refine ⟨_, hη, ?_⟩
      have hY0 : Y ≠ 0 := fun h => by simp [h] at hY2
      have hu' : unit ((1 : ℝ), Y.2 / (Y.1 : ℂ)) = unit Y := by
        have e' : ((1 : ℝ), Y.2 / (Y.1 : ℂ)) = Y.1⁻¹ • Y := Prod.ext
          (by simp [hY2.ne']) (by simp [Complex.real_smul, div_eq_inv_mul])
        rw [PoleDegree.unit, e', len_smul_pos (inv_nonneg.2 hY2.le), smul_smul, PoleDegree.unit]
        congr 1
        field_simp
      have hY' : len Y • unit Y = Y := by
        rw [PoleDegree.unit, smul_smul, mul_inv_cancel₀ (len_pos hY0).ne', one_smul]
      show F.exit (F.sourcePoint κ (unit _)) = q
      rw [hu', ← he]
      conv_rhs => rw [← hY']
      exact ((exit_smul hκ (len_unit hY0).le (len_pos hY0) hY1.le).2 (by
        have := hcross _ (ball_subset_closedBall hη)
        simpa only [hP, hu'] using this)).symm
  have hDl : D ⊆ F.level ∩ V := by
    rintro _ ⟨η, hη, rfl⟩
    exact ⟨F.exit_mem_level (hcross η hη),
      (hsmall η ((mem_closedBall_zero_iff.1 hη).trans_lt haa)).2⟩
  have hD : IsCompact D := (isCompact_closedBall _ _).image_of_continuousOn hψc
  have hinv : ContinuousOn (invFunOn ψ (closedBall 0 a)) D := by
    refine continuousOn_iff_isClosed.2 fun A hA => ⟨ψ '' (A ∩ closedBall 0 a),
      (((isCompact_closedBall _ _).inter_left hA).image_of_continuousOn
        (hψc.mono inter_subset_right)).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hp, η, hη, rfl⟩
      rw [mem_preimage, hinj.leftInvOn_invFunOn hη] at hp
      exact ⟨⟨η, ⟨hp, hη⟩, rfl⟩, η, hη, rfl⟩
    · rintro ⟨⟨η, ⟨hA', hη⟩, rfl⟩, hp⟩
      exact ⟨by rwa [mem_preimage, hinj.leftInvOn_invFunOn hη], hp⟩
  refine ⟨O, D, ⟨0, mem_ball_self hapos, by simp only [hψ, hP0, hκz]⟩,
    image_mono ball_subset_closedBall, hDl, hD, hopen, ?_,
    ?_, fun f hf hf0 => ?_, fun q W hW hWc hq hq0 hq1 => ?_⟩
  · rw [hDO]
    exact (isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 a).image ψ
      (hψc.mono sphere_subset_closedBall)
  · rw [hDO]
    exact (NormedSpace.sphere_nonempty.2 hapos.le).image ψ
  · obtain ⟨l, hl, hle⟩ := CircleLog.exists_continuousOn_log_closedBall (fun η => f (ψ (a • η)))
      (hf.comp (hψc.comp (continuous_const_smul a).continuousOn fun η hη => by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hapos.le]
          exact mul_le_of_le_one_right hapos.le (mem_closedBall_zero_iff.1 hη))
        fun η hη => ⟨a • η, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hapos.le]
          exact mul_le_of_le_one_right hapos.le (mem_closedBall_zero_iff.1 hη), rfl⟩)
      fun η hη => hf0 _ ⟨a • η, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hapos.le]
        exact mul_le_of_le_one_right hapos.le (mem_closedBall_zero_iff.1 hη), rfl⟩
    refine ⟨fun p => l (a⁻¹ • invFunOn ψ (closedBall 0 a) p),
      hl.comp_continuousOn ((continuous_const_smul a⁻¹).comp_continuousOn hinv), ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    simp only [hinj.leftInvOn_invFunOn hη]
    rw [hle _ (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hapos.le]
      rw [inv_mul_le_iff₀ hapos, mul_one]
      exact mem_closedBall_zero_iff.1 hη), smul_smul, mul_inv_cancel₀ hapos.ne', one_smul]
  · -- the rest of the sphere
    set h := F.carriedFun q
    set C' : Set (ℝ × ℂ) := {Y | len Y = 1 ∧ ¬(0 < Y.1 ∧ ‖Y.2‖ < a * Y.1)}
    have hexit : ∀ Y ∈ C', F.sourcePoint κ Y ∈ F.crossing →
        F.exit (F.sourcePoint κ Y) ∈ F.level \ O := fun Y hY hYc =>
      ⟨F.exit_mem_level hYc, fun ⟨η, hη, e⟩ => hY.2 (by
        obtain ⟨c, hc, hcY⟩ := exists_smul_of_exit hκ hY.1.le (len_unit (hne1 η)).le hYc
          (hcross η (ball_subset_closedBall hη)) e.symm
        have hp := len_pos (hne1 η)
        have := mem_ball_zero_iff.1 hη
        rw [hcY]
        simp [PoleDegree.unit, abs_of_pos hp, abs_of_pos hc]
        refine ⟨mul_pos hc (inv_pos.2 hp), ?_⟩
        field_simp
        linarith)⟩
    have hhc : ContinuousOn (fun Y => h (F.sourcePoint κ Y)) C' := fun Y hY => by
      have hPS : ∀ p ∈ F.sourcePoint κ '' C', p ∈ F.crossing → F.exit p ∈ F.level \ O := by
        rintro _ ⟨Y', hY', rfl⟩
        exact hexit Y' hY'
      have hsub : F.sourcePoint κ '' C' ⊆ F.below := by
        rintro _ ⟨Y', hY', rfl⟩
        exact (sourcePoint_spec hκ hY'.1.le).2.1
      refine (F.continuousWithinAt_carriedFun hq hW hWc hq1 hsub hPS ⟨Y, hY, rfl⟩ fun e => ?_).comp
        (continuousAt_sourcePoint hκ hY.1.le).continuousWithinAt (mapsTo_image _ _)
      have := hY.1
      simp [(sourcePoint_spec hκ hY.1.le).2.2 e, len] at this
    have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, unit (planePoint (Q • ζ)) ∈ C' := fun ζ hζ => by
      refine ⟨len_unit (planePoint_ne_zero _), fun ⟨h1, h2⟩ => ?_⟩
      have hk : 0 < (len (planePoint (Q • ζ)))⁻¹ := inv_pos.2 (len_pos (planePoint_ne_zero _))
      simp only [PoleDegree.unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg hk.le] at h1 h2
      have h1' : 0 < (planePoint (Q • ζ)).1 := pos_of_mul_pos_right h1 hk.le
      have h2' : ‖(planePoint (Q • ζ)).2‖ < a * (planePoint (Q • ζ)).1 :=
        lt_of_mul_lt_mul_left (h2.trans_eq (mul_left_comm _ _ _)) hk.le
      simp [planePoint, Complex.normSq_eq_norm_sq, abs_of_pos (show (0 : ℝ) < Q by linarith)]
        at h1' h2'
      rw [ha, div_mul_eq_mul_div, lt_div_iff₀ hQd] at h2'
      have hζ1 := mem_closedBall_zero_iff.1 hζ
      have hx : Q * ‖ζ‖ ≤ Q := mul_le_of_le_one_right (by linarith) hζ1
      nlinarith [mul_nonpos_iff.2 (Or.inr ⟨sub_nonpos.2 hx,
        (by positivity : (0 : ℝ) ≤ Q * (Q * ‖ζ‖) + 1)⟩)]
    obtain ⟨l, hl, hle⟩ := CircleLog.exists_continuousOn_log_closedBall
      (fun ζ => h (F.sourcePoint κ (unit (planePoint (Q • ζ)))))
      (hhc.comp (continuousOn_unit.comp
        (continuous_planePoint.comp (continuous_const_smul Q)).continuousOn
        fun ζ _ => planePoint_ne_zero _) hmem)
      fun ζ hζ => F.carriedFun_ne_zero hq0 (hexit _ (hmem ζ hζ))
    -- on the rim of the cap
    have hden : ∀ η ∈ sphere (0 : ℂ) a, len ((1 : ℝ), η) = (Q ^ 2 + 1) / (Q ^ 2 - 1) :=
      fun η hη => by
        rw [len]
        show √((1 : ℝ) ^ 2 + ‖η‖ ^ 2) = _
        rw [mem_sphere_zero_iff_norm.1 hη, show (1 : ℝ) ^ 2 + a ^ 2 =
          ((Q ^ 2 + 1) / (Q ^ 2 - 1)) ^ 2 by rw [ha]; field_simp; ring,
          Real.sqrt_sq (div_pos (by positivity) hQd).le]
    set ζ₀ : ℂ → ℂ := fun η => Q⁻¹ • toPlane ((1 : ℝ), η)
    have hplane : ∀ η ∈ sphere (0 : ℂ) a, ζ₀ η ∈ closedBall (0 : ℂ) 1 ∧
        unit (planePoint (Q • ζ₀ η)) = unit ((1 : ℝ), η) := fun η hη => by
      have hd : len ((1 : ℝ), η) - 1 = 2 / (Q ^ 2 - 1) := by
        rw [hden η hη]; field_simp; ring
      have hη0 : η ≠ 0 := fun h => by simp [h, hapos.ne] at hη
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith),
          toPlane, norm_div, Complex.norm_real, mem_sphere_zero_iff_norm.1 hη]
        show Q⁻¹ * (a / ‖len ((1 : ℝ), η) - 1‖) ≤ 1
        rw [hd, Real.norm_of_nonneg (div_pos two_pos hQd).le, ha]
        field_simp
        exact le_rfl
      · rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
        have hY : ((1 : ℝ), η).2 ≠ 0 ∨ ((1 : ℝ), η).1 < 0 := Or.inl hη0
        conv_rhs => rw [← smul_planePoint hY]
        rw [PoleDegree.unit, PoleDegree.unit, len_smul_pos (planeScale_pos hY).le, smul_smul]
        congr 1
        have := (planeScale_pos hY).ne'
        field_simp
    have hζc : ContinuousOn ζ₀ (sphere 0 a) := by
      refine (continuous_const_smul Q⁻¹).comp_continuousOn ?_
      refine ContinuousOn.div continuousOn_id ?_ fun η hη => ?_
      · exact Continuous.continuousOn (Complex.continuous_ofReal.comp
          ((continuous_len.comp (by fun_prop)).sub continuous_const))
      · simp only [ne_eq, Complex.ofReal_eq_zero]
        rw [show len ((1 : ℝ), η) - ((1 : ℝ), η).1 = 2 / (Q ^ 2 - 1) by
          simp only []; rw [hden η hη]; field_simp; ring]
        exact (div_pos two_pos hQd).ne'
    obtain ⟨b, hb, hbe⟩ := exists_continuous_eqOn (isClosed_sphere (x := (0 : ℂ)) (ε := a))
      (hl.comp_continuousOn hζc)
    classical
    let q' : M → ℂ := fun p => if p ∈ O then Complex.exp (b (invFunOn ψ (closedBall 0 a) p)) else q
      p
    have hrim : ∀ p ∈ D \ O, Complex.exp (b (invFunOn ψ (closedBall 0 a) p)) = q p := by
      rw [hDO]
      rintro _ ⟨η, hη, rfl⟩
      rw [hinj.leftInvOn_invFunOn (sphere_subset_closedBall hη), hbe hη]
      show Complex.exp (l (ζ₀ η)) = _
      rw [hle _ (hplane η hη).1, (hplane η hη).2]
      exact if_pos (hcross η (sphere_subset_closedBall hη))
    obtain ⟨U, hU, hUO⟩ := hopen
    have hcl : IsClosed (F.level \ O) := by
      rw [hUO, show F.level \ (U ∩ F.level) = F.level \ U by ext p; simp]
      exact F.isClosed_level.sdiff hU
    have hOl : O ⊆ F.level := hUO ▸ inter_subset_right
    have hq' : ContinuousOn q' F.level := by
      rw [show F.level = D ∪ F.level \ O from Subset.antisymm
        (fun p hp => (em (p ∈ O)).elim (fun h => Or.inl (image_mono ball_subset_closedBall h))
          fun h => Or.inr ⟨hp, h⟩) (union_subset (fun p hp => (hDl hp).1) sdiff_subset)]
      refine ContinuousOn.union_of_isClosed ?_ (hq.congr fun p hp => if_neg hp.2) hD.isClosed hcl
      refine ((Complex.continuous_exp.comp hb).comp_continuousOn hinv).congr fun p hp => ?_
      by_cases hpO : p ∈ O
      · exact if_pos hpO
      · exact (if_neg hpO).trans (hrim p ⟨hp, hpO⟩).symm
    have hq'0 : ∀ p ∈ F.level, q' p ≠ 0 := fun p hp => by
      show (if p ∈ O then _ else _) ≠ _
      split_ifs with h
      exacts [Complex.exp_ne_zero _, hq0 p ⟨hp, h⟩]
    -- near the circles
    have hOc : ∀ i, ∀ p ∈ F.circle i, p ∉ D := by
      rintro i _ hp ⟨η, hη, rfl⟩
      have hlim0 : Tendsto (fun t => F.Θ t (ψ η)) atBot (𝓝 F.a₀) := by
        have h0 : Tendsto (fun t => F.Θ t (P η)) atBot (𝓝 F.a₀) := by
          obtain ⟨ρ, hρ, hκ'⟩ := hκ
          have hb := (hκ' _ (len_unit (hne1 η)).le).1
          have h2 : Tendsto (fun t => F.e₀.symm (Real.exp t • κ (unit ((1 : ℝ), η)))) atBot
              (𝓝 F.a₀) := by
            have h3 : Tendsto (fun t => Real.exp t • κ (unit ((1 : ℝ), η))) atBot (𝓝 0) := by
              simpa using Real.tendsto_exp_atBot.smul_const (κ (unit ((1 : ℝ), η)))
            have h4 := (F.e₀.continuousAt_symm
              (hρ (mem_ball_self (pos_of_mem_ball hb)))).tendsto.comp h3
            rwa [← F.e₀_a₀, F.e₀.left_inv F.mem_e₀] at h4
          exact h2.congr' ((eventually_le_atBot 0).mono fun t ht =>
            (F.flow_mem_ball₀ hρ hb ht).symm)
        refine (h0.comp (tendsto_atBot_add_const_right atBot (F.time (P η)) tendsto_id)).congr
          fun t => ?_
        show F.Θ (t + F.time (P η)) (P η) = F.Θ t (F.exit (P η))
        rw [F.flow_add]
        rfl
      exact F.a₀_ne i (tendsto_nhds_unique hp.2 hlim0)
    obtain ⟨A, hA, hA0, hAq⟩ := exists_extension hκ hq' hq'0 (hW.sdiff hD.isClosed)
      (fun i p hp => ⟨hWc i hp, hOc i p hp⟩) fun p hp => by
        have hpO : p ∉ O := fun h => hp.2.2 (image_mono ball_subset_closedBall h)
        rw [show q' p = q p from if_neg hpO]
        exact hq1 p ⟨⟨hp.1, hpO⟩, hp.2.1⟩
    exact ⟨A, hA, hA0, fun p hp => (hAq p hp.1).trans (if_neg hp.2)⟩

end LowerFlow

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
