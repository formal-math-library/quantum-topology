/-
Unique continuation of trajectories, and their parallel sections.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Isolation
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Continuation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.NoParallel

/-!
# Unique continuation of trajectories

## Main results

* `FurtherProofs.InstantonKnot.carries_gaugeTurn_iff`: the Cayley transforms along a section
  preserve a connection exactly if the section is parallel.
* `FurtherProofs.InstantonKnot.IsGradientPath.covDeriv_eq_zero`: sections parallel at one time are
  parallel at all times.
* `FurtherProofs.InstantonKnot.eq_of_isFlowLine_of_eq`: two trajectories that agree at one time
  are equal.
* `FurtherProofs.InstantonKnot.hasNoParallel_of_isFlowLine`: trajectories from connections without
  parallel sections have none at any time.
-/

open Filter Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open scoped Manifold ContDiff Topology Ring

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}

/-- **Parallel sections and automorphisms.**  The Cayley transforms along a section preserve a
connection exactly if the section is parallel. -/
theorem carries_gaugeTurn_iff {B : FrameOneForm A} {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    {s : ℝ} (hs : s ≠ 0) : Carries (gaugeTurn γ s) B B ↔
      ∀ i, ∀ x ∈ A.domain i, ∀ μ, covDeriv B γ i x μ = 0 := by
  refine forall₂_congr fun i x => forall_congr' fun hx => forall_congr' fun μ => ?_
  have hnx := (A.isOpen_domain i).mem_nhds hx
  set τ := gaugeTurn γ s i with hτ
  set a : Coord 3 → End3 := fun y => (s / 2) • γ i y with ha
  have hu : ∀ y, IsUnit (1 - a y) := fun y => isUnit_one_sub (star_half_smul (hγ.2.2.1 i y) s)
  have hmul : ∀ y, τ y * (1 - a y) = 1 + a y := fun y => by
    rw [hτ, gaugeTurn, cayleyTurn_eq_mul (hγ.2.2.1 i y), mul_assoc,
      Ring.inverse_mul_cancel _ (hu y), mul_one]
  have dγ : DifferentiableAt ℝ (γ i) x := ((hγ.1 i).contDiffAt hnx).differentiableAt (by simp)
  have dτ : DifferentiableAt ℝ τ x :=
    (((isBundleIso_gaugeTurn hγ s).1 i).contDiffAt hnx).differentiableAt (by simp)
  have da : DifferentiableAt ℝ a x := dγ.fun_const_smul _
  -- the derivative of the transform
  have h1 : pderiv μ τ x * (1 - a x) = (1 + τ x) * pderiv μ a x := by
    have h := pderiv_mul dτ (da.const_sub 1) μ
    have e1 : pderiv μ (fun y => 1 - a y) x = -pderiv μ a x := by
      simp [pderiv, fderiv_const_sub]
    have e2 : pderiv μ (fun y => 1 + a y) x = pderiv μ a x := by
      simp [pderiv, fderiv_const_add]
    rw [funext hmul, e1, e2] at h
    rw [eq_sub_of_add_eq' h.symm]
    noncomm_ring
  have h2 : (τ x * B i x μ - B i x μ * τ x) * (1 - a x) =
      (1 + τ x) * (a x * B i x μ - B i x μ * a x) := by
    have e : τ x * a x = τ x - 1 - a x := by
      rw [sub_sub, ← hmul x, mul_sub, mul_one]
      abel
    calc _ = τ x * B i x μ - τ x * B i x μ * a x - B i x μ * (τ x * (1 - a x)) := by noncomm_ring
      _ = τ x * B i x μ - τ x * B i x μ * a x - B i x μ * (1 + a x) := by rw [hmul]
      _ = a x * B i x μ - B i x μ * a x + (τ x - 1 - a x) * B i x μ - τ x * B i x μ * a x := by
        noncomm_ring
      _ = _ := by rw [← e]; noncomm_ring
  have h3 : ∀ c, (1 + τ x) * c = 0 ↔ c = 0 := fun c => by
    have e : 1 + τ x = (2 : ℝ) • (1 - a x)⁻¹ʳ := by
      refine (hu x).mul_right_cancel ?_
      rw [smul_mul_assoc, Ring.inverse_mul_cancel _ (hu x), add_mul, hmul, one_mul, two_smul]
      abel
    rw [e, smul_mul_assoc, smul_eq_zero_iff_right two_ne_zero]
    exact ((isUnit_ringInverse.2 (hu x)).mul_right_eq_zero)
  have h4 : pderiv μ a x - (a x * B i x μ - B i x μ * a x) = (s / 2) • covDeriv B γ i x μ := by
    rw [covDeriv, ha]
    simp only [pderiv]
    rw [fderiv_fun_const_smul dγ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_apply]
    abel
  rw [← smul_eq_zero_iff_right (div_ne_zero hs two_ne_zero), ← h4, ← h3, mul_sub, ← h1, ← h2,
    ← sub_mul, (hu x).mul_left_eq_zero, sub_eq_zero]
  constructor <;> intro h
  · rw [h]
    abel
  · rw [h]
    abel

variable {U w : Set M} {π : Perturbation A U w} {L : SpinLift P (U \ (∅ ∪ w))}

section

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- Isomorphisms that lift carry paths along the gradient to such paths. -/
theorem IsGradientPath.carried {Q : BifoldBundle A} {L' : SpinLift Q (U \ (∅ ∪ w))}
    {B : ℝ → FrameOneForm A} (h : IsGradientPath g π L B) {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) (hL : L.IsCompatible L' (U \ (∅ ∪ w)) τ) :
    IsGradientPath g π L' fun t => carriedForm τ (B t) := by
  have hc := fun t => isConnection_carriedForm hτ (h.isConnection t)
  have hB : ∀ t, ∀ i, ∀ x ∈ A.domain i, ∀ μ, carriedForm τ (B t) i x μ =
    (τ i x * B t i x μ - pderiv μ (τ i) x) * star (τ i x) := fun t i x hx μ => if_pos hx
  refine ⟨hc, fun i μ => ?_, fun t i μ x hx => ?_⟩
  · have hτs : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => τ i p.2) (univ ×ˢ A.domain i) :=
      (hτ.1 i).comp contDiffOn_snd fun p hp => hp.2
    have hd : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => pderiv μ (τ i) p.2) (univ ×ˢ A.domain i) :=
      (((hτ.1 i).fderiv_of_isOpen (A.isOpen_domain i) (m := ∞) le_rfl).clm_apply
        contDiffOn_const).comp contDiffOn_snd fun p hp => hp.2
    exact (((hτs.mul (h.contDiffOn i μ)).sub hd).mul
      ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hτs)).congr fun p hp => hB _ i _ hp.2 μ
  · have hF : ∀ μ ν, curvature (carriedForm τ (B t)) i x μ ν =
        τ i x * curvature (B t) i x μ ν * star (τ i x) := fun μ ν => by
      rw [← curvature_mul_of_carries hτ.1 (h.isConnection t).1 (hc t).1 (carries_carriedForm hτ) hx,
        mul_assoc, mul_star_of_isRotation (hτ.2.1 i x hx), mul_one]
    have hB' := (hasDerivAt_path (h.contDiffOn i μ) hx (t := t)).differentiableAt.hasDerivAt
    have hd := ((hB'.const_mul (τ i x)).sub_const (pderiv μ (τ i) x)).mul_const (star (τ i x))
    simp only [hB _ i x hx]
    rw [hd.deriv]
    show _ + (starTwo g (curvature (carriedForm τ (B t))) i x μ +
      π.gradient g L' (carriedForm τ (B t)) i x μ) = 0
    rw [starTwo_conj g hF μ, gradient_eq_conjForm π g hτ (carries_carriedForm hτ) (h.isConnection t)
      (hc t) hL, conjForm, ← add_mul, ← mul_add, ← add_mul, ← mul_add]
    rw [show _ + (_ + _) = (0 : End3) from h.deriv_add t i μ x hx, mul_zero, zero_mul]

variable [CompactSpace M]

/-- **A section parallel at one time is parallel at all times** along the gradient. -/
theorem IsGradientPath.covDeriv_eq_zero (hA : A.IsOriented) {B : ℝ → FrameOneForm A}
    (h : IsGradientPath g π L B) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) {t₀ : ℝ}
    (h0 : ∀ i, ∀ x ∈ A.domain i, ∀ μ, covDeriv (B t₀) γ i x μ = 0) (t : ℝ) :
    ∀ i, ∀ x ∈ A.domain i, ∀ μ, covDeriv (B t) γ i x μ = 0 := by
  obtain ⟨s, hs⟩ := exists_finite_patches A
  obtain ⟨r, hr, hr0⟩ := ((eventually_norm_gaugeTurn_sub_one_lt (fun p _ => hs p) hγ
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0))).and
      self_mem_nhdsWithin).exists
  have hτ := isBundleIso_gaugeTurn hγ r
  have e := (h.carried hτ (isCompatible_of_near_one hτ hr L _)).eq_of_eq hA h (t₀ := t₀)
    (eq_carriedForm_of_carries hτ.2.1 (h.isConnection t₀).2.1
      ((carries_gaugeTurn_iff hγ hr0).2 h0)).symm
  have ht := carries_carriedForm (B := B t) hτ
  rw [congrFun e t] at ht
  exact (carries_gaugeTurn_iff hγ hr0).1 ht

end

/-- A trajectory is a path along the gradient. -/
theorem isGradientPath_of_isFlowLine {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (h : IsFlowLine g π L α β B) : IsGradientPath g π L B :=
  ⟨h.1, h.2.1, h.2.2.1⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Two trajectories that agree at one time are equal.** -/
theorem eq_of_isFlowLine_of_eq (hA : A.IsOriented) {α β α' β' : FrameOneForm A}
    {B B' : ℝ → FrameOneForm A} (h : IsFlowLine g π L α β B) (h' : IsFlowLine g π L α' β' B')
    {t₀ : ℝ} (h0 : B t₀ = B' t₀) : B = B' :=
  (isGradientPath_of_isFlowLine h).eq_of_eq hA (isGradientPath_of_isFlowLine h') h0

/-- **Trajectories from connections without parallel sections have none at any time.** -/
theorem hasNoParallel_of_isFlowLine (hA : A.IsOriented) {α β : FrameOneForm A}
    {B : ℝ → FrameOneForm A} (h : IsFlowLine g π L α β B) (hα : HasNoParallel P α) (t : ℝ) :
    HasNoParallel P (B t) := by
  refine fun γ hγ h0 => hα γ hγ fun i x hx μ => ?_
  have hB := (isGradientPath_of_isFlowLine h).covDeriv_eq_zero hA hγ h0
  have hlim := tendsto_of_isExpSmall h.2.2.2.1 (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hx μ
  have e : ∀ s, covDeriv α γ i x μ =
      γ i x * (B s - α) i x μ - (B s - α) i x μ * γ i x := fun s => by
    rw [← sub_eq_zero, ← hB s i x hx μ]
    simp only [covDeriv, Pi.sub_apply, mul_sub, sub_mul]
    abel
  have h1 := (hlim.const_mul (γ i x)).sub (hlim.mul_const (γ i x))
  rw [mul_zero, zero_mul, sub_zero] at h1
  exact tendsto_nhds_unique (tendsto_const_nhds.congr e) h1

end FurtherProofs.InstantonKnot
