/-
Paths which converge exponentially, and the terms along them.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Paths

/-!
# The rate of convergence

A converging path whose velocity decays exponentially converges exponentially in every order.  The
operators along it then tend exponentially to those at the ends, as bounded operators.

## Main definition

* `FurtherProofs.MonopoleKnot.IsExponentialPath hT x y p`: paths with exponentially small
  velocity.

## Main results

* `FurtherProofs.MonopoleKnot.IsExponentialPath.exists_norm_sub_le`: the rate of convergence.
* `FurtherProofs.MonopoleKnot.IsExponentialPath.exists_isOrderZero`: the operators along the path.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- The paths of a weighted space decay exponentially in every order. -/
theorem exists_norm_embed_le_exp {δ : ℝ} (hδ : 0 < δ) {w : ℝ → S}
    (hw : w ∈ InstantonKnot.weightedPaths hT (-δ) δ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖hT.embed n (w t)‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨C, hC⟩ := (hw n 0).exists_bound
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C * Real.exp δ, by positivity, fun t => ?_⟩
  have h1 : δ * |t| - δ ≤ weightExponent (-δ) δ t := by
    rcases le_total 0 t with ht | ht
    · have h2 := (abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -δ) (b := δ) ht)).1
      rw [abs_of_pos hδ] at h2
      rw [abs_of_nonneg ht]
      linarith
    · have h2 := (abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := δ) ht)).1
      rw [abs_neg, abs_of_pos hδ] at h2
      rw [abs_of_nonpos ht]
      linarith
  have h2 := hC t
  rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  have h3 : Real.exp (δ * |t| - δ) * ‖hT.embed n (w t)‖ ≤ C :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) (norm_nonneg _)).trans h2
  rw [show -δ * |t| = -(δ * |t| - δ) - δ by ring, Real.exp_sub, Real.exp_neg, mul_assoc,
    ← mul_div_assoc, mul_comm (Real.exp δ), mul_div_assoc, div_self (Real.exp_pos δ).ne', mul_one,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h3

/-- A converging path whose velocity is exponentially small converges with the same rate. -/
theorem norm_sub_le_exp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f f' : ℝ → X}
    {C δ : ℝ} (hδ : 0 < δ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, 0 ≤ t → ‖f' t‖ ≤ C * Real.exp (-δ * t)) {y : X} (hy : Tendsto f atTop (𝓝 y)) {t : ℝ}
    (ht : 0 ≤ t) : ‖f t - y‖ ≤ C / δ * Real.exp (-δ * t) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0 le_rfl)
  set B : ℝ → ℝ := fun s => C / δ * (Real.exp (-δ * t) - Real.exp (-δ * s)) with hB
  have hB' : ∀ s, HasDerivAt B (C * Real.exp (-δ * s)) s := fun s => by
    have h1 := ((((hasDerivAt_id s).const_mul (-δ)).exp).const_sub (Real.exp (-δ * t))).const_mul
      (C / δ)
    refine h1.congr_deriv ?_
    simp only [id, mul_one]
    field_simp
  have h1 : ∀ s, t ≤ s → ‖f s - f t‖ ≤ C / δ * Real.exp (-δ * t) := fun s hs => by
    refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun r => f r - f t)
      (fun r _ => ((hf r).sub_const _).continuousAt.continuousWithinAt)
      (fun r _ => ((hf r).sub_const _).hasDerivWithinAt) (by simp [hB]) hB'
      (fun r hr => hb r (ht.trans hr.1)) (right_mem_Icc.2 hs)).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)
  rw [norm_sub_rev]
  refine le_of_tendsto ((hy.sub_const (f t)).norm) ?_
  filter_upwards [eventually_ge_atTop t] with s hs using h1 s hs

/-- On a compact set a smooth map is Lipschitz towards each point. -/
theorem exists_norm_sub_le_of_isCompact {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {L : Set X} (hL : IsCompact L) {Λ : X → Z}
    (hΛ : ContDiff ℝ ∞ Λ) (y : X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ L, ‖Λ x - Λ y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨A, hA, h1⟩ := ((hΛ.differentiable (by simp) y).hasFDerivAt.isBigO_sub).exists_pos
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 h1.bound
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn (f := fun x => Λ x - Λ y)
    (hΛ.continuous.sub continuous_const).continuousOn
  refine ⟨A + |M| / ε, by positivity, fun x hx => ?_⟩
  rw [add_mul]
  rcases lt_or_ge (dist x y) ε with h | h
  · exact (hε' h).trans (le_add_of_nonneg_right (by positivity))
  · rw [dist_eq_norm] at h
    refine ((hM x hx).trans (le_abs_self M)).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg M)

/-- A converging path whose velocity decays exponentially in every order. -/
structure IsExponentialPath (hT : SolvableOperator T) (x y : S) (p : ℝ → S) : Prop
    extends IsConvergingPath hT x y p where
  exists_velocity : ∃ δ > 0, ∃ w ∈ InstantonKnot.weightedPaths hT (-δ) δ, ∀ n t,
    HasDerivAt (fun s => hT.embed n (p s)) (hT.embed n (w t)) t

namespace IsExponentialPath

variable {x y : S} {p : ℝ → S} (h : IsExponentialPath hT x y p)

include h

/-- **The rate of convergence** in every order. -/
theorem exists_norm_sub_le : ∃ δ > 0, ∀ n, ∃ C : ℝ, 0 ≤ C ∧
    (∀ t ≤ 0, ‖hT.embed n (p t) - hT.embed n x‖ ≤ C * Real.exp (-δ * |t|)) ∧
      ∀ t ≥ 0, ‖hT.embed n (p t) - hT.embed n y‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, w, hw, hd⟩ := h.exists_velocity
  refine ⟨δ, hδ, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_embed_le_exp hδ hw n
  refine ⟨C / δ, by positivity, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := norm_sub_le_exp (f := fun t => hT.embed n (p (-t))) hδ (fun t =>
      (hd n (-t)).scomp t (hasDerivAt_neg t)) (fun t ht => by
        have h2 := hC (-t)
        rw [abs_neg, abs_of_nonneg ht] at h2
        simpa using h2) ((h.tendsto_atBot n).comp tendsto_neg_atTop_atBot) (neg_nonneg.2 ht)
    rwa [neg_neg, ← abs_of_nonpos ht] at h1
  · have h1 := norm_sub_le_exp hδ (hd n) (fun t ht => by
      have h2 := hC t
      rwa [abs_of_nonneg ht] at h2) (h.tendsto_atTop n) ht
    rw [abs_of_nonneg ht]
    exact h1

variable {K : S → End ℝ S} (hK : IsSmoothTerm hT K)

include hK in
/-- **The operators along the path** have order zero and tend exponentially to those at the ends. -/
theorem exists_isOrderZero : ∃ B : ℝ →ᵇ (Completion S →L[ℝ] Completion S),
    InstantonKnot.IsOrderZero hT (fun t => K (p t)) B ∧ ∃ κ > 0, ∃ C : ℝ,
      (∀ t ≤ 0, ‖B t - (hK.isBoundedTerm x).extension‖ ≤ C * Real.exp (-κ * |t|)) ∧
        ∀ t ≥ 0, ‖B t - (hK.isBoundedTerm y).extension‖ ≤ C * Real.exp (-κ * |t|) := by
  obtain ⟨B, hB, hBt⟩ := hK.exists_isOrderZero h.isBddFieldPath h.exists_isCompact
  obtain ⟨Λ, hΛc, hΛ⟩ := hK.exists_lift 2 le_rfl
  obtain ⟨L, hL, hLp⟩ := h.exists_isCompact 2
  obtain ⟨κ, hκ, hr⟩ := h.exists_norm_sub_le
  obtain ⟨C, hC, hCx, hCy⟩ := hr 2
  obtain ⟨A, hA0, hA⟩ := exists_norm_sub_le_of_isCompact hL hΛc (hT.embed 2 x)
  obtain ⟨A', hA0', hA'⟩ := exists_norm_sub_le_of_isCompact hL hΛc (hT.embed 2 y)
  refine ⟨B, hB, κ, hκ, (A + A') * C, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hBt, add_mul, add_mul]
    refine ((hK.norm_extension_sub_le hΛ _ _).trans ((hA _ (hLp t)).trans
      ((mul_le_mul_of_nonneg_left (hCx t ht) hA0).trans_eq (mul_assoc _ _ _).symm))).trans
        (le_add_of_nonneg_right (by positivity))
  · rw [hBt, add_mul, add_mul]
    refine ((hK.norm_extension_sub_le hΛ _ _).trans ((hA' _ (hLp t)).trans
      ((mul_le_mul_of_nonneg_left (hCy t ht) hA0').trans_eq (mul_assoc _ _ _).symm))).trans
        (le_add_of_nonneg_left (by positivity))

end IsExponentialPath

end FurtherProofs.MonopoleKnot
