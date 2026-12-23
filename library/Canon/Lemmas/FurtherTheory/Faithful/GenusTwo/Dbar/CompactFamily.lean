/-
Smooth families of functions on a compact set as smooth maps to a Banach space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Families of functions on a compact set

A function of a parameter and a point which is jointly smooth near a compact set of points gives a
smooth map from the parameters to the continuous functions on the compact set.

## Main results

* `FurtherTheory.Faithful.contDiffAt_onCompact`
-/

open Filter Topology Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

universe u

/-- A function as a continuous function on the set `K`, or zero if it is not continuous there. -/
def onCompact {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] [Zero F] (K : Set X)
    (f : X → F) : C(K, F) :=
  ContinuousMap.mkD (K.domRestrict f) 0

/-- A function continuous on `K` is its own restriction. -/
theorem onCompact_apply {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] [Zero F]
    {K : Set X} {f : X → F} (hf : ContinuousOn f K) (x : K) : onCompact K f x = f x :=
  ContinuousMap.mkD_apply_of_continuousOn hf

/-- Functions equal on `K` have the same restriction. -/
theorem onCompact_congr {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] [Zero F] {K : Set X}
    {f g : X → F} (h : EqOn f g K) : onCompact K f = onCompact K g := by
  rw [onCompact, onCompact, domRestrict_eq_domRestrict_iff.2 h]

section Flip

variable {𝕜 K A F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous function with values in the operators is an operator to the continuous
functions. -/
def flipOperator : C(K, A →L[𝕜] F) →L[𝕜] A →L[𝕜] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun (φ : C(K, A →L[𝕜] F)) (a : A) =>
        (⟨fun x => φ x a, by fun_prop⟩ : C(K, F)))
      (fun φ ψ a => by ext; simp) (fun c φ a => by ext; simp) (fun φ a b => by ext; simp)
      (fun c φ a => by ext; simp))
    1 fun φ a => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      rw [one_mul]
      exact ((φ x).le_opNorm a).trans (mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm x)
        (norm_nonneg a))

/-- The value of the operator. -/
@[simp] theorem flipOperator_apply (φ : C(K, A →L[𝕜] F)) (a : A) (x : K) :
    flipOperator φ a x = φ x a :=
  rfl

/-- For values in a finite dimensional space the operator is compact. -/
theorem isCompactOperator_flipOperator [ProperSpace F] (φ : C(K, A →L[𝕜] F)) :
    IsCompactOperator (flipOperator φ) := by
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 one_pos, ?_⟩
  let e := (ContinuousMap.isometryEquivBoundedOfCompact K F).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖φ‖)
    (isCompact_closedBall 0 ‖φ‖) _ ?_ fun x₀ => ?_
  · rintro f x ⟨-, ⟨a, ha, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at ha ⊢
    exact ((φ x).le_opNorm a).trans ((mul_le_mul (φ.norm_coe_le_norm x) ha (norm_nonneg _)
      (norm_nonneg _)).trans (mul_one _).le)
  · rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(φ.continuous.tendsto x₀).eventually (Metric.ball_mem_nhds _ hε)] with x hx f
    obtain ⟨f, -, ⟨a, ha, rfl⟩, rfl⟩ := f
    rw [mem_closedBall_zero_iff] at ha
    show dist (φ x₀ a) (φ x a) < ε
    rw [dist_eq_norm, ← sub_apply]
    refine ((φ x₀ - φ x).le_opNorm a).trans_lt ?_
    calc ‖φ x₀ - φ x‖ * ‖a‖ ≤ ‖φ x₀ - φ x‖ * 1 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ < ε := by rw [mul_one, ← dist_eq_norm, dist_comm]; exact hx

end Flip

variable {E X F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set X} [CompactSpace K] {q₀ : E}

omit [NormedSpace ℝ E] [NormedSpace ℝ X] [NormedSpace ℝ F] in
/-- A family continuous near a compact set depends continuously on the parameter. -/
theorem continuousAt_onCompact {f : E → X → F}
    (hf : ∀ x ∈ K, ∀ᶠ p in 𝓝 (q₀, x), ContinuousAt (Function.uncurry f) p) :
    ContinuousAt (fun q => onCompact K (f q)) q₀ := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  have hc : ∀ᶠ q in 𝓝 q₀, ContinuousOn (f q) K := by
    filter_upwards [hK.eventually_forall_of_forall_eventually
      (P := fun q x => ContinuousAt (Function.uncurry f) (q, x)) hf] with q hq x hx
    exact ((hq x hx).comp (f := fun x => (q, x)) (by fun_prop)).continuousWithinAt
  rw [ContinuousAt, ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  have h : ∀ x ∈ K, ∀ᶠ p : E × X in 𝓝 (q₀, x), dist (f q₀ p.2) (f p.1 p.2) < ε := by
    intro x hx
    have hx' := (hf x hx).self_of_nhds
    have h1 : Tendsto (fun p : E × X => f p.1 p.2) (𝓝 (q₀, x)) (𝓝 (f q₀ x)) := hx'
    have h2 : Tendsto (fun p : E × X => f q₀ p.2) (𝓝 (q₀, x)) (𝓝 (f q₀ x)) := by
      have : Tendsto (fun p : E × X => (q₀, p.2)) (𝓝 (q₀, x)) (𝓝 (q₀, x)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      exact h1.comp this
    have := h2.dist h1
    rw [dist_self] at this
    exact this.eventually (gt_mem_nhds hε)
  filter_upwards [hc, hK.eventually_forall_of_forall_eventually
    (P := fun q x => dist (f q₀ x) (f q x) < ε) h] with q hq hq' x
  rw [onCompact_apply hc.self_of_nhds, onCompact_apply hq]
  exact hq' x x.2

omit [CompactSpace K] in
/-- The members of a family smooth near a compact set are continuous there, near the parameter. -/
theorem eventually_continuousOn (hK : IsCompact K) {f : E → X → F}
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (q₀, x)) :
    ∀ᶠ q in 𝓝 q₀, ContinuousOn (f q) K := by
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun q x => ContDiffAt ℝ 1 (Function.uncurry f) (q, x)) fun x hx =>
      ((hf x hx).of_le (by simp)).eventually (by simp)] with p hp x hx
  exact ((hp x hx).continuousAt.comp (f := fun x => (p, x)) (by fun_prop)).continuousWithinAt

/-- **A jointly smooth family is a smooth map to the continuous functions**, in finite order. -/
theorem contDiffAt_onCompact_nat (n : ℕ) {f : E → X → F}
    (hf : ∀ x ∈ K, ContDiffAt ℝ n (Function.uncurry f) (q₀, x)) :
    ContDiffAt ℝ n (fun q => onCompact K (f q)) q₀ := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  induction n generalizing F with
  | zero =>
    have h : ∀ᶠ q in 𝓝 q₀, ∀ x ∈ K, ∀ᶠ p in 𝓝 (q, x), ContinuousAt (Function.uncurry f) p := by
      refine hK.eventually_forall_of_forall_eventually (P := fun q x =>
        ∀ᶠ p in 𝓝 (q, x), ContinuousAt (Function.uncurry f) p) fun x hx => ?_
      exact eventually_eventually_nhds.2
        (((hf x hx).eventually (by simp)).mono fun p hp => hp.continuousAt)
    refine contDiffAt_zero.2 ⟨_, h, fun q hq => ?_⟩
    exact (continuousAt_onCompact hq).continuousWithinAt
  | succ n ih =>
    set g : E → X → E →L[ℝ] F := fun q x =>
      (fderiv ℝ (Function.uncurry f) (q, x)).comp (ContinuousLinearMap.inl ℝ E X) with hg
    have hgs : ∀ x ∈ K, ContDiffAt ℝ n (Function.uncurry g) (q₀, x) := fun x hx => by
      have := (hf x hx).fderiv_right (m := n) le_rfl
      exact this.clm_comp contDiffAt_const
    have hflip : ContDiffAt ℝ n (fun q => flipOperator (onCompact K (g q))) q₀ := by
      have h1 := ih hgs
      have h2 : ContDiff ℝ n (flipOperator : C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K, F)) :=
        ContinuousLinearMap.contDiff _
      exact h2.contDiffAt.comp q₀ h1
    refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨_, ?_, hflip⟩
    have h : ∀ᶠ q in 𝓝 q₀, ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry f) (q, x) :=
      hK.eventually_forall_of_forall_eventually (P := fun q x =>
        ContDiffAt ℝ 1 (Function.uncurry f) (q, x)) fun x hx =>
          ((hf x hx).of_le (by exact_mod_cast Nat.le_add_left 1 n)).eventually (by simp)
    refine ⟨_, h, fun q (hq : ∀ x ∈ K, _) => ?_⟩
    have hcont : ∀ᶠ p in 𝓝 q, ContinuousOn (f p) K := by
      filter_upwards [hK.eventually_forall_of_forall_eventually
        (P := fun q x => ContDiffAt ℝ 1 (Function.uncurry f) (q, x)) fun x hx =>
          (hq x hx).eventually (by simp)] with p hp x hx
      exact ((hp x hx).continuousAt.comp (f := fun x => (p, x)) (by fun_prop)).continuousWithinAt
    have hgc : ContinuousOn (g q) K := fun x hx => by
      have h1 := ((hq x hx).fderiv_right (m := 0) (by simp)).continuousAt
      have h2 : ContinuousAt (fun x => fderiv ℝ (Function.uncurry f) (q, x)) x :=
        h1.comp (f := fun x => (q, x)) (by fun_prop)
      exact (h2.clm_comp continuousAt_const).continuousWithinAt
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have key : ∀ x ∈ K, ∀ᶠ p : E × X in 𝓝 (q, x),
        ‖f p.1 p.2 - f q p.2 - g q p.2 (p.1 - q)‖ ≤ c * ‖p.1 - q‖ := by
      intro x hx
      have h1 := (hq x hx).hasStrictFDerivAt (by simp)
      have h2 := (hasStrictFDerivAt_iff_isLittleO.1 h1).bound (half_pos hc)
      have h3 : Tendsto (fun p : E × X => ((p.1, p.2), (q, p.2))) (𝓝 (q, x))
          (𝓝 ((q, x), (q, x))) := Continuous.tendsto' (by fun_prop) _ _ rfl
      have h4 : ContinuousAt (fun p : E × X => g q p.2) (q, x) := by
        have h1 := ((hq x hx).fderiv_right (m := 0) (by simp)).continuousAt
        have h2 : ContinuousAt (fun p : E × X => fderiv ℝ (Function.uncurry f) (q, p.2)) (q, x) :=
          h1.comp (f := fun p : E × X => (q, p.2)) (by fun_prop)
        exact h2.clm_comp continuousAt_const
      have h5 : ∀ᶠ p : E × X in 𝓝 (q, x), ‖g q p.2 - g q x‖ < c / 2 := by
        have := (tendsto_iff_norm_sub_tendsto_zero.1 h4.tendsto)
        exact this.eventually (gt_mem_nhds (half_pos hc))
      filter_upwards [h3.eventually h2, h5] with p hp hp'
      have e1 : (p.1, p.2) - (q, p.2) = ((p.1 - q, 0) : E × X) :=
        Prod.ext rfl (sub_self p.2)
      have e2 : ‖((p.1 - q, 0) : E × X)‖ = ‖p.1 - q‖ := by simp [Prod.norm_def]
      rw [e1, e2] at hp
      have e3 : fderiv ℝ (Function.uncurry f) (q, x) (p.1 - q, 0) = g q x (p.1 - q) := by
        simp [hg]
      rw [e3] at hp
      calc ‖f p.1 p.2 - f q p.2 - g q p.2 (p.1 - q)‖
          = ‖(f p.1 p.2 - f q p.2 - g q x (p.1 - q)) - (g q p.2 - g q x) (p.1 - q)‖ := by
            congr 1; rw [sub_apply]; abel
        _ ≤ c / 2 * ‖p.1 - q‖ + c / 2 * ‖p.1 - q‖ :=
            (norm_sub_le _ _).trans (add_le_add hp
              (((g q p.2 - g q x).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right hp'.le (norm_nonneg _))))
        _ = c * ‖p.1 - q‖ := by ring
    filter_upwards [hcont, hK.eventually_forall_of_forall_eventually (P := fun p x =>
      ‖f p x - f q x - g q x (p - q)‖ ≤ c * ‖p - q‖) key] with p hp hp'
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    have := hp' x x.2
    simpa [onCompact_apply hp, onCompact_apply hcont.self_of_nhds, onCompact_apply hgc] using this

/-- **A jointly smooth family is a smooth map to the continuous functions.** -/
theorem contDiffAt_onCompact {f : E → X → F}
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (q₀, x)) :
    ContDiffAt ℝ ∞ (fun q => onCompact K (f q)) q₀ :=
  contDiffAt_infty.2 fun n => contDiffAt_onCompact_nat n fun x hx =>
    (hf x hx).of_le (by exact_mod_cast le_top)

end FurtherTheory.Faithful

end
