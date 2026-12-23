/-
A smooth family of functions is a smooth curve in the space of continuous functions on a compact
set.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Families of functions as maps into continuous functions

For a family `F q` of functions on an open set, smooth in all variables, the restriction to a
compact set depends smoothly on the parameter `q`, in the sup norm.

## Main results

* `FurtherTheory.Faithful.contDiffOn_restrictFamily`
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

universe u v

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- The member `q` of a family of functions, restricted to the compact set `K`. -/
def restrictFamily (K : Set X) (F : P → X → E) (q : P) : C(K, E) :=
  open Classical in
  if h : ContinuousOn (F q) K then ⟨K.domRestrict (F q), h.domRestrict⟩ else 0

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ X] in
/-- The value of a restriction. -/
theorem restrictFamily_apply {F : P → X → E} {q : P} (h : ContinuousOn (F q) K) (z : K) :
    restrictFamily K F q z = F q z := by
  rw [restrictFamily, dif_pos h]
  rfl

variable [CompactSpace K]

section Exchange

variable {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] (ev : L →L[ℝ] P →L[ℝ] E)

/-- A function with values in linear maps, as a linear map with values in functions. -/
def evalFamily : C(K, L) →L[ℝ] P →L[ℝ] C(K, E) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun g v => (⟨fun z => ev (g z) v, by fun_prop⟩ : C(K, E)))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)) ‖ev‖ fun g v => by
    rw [ContinuousMap.norm_le _ (by positivity)]
    exact fun z => (ev.le_opNorm₂ (g z) v).trans (by gcongr; exact g.norm_coe_le_norm z)

omit [NormedSpace ℝ X] in
/-- The values of the linear map. -/
theorem evalFamily_apply (g : C(K, L)) (v : P) (z : K) : evalFamily ev g v z = ev (g z) v :=
  rfl

end Exchange

variable {U : Set P} {Ω : Set X} {F : P → X → E}

omit [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ X] [CompactSpace K] in
/-- The members of a continuous family are continuous on the compact set. -/
theorem continuousOn_member (hF : ContinuousOn (uncurry F) (U ×ˢ Ω)) (hKΩ : K ⊆ Ω) {q : P}
    (hq : q ∈ U) : ContinuousOn (F q) K :=
  hF.comp (f := fun z => (q, z)) (by fun_prop) fun _ hz => ⟨hq, hKΩ hz⟩

omit [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ X] in
/-- The restriction depends continuously on the parameter. -/
theorem continuousOn_restrictFamily (hF : ContinuousOn (uncurry F) (U ×ˢ Ω)) (hU : IsOpen U)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) : ContinuousOn (restrictFamily K F) U := by
  intro q hq
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hK : IsCompact K := isCompact_iff_compactSpace.2 ‹_›
  have key : ∀ᶠ q' in 𝓝 q, ∀ z ∈ K, dist (F q' z) (F q z) < ε / 2 := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hm : U ×ˢ Ω ∈ 𝓝 (q, z) := (hU.prod hΩ).mem_nhds ⟨hq, hKΩ hz⟩
    have h1 := hF.continuousAt hm
    have h2 : Tendsto (fun p : P × X => F q p.2) (𝓝 (q, z)) (𝓝 (F q z)) := by
      have h3 : ContinuousAt (fun p : P × X => uncurry F (q, p.2)) (q, z) :=
        ContinuousAt.comp (g := uncurry F) (f := fun p : P × X => (q, p.2)) h1 (by fun_prop)
      exact h3
    have h4 := (h1.tendsto.dist h2)
    simp only [uncurry_apply_pair, dist_self] at h4
    exact h4.eventually_lt_const (half_pos hε)
  filter_upwards [key, hU.mem_nhds hq] with q' hq' hqU
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun z => ?_) (half_lt_self hε)
  rw [restrictFamily_apply (continuousOn_member hF hKΩ hqU),
    restrictFamily_apply (continuousOn_member hF hKΩ hq)]
  exact (hq' z z.2).le

/-- The derivative in the parameter. -/
def parameterDeriv (F : P → X → E) (q : P) (z : X) : P →L[ℝ] E :=
  (fderiv ℝ (uncurry F) (q, z)).comp (ContinuousLinearMap.inl ℝ P X)

omit [CompactSpace K] in
/-- The derivative in the parameter of a smooth family. -/
theorem hasFDerivAt_parameter {n : WithTop ℕ∞} (hF : ContDiffOn ℝ n (uncurry F) (U ×ˢ Ω))
    (hn : 1 ≤ n) (hU : IsOpen U) (hΩ : IsOpen Ω) {q : P} (hq : q ∈ U) {z : X} (hz : z ∈ Ω) :
    HasFDerivAt (fun q => F q z) (parameterDeriv F q z) q := by
  have h := ((hF.differentiableOn (by
    rintro rfl
    simp at hn)).differentiableAt ((hU.prod hΩ).mem_nhds (⟨hq, hz⟩ : (q, z) ∈ U ×ˢ Ω))).hasFDerivAt
  exact HasFDerivAt.comp (g := uncurry F) (f := fun q => (q, z)) q h
    ((hasFDerivAt_id q).prodMk (hasFDerivAt_const z q)) |>.congr_fderiv (by
      ext v; simp [parameterDeriv])

omit [CompactSpace K] in
/-- The derivative in the parameter is again a smooth family. -/
theorem contDiffOn_parameterDeriv {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ (n + 1) (uncurry F) (U ×ˢ Ω)) (hU : IsOpen U) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (uncurry (parameterDeriv F)) (U ×ˢ Ω) := by
  have h := hF.fderiv_of_isOpen (hU.prod hΩ) le_rfl
  exact ((ContinuousLinearMap.compL ℝ P (P × X) E).flip
    (ContinuousLinearMap.inl ℝ P X)).contDiff.comp_contDiffOn h

/-- The derivative of the restriction. -/
theorem hasFDerivAt_restrictFamily (hF : ContDiffOn ℝ 1 (uncurry F) (U ×ˢ Ω)) (hU : IsOpen U)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {q : P} (hq : q ∈ U) :
    HasFDerivAt (restrictFamily K F)
      (evalFamily (ContinuousLinearMap.id ℝ (P →L[ℝ] E))
        (restrictFamily K (parameterDeriv F) q)) q := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 ‹_›
  have hD : ContinuousOn (uncurry (parameterDeriv F)) (U ×ˢ Ω) :=
    (contDiffOn_parameterDeriv (n := 0) (by simpa using hF) hU hΩ).continuousOn
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  have key : ∀ᶠ q' in 𝓝 q, ∀ z ∈ K, ‖parameterDeriv F q' z - parameterDeriv F q z‖ < ε := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hm : U ×ˢ Ω ∈ 𝓝 (q, z) := (hU.prod hΩ).mem_nhds ⟨hq, hKΩ hz⟩
    have h1 := hD.continuousAt hm
    have h3 : ContinuousAt (fun p : P × X => uncurry (parameterDeriv F) (q, p.2)) (q, z) :=
      ContinuousAt.comp (g := uncurry (parameterDeriv F)) (f := fun p : P × X => (q, p.2)) h1
        (by fun_prop)
    have h4 := ((h1.tendsto.sub h3.tendsto).norm)
    simp only [uncurry_apply_pair, sub_self, norm_zero] at h4
    exact h4.eventually_lt_const hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (key.and (hU.mem_nhds hq))
  filter_upwards [Metric.ball_mem_nhds q hδ] with q' hq'
  have hqU' := (hball q' hq').2
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro z
  have hzΩ := hKΩ z.2
  simp only [ContinuousMap.sub_apply, evalFamily_apply,
    restrictFamily_apply (continuousOn_member hF.continuousOn hKΩ hqU'),
    restrictFamily_apply (continuousOn_member hF.continuousOn hKΩ hq),
    restrictFamily_apply (continuousOn_member hD hKΩ hq)]
  refine (convex_ball q δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun q => F q z) (f' := fun q => parameterDeriv F q z) (fun x hx => ?_)
    (fun x hx => ((hball x hx).1 z z.2).le) (Metric.mem_ball_self hδ) hq'
  exact (hasFDerivAt_parameter hF le_rfl hU hΩ (hball x hx).2 hzΩ).hasFDerivWithinAt

/-- **A smooth family gives a smooth map into the continuous functions on a compact set**, for
finite orders. -/
theorem contDiffOn_restrictFamily_nat (n : ℕ) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : P → X → E} (hF : ContDiffOn ℝ n (uncurry F) (U ×ˢ Ω)) (hU : IsOpen U)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) : ContDiffOn ℝ n (restrictFamily K F) U := by
  induction n generalizing E with
  | zero =>
    exact contDiffOn_zero.2 (continuousOn_restrictFamily (contDiffOn_zero.1 hF) hU hΩ hKΩ)
  | succ n ih =>
    have h1 : ContDiffOn ℝ 1 (uncurry F) (U ×ˢ Ω) := hF.of_le (by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    push_cast at hF ⊢
    rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
    have h2 := ih (contDiffOn_parameterDeriv hF hU hΩ)
    have h3 := (evalFamily (K := K)
      (ContinuousLinearMap.id ℝ (P →L[ℝ] E))).contDiff.comp_contDiffOn h2
    exact ⟨fun h => absurd h (by exact_mod_cast WithTop.coe_ne_top), _, h3,
      fun q hq => (hasFDerivAt_restrictFamily h1 hU hΩ hKΩ hq).hasFDerivWithinAt⟩

/-- **A smooth family gives a smooth map into the continuous functions on a compact set.** -/
theorem contDiffOn_restrictFamily (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ Ω)) (hU : IsOpen U)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) : ContDiffOn ℝ ∞ (restrictFamily K F) U :=
  contDiffOn_infty.2 fun n => contDiffOn_restrictFamily_nat n (hF.of_le (by
    exact_mod_cast le_top)) hU hΩ hKΩ

end FurtherTheory.Faithful
