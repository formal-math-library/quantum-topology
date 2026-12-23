/-
Topologies with a countable basis on sets of maps of a surface with singularities of given types.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Maps with singularities of given types

Let `μ` be a map of the punctured plane to a product `ℝ × F`, whose first coordinate we call the
height.  A map `g` has a singularity of the type of `μ` at zero if `g - μ` and its derivative, after
a change of the direction by a power of the coordinate, are small compared with a power of the
coordinate.  The maps of a disc with such a singularity have a topology with a countable basis, in
which maps near a given one are near it with exponential weights in the height.

## Main definitions

* `FarFloer.Taubes.germJet μ m r g`: the difference of `g` and `μ` with its derivative, rescaled.
* `FarFloer.Taubes.HasGermType μ m r g`: the map `g` has a singularity of the type of `μ`.
* `FarFloer.Taubes.IsWeightedNear g g' δ ε ζ`: the maps `g` and `g'` and their derivatives at `ζ`
  are near, with the weight `exp (-δ |s|)` at the height `s`.

## Main results

* `FarFloer.Taubes.exists_germTopology`: the topology.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Taubes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The difference of the maps `g` and `μ`, and its derivative after multiplication by `ζ ^ (-m)`,
both divided by `‖ζ‖ ^ r`. -/
def germJet (μ : ℂ → E) (m : ℤ) (r : ℝ) (g : ℂ → E) (ζ : ℂ) : E × (ℂ →L[ℝ] E) :=
  ‖ζ‖ ^ (-r) • (g ζ - μ ζ,
    (fderiv ℝ (fun w => g w - μ w) ζ).comp (ContinuousLinearMap.mul ℝ ℂ (ζ ^ (-m))))

/-- The map `g` has at zero a singularity of the type of `μ`, of order `m` and with the rate `r`. -/
structure HasGermType (μ : ℂ → ℝ × F) (m : ℤ) (r : ℝ) (g : ℂ → ℝ × F) : Prop where
  exists_tendsto : ∃ l, Tendsto (germJet μ m r g) (𝓝[≠] 0) (𝓝 l)
  exists_le : ∃ δ > 0, ∃ C, ∀ᶠ ζ in 𝓝[≠] 0, ‖ζ‖ ^ r ≤ C * Real.exp (-δ * |(g ζ).1|) ∧
    ∀ b : ℂ, ‖ζ ^ m * b‖ ≤ C * ‖fderiv ℝ g ζ b‖

/-- The maps `g` and `g'` and their derivatives at `ζ` differ by at most `ε`, with the weight
`exp (-δ |s|)` at the height `s`; the derivatives are compared with that of `g`. -/
def IsWeightedNear (g g' : ℂ → ℝ × F) (δ ε : ℝ) (ζ : ℂ) : Prop :=
  ‖g' ζ - g ζ‖ ≤ ε * Real.exp (-δ * |(g ζ).1|) ∧ ∀ b, ‖fderiv ℝ (fun w => g' w - g w) ζ b‖ ≤
    ε * Real.exp (-δ * |(g ζ).1|) * ‖fderiv ℝ g ζ b‖

/-- Linear maps near ones that are bounded below are bounded below. -/
theorem eventually_norm_le_of_tendsto_sub {α : Type*} {l : Filter α} {A B : α → ℂ →L[ℝ] E} {C : ℝ}
    (hC : 0 < C) (hB : ∀ x b, ‖b‖ ≤ C * ‖B x b‖) (hA : Tendsto (fun x => A x - B x) l (𝓝 0)) :
    ∀ᶠ x in l, ∀ b, ‖b‖ ≤ 2 * C * ‖A x b‖ := by
  filter_upwards [Metric.tendsto_nhds.1 hA (2 * C)⁻¹ (by positivity)] with x hx b
  rw [dist_zero_right] at hx
  have h2 : ‖B x b‖ ≤ ‖A x b‖ + (2 * C)⁻¹ * ‖b‖ := by
    have h3 := norm_sub_norm_le (B x b) (A x b)
    have h4 := ((A x - B x).le_opNorm b).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg b))
    rw [sub_apply, norm_sub_rev] at h4
    linarith
  have h3 : C * (‖A x b‖ + (2 * C)⁻¹ * ‖b‖) = C * ‖A x b‖ + ‖b‖ / 2 := by
    field_simp
  linarith [mul_le_mul_of_nonneg_left h2 hC.le, hB x b]

/-- Linear maps near an injective one are bounded below. -/
theorem exists_norm_le_of_tendsto {α : Type*} {l : Filter α} {A : α → ℂ →L[ℝ] E} {A₀ : ℂ →L[ℝ] E}
    (hA : Tendsto A l (𝓝 A₀)) (h0 : Function.Injective A₀) :
    ∃ C, ∀ᶠ x in l, ∀ b, ‖b‖ ≤ C * ‖A x b‖ := by
  obtain ⟨K, hK, h⟩ := A₀.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 h0)
  exact ⟨2 * K, eventually_norm_le_of_tendsto_sub (B := fun _ => A₀) (NNReal.coe_pos.2 hK)
    (fun _ b => by simpa using h.le_mul_dist b 0) (by simpa using hA.sub_const A₀)⟩

variable {μ : ℂ → ℝ × F} {m : ℤ} {r ρ : ℝ}

/-- The type of a singularity depends on the germ of the map only. -/
theorem HasGermType.congr {g g' : ℂ → ℝ × F} (h : HasGermType μ m r g) (hg : g' =ᶠ[𝓝 0] g) :
    HasGermType μ m r g' := by
  have h1 : ∀ᶠ ζ in 𝓝[≠] 0, g' =ᶠ[𝓝 ζ] g := nhdsWithin_le_nhds hg.eventuallyEq_nhds
  obtain ⟨⟨l, hl⟩, δ, hδ, C, hC⟩ := h
  refine ⟨⟨l, hl.congr' ?_⟩, δ, hδ, C, ?_⟩
  · filter_upwards [h1] with ζ hζ
    have h2 : (fun w => g' w - μ w) =ᶠ[𝓝 ζ] fun w => g w - μ w := hζ.mono fun w hw =>
      congrArg (· - μ w) hw
    rw [germJet, germJet, hζ.self_of_nhds, h2.fderiv_eq]
  · filter_upwards [h1, hC] with ζ hζ h2
    rwa [hζ.self_of_nhds, hζ.fderiv_eq]

/-- The bounds of a singularity on a disc. -/
theorem HasGermType.exists_forall_le {g : ℂ → ℝ × F} (h : HasGermType μ m r g)
    (hg : ∀ ζ ∈ closedBall 0 ρ, ζ ≠ 0 → ContDiffAt ℝ 1 g ζ ∧ Function.Injective (fderiv ℝ g ζ)) :
    ∃ δ > 0, ∃ C ≥ 1, ∀ ζ ∈ closedBall 0 ρ, ζ ≠ 0 → ‖ζ‖ ^ r ≤ C * Real.exp (-δ * |(g ζ).1|) ∧
      ∀ b : ℂ, ‖ζ ^ m * b‖ ≤ C * ‖fderiv ℝ g ζ b‖ := by
  obtain ⟨δ, hδ, C₀, h0⟩ := h.exists_le
  let P (C : ℝ) (ζ : ℂ) : Prop := ‖ζ‖ ^ r ≤ C * Real.exp (-δ * |(g ζ).1|) ∧
    ∀ b : ℂ, ‖ζ ^ m * b‖ ≤ C * ‖fderiv ℝ g ζ b‖
  have hP {C C' : ℝ} {ζ : ℂ} (hC : C ≤ C') (h1 : P C ζ) : P C' ζ :=
    ⟨h1.1.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le),
      fun b => (h1.2 b).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩
  suffices h1 : ∃ C, ∀ ζ ∈ closedBall (0 : ℂ) ρ, ζ ≠ 0 → P C ζ by
    obtain ⟨C, hC⟩ := h1
    exact ⟨δ, hδ, max C 1, le_max_right _ _, fun ζ hζ h0 => hP (le_max_left _ _) (hC ζ hζ h0)⟩
  refine (isCompact_closedBall (0 : ℂ) ρ).induction_on (p := fun s => ∃ C, ∀ ζ ∈ s, ζ ≠ 0 → P C ζ)
    ⟨0, fun ζ hζ => hζ.elim⟩ (fun s t hst ⟨C, hC⟩ => ⟨C, fun ζ hζ => hC ζ (hst hζ)⟩)
    (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun ζ hζ h1 => hζ.elim
      (fun h2 => hP (le_max_left _ _) (hC ζ h2 h1)) fun h2 => hP (le_max_right _ _) (hC' ζ h2 h1)⟩)
    fun ζ₀ hζ₀ => ?_
  rcases eq_or_ne ζ₀ 0 with rfl | hne
  · exact ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 h0), C₀, fun ζ hζ h1 => hζ h1⟩
  · obtain ⟨hgζ, hi⟩ := hg ζ₀ hζ₀ hne
    obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto
      (hgζ.fderiv_right (m := 0) (by simp)).continuousAt hi
    have h1 : Tendsto (fun ζ : ℂ => ‖ζ ^ m‖ * C) (𝓝 ζ₀) (𝓝 (‖ζ₀ ^ m‖ * C)) :=
      ((continuousAt_zpow₀ ζ₀ m (.inl hne)).norm.mul_const C)
    have h2 : Tendsto (fun ζ : ℂ => ‖ζ‖ ^ r / Real.exp (-δ * |(g ζ).1|)) (𝓝 ζ₀)
        (𝓝 (‖ζ₀‖ ^ r / Real.exp (-δ * |(g ζ₀).1|))) :=
      (continuousAt_id.norm.rpow_const (.inl (norm_ne_zero_iff.2 hne))).div
        (((hgζ.continuousAt.fst.abs.const_mul (-δ))).rexp) (Real.exp_pos _).ne'
    set C₁ := ‖ζ₀ ^ m‖ * C + 1
    set C₂ := ‖ζ₀‖ ^ r / Real.exp (-δ * |(g ζ₀).1|) + 1
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hC.and ((h1.eventually_le_const (lt_add_one _)).and
      (h2.eventually_le_const (lt_add_one _)))), max C₁ C₂, fun ζ ⟨h3, h4, h5⟩ _ =>
        ⟨?_, fun b => ?_⟩⟩
    · exact ((div_le_iff₀ (Real.exp_pos _)).1 h5).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (h3 b) (norm_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h4.trans (le_max_left _ _)) (norm_nonneg _)

/-- Maps whose derivative is a power of the coordinate times injective linear maps. -/
theorem hasGermType_of_fderiv_eq {g : ℂ → ℝ × F} {n : ℕ} {A : ℂ → ℂ →L[ℝ] ℝ × F}
    (hg : ContinuousAt g 0) (hA : ContinuousAt A 0) (h0 : Function.Injective (A 0))
    (h : ∀ᶠ ζ in 𝓝[≠] 0, ∀ b, fderiv ℝ g ζ b = A ζ (ζ ^ n * b)) : HasGermType 0 n 0 g := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto hA h0
  refine ⟨⟨(g 0, A 0), ((hg.prodMk hA).mono_left nhdsWithin_le_nhds).congr' ?_⟩, 1, one_pos,
    max C (Real.exp (|(g 0).1| + 1)), ?_⟩
  · filter_upwards [h, self_mem_nhdsWithin] with ζ h1 h2
    have h3 : ζ ^ n ≠ 0 := pow_ne_zero n h2
    refine Prod.ext (by simp [germJet]) (ContinuousLinearMap.ext fun b => ?_)
    simp [germJet, h1, h3]
  · filter_upwards [h, mem_nhdsWithin_of_mem_nhds (hC.and (hg.fst.abs.eventually_le_const
      (lt_add_one _)))] with ζ h1 ⟨h2, h3⟩
    refine ⟨?_, fun b => ?_⟩
    · rw [Real.rpow_zero]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith
    · rw [h1, zpow_natCast]
      exact (h2 _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- The maps are near where their jets are near. -/
theorem isWeightedNear_of_norm_germJet_sub_le {g g' : ℂ → ℝ × F} {δ ε C : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hμ : DifferentiableAt ℝ μ ζ) (hg : DifferentiableAt ℝ g ζ) (hg' : DifferentiableAt ℝ g' ζ)
    (hC : 1 ≤ C) (h1 : ‖ζ‖ ^ r ≤ C * Real.exp (-δ * |(g ζ).1|))
    (h2 : ∀ b : ℂ, ‖ζ ^ m * b‖ ≤ C * ‖fderiv ℝ g ζ b‖)
    (h : ‖germJet μ m r g' ζ - germJet μ m r g ζ‖ ≤ ε / C ^ 2) : IsWeightedNear g g' δ ε ζ := by
  have hζ' : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hε : 0 ≤ ε := by
    simpa using (le_div_iff₀ (by positivity)).1 ((norm_nonneg _).trans h)
  have h3 {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {x y : G}
      (hxy : ‖‖ζ‖ ^ (-r) • x - ‖ζ‖ ^ (-r) • y‖ ≤ ε / C ^ 2) : ‖x - y‖ ≤ ε / C ^ 2 * ‖ζ‖ ^ r := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_neg hζ'.le] at hxy
    exact (inv_mul_le_iff₀' (by positivity)).1 hxy
  have h4 := h3 (norm_prod_le_iff.1 h).1
  have h5 := h3 (norm_prod_le_iff.1 h).2
  have h6 : ε / C ^ 2 * ‖ζ‖ ^ r ≤ ε / C * Real.exp (-δ * |(g ζ).1|) := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  refine ⟨?_, fun b => ?_⟩
  · rw [sub_sub_sub_cancel_right] at h4
    exact (h4.trans h6).trans (mul_le_mul_of_nonneg_right (div_le_self hε hC) (Real.exp_pos _).le)
  · have h7 : fderiv ℝ (fun w => g' w - g w) ζ b = ((fderiv ℝ (fun w => g' w - μ w) ζ).comp
        (ContinuousLinearMap.mul ℝ ℂ (ζ ^ (-m))) - (fderiv ℝ (fun w => g w - μ w) ζ).comp
        (ContinuousLinearMap.mul ℝ ℂ (ζ ^ (-m)))) (ζ ^ m * b) := by
      have h8 : (ζ ^ m)⁻¹ * (ζ ^ m * b) = b := inv_mul_cancel_left₀ (zpow_ne_zero m hζ) b
      rw [fderiv_fun_sub hg' hg, fderiv_fun_sub hg' hμ, fderiv_fun_sub hg hμ]
      simp [h8]
    rw [h7]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (h5.trans h6) (h2 b)
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp

/-- **A topology with a countable basis** on a set of maps of a disc with a singularity of a given
type, in which the maps near a given one are near it with exponential weights. -/
theorem exists_germTopology [FiniteDimensional ℝ F] {X : Type*} {g : X → ℂ → ℝ × F} (hρ : 0 < ρ)
    (hμ : ContDiffOn ℝ 1 μ {0}ᶜ) (hg : ∀ v, HasGermType μ m r (g v))
    (hg' : ∀ v, ∀ ζ ∈ closedBall 0 ρ, ζ ≠ 0 →
      ContDiffAt ℝ 1 (g v) ζ ∧ Function.Injective (fderiv ℝ (g v) ζ)) :
    ∃ t : TopologicalSpace X, @SecondCountableTopology _ t ∧ ∀ v, ∀ᶠ δ in 𝓝[>] 0, ∀ ε > 0,
      {v' | ∀ ζ ∈ closedBall 0 ρ, ContDiffAt ℝ 1 (g v) ζ → ContDiffAt ℝ 1 (g v') ζ →
        IsWeightedNear (g v) (g v') δ ε ζ} ∈ @nhds _ t v := by
  choose l hl using fun v => (hg v).exists_tendsto
  have hμ' (ζ : ℂ) (h : ζ ≠ 0) : ContDiffAt ℝ 1 μ ζ := hμ.contDiffAt (isOpen_ne.mem_nhds h)
  have hJ (v) (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) ρ) :
      ContinuousAt (Function.update (germJet μ m r (g v)) 0 (l v)) ζ := by
    rcases eq_or_ne ζ 0 with rfl | h0
    · exact continuousAt_update_same.2 (hl v)
    · refine (continuousAt_update_of_ne h0).2 ?_
      have h1 := ((hg' v ζ hζ h0).1.sub (hμ' ζ h0))
      exact (continuousAt_id.norm.rpow_const (.inl (norm_ne_zero_iff.2 h0))).smul
        (h1.continuousAt.prodMk ((h1.fderiv_right (m := 0) (by simp)).continuousAt.clm_comp
          ((ContinuousLinearMap.mul ℝ ℂ).continuous.continuousAt.comp
            (continuousAt_zpow₀ ζ (-m) (.inl h0)))))
  let J (v : X) : C(closedBall (0 : ℂ) ρ, (ℝ × F) × (ℂ →L[ℝ] ℝ × F)) :=
    ⟨fun ζ => Function.update (germJet μ m r (g v)) 0 (l v) ζ, continuous_iff_continuousAt.2
      fun ζ => (hJ v ζ ζ.2).comp continuous_subtype_val.continuousAt⟩
  refine ⟨.induced J inferInstance, TopologicalSpace.secondCountableTopology_induced _ _ _,
    fun v => ?_⟩
  obtain ⟨δ₁, hδ₁, C, hC, h⟩ := (hg v).exists_forall_le (hg' v)
  filter_upwards [Ioc_mem_nhdsGT hδ₁] with δ hδ ε hε
  have hε' : 0 < ε / C ^ 2 := by positivity
  have hb : ball (J v) (ε / C ^ 2) ∈ 𝓝 (J v) := ball_mem_nhds (J v) hε'
  refine (mem_nhds_induced J v _).2 ⟨_, hb, fun v' hv' => ?_⟩
  have h1 (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) ρ) (h0 : ζ ≠ 0) :
      IsWeightedNear (g v) (g v') δ ε ζ := by
    obtain ⟨h2, h3⟩ := h ζ hζ h0
    have h4 : dist (J v' ⟨ζ, hζ⟩) (J v ⟨ζ, hζ⟩) ≤ ε / C ^ 2 :=
      (ContinuousMap.dist_apply_le_dist _).trans (mem_ball.1 hv').le
    refine isWeightedNear_of_norm_germJet_sub_le h0 ((hμ' ζ h0).differentiableAt (by simp))
      ((hg' v ζ hζ h0).1.differentiableAt (by simp)) ((hg' v' ζ hζ h0).1.differentiableAt (by simp))
      hC (h2.trans ?_) h3 (by simpa [J, h0, dist_eq_norm] using h4)
    gcongr
    exact hδ.2
  intro ζ hζ h2 h3
  rcases eq_or_ne ζ 0 with rfl | h0
  · have h4 : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), IsWeightedNear (g v) (g v') δ ε ζ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hρ)]
        with ζ h5 h6 using h1 ζ h6 h5
    have h5 : ContinuousAt (fun ζ => ε * Real.exp (-δ * |(g v ζ).1|)) 0 :=
      ((h2.continuousAt.fst.abs.const_mul (-δ)).rexp).const_mul ε
    have h6 := (h3.sub h2).fderiv_right (m := 0) (by simp)
    have h7 := h2.fderiv_right (m := 0) (by simp)
    exact ⟨le_of_tendsto_of_tendsto ((h3.sub h2).continuousAt.norm.mono_left nhdsWithin_le_nhds)
      (h5.mono_left nhdsWithin_le_nhds) (h4.mono fun ζ h => h.1), fun b =>
      le_of_tendsto_of_tendsto ((h6.continuousAt.clm_apply continuousAt_const).norm.mono_left
        nhdsWithin_le_nhds) ((h5.mul (h7.continuousAt.clm_apply continuousAt_const).norm).mono_left
          nhdsWithin_le_nhds) (h4.mono fun ζ h => h.2 b)⟩
  · exact h1 ζ hζ h0

end FarFloer.Taubes
