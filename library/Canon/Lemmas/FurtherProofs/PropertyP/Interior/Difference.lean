/-
Differences of solutions of a quadratic system of Dirac type, to first order, with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.TangentSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Vanishing

/-!
# Differences of solutions

Let `u n` be solutions of a quadratic system of Dirac type in dimension four which are bounded on
compact sets, `u₀` a solution and `m n` solutions of the equation linearised at `u₀`.  If the
functions `s n (u n - u₀) - m n` tend to zero in square mean on compact sets, they do so with all
derivatives.

## Main results

* `FurtherProofs.PropertyP.Interior.IsQuadraticSystem.isBddSobolev`: bounded solutions are
  bounded in every order.
* `FurtherProofs.PropertyP.Interior.IsQuadraticSystem.tendsto_iteratedFDeriv_sub`: the
  convergence of the differences.
* `FurtherProofs.PropertyP.Interior.IsQuadraticSystem.exists_linearised`: limits of difference
  quotients solve the linearised equation.
-/

open MeasureTheory Module Filter Topology Metric Set DiracSystem
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] {b : Basis ι ℝ E} {a : ι → E → F →L[ℝ] F} {g : ι → ι → E → ℝ}
  {U : Set E} {c₀ : E → F} {c₁ : E → F →L[ℝ] F} {c₂ : E → F →L[ℝ] F →L[ℝ] F}

omit [FiniteDimensional ℝ F] in
/-- The symmetric part of a bilinear map. -/
def polar (B : F →L[ℝ] F →L[ℝ] F) : F →L[ℝ] F →L[ℝ] F := (1 / 2 : ℝ) • (B + B.flip)

omit [FiniteDimensional ℝ F] in
theorem polar_apply (B : F →L[ℝ] F →L[ℝ] F) (u v : F) :
    polar B u v = (1 / 2 : ℝ) • (B u v + B v u) := rfl

omit [FiniteDimensional ℝ F] in
theorem two_smul_polar (B : F →L[ℝ] F →L[ℝ] F) (u v : F) :
    (2 : ℝ) • polar B u v = B u v + B v u := by
  rw [polar_apply, smul_smul]
  norm_num

omit [FiniteDimensional ℝ F] in
theorem polar_add_sub (B : F →L[ℝ] F →L[ℝ] F) (u v : F) :
    polar B (u + v) (u - v) = B u u - B v v := by
  rw [polar_apply]
  simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  module

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- The norm in `L²` bounds the integral over a subset. -/
theorem setIntegral_norm_sq_le (f : Lp F 2 (μ.restrict U)) {v : E → F}
    (hv : f =ᵐ[μ.restrict U] v) {K : Set E} (hKU : K ⊆ U) :
    ∫ x in K, ‖v x‖ ^ 2 ∂μ ≤ ‖f‖ ^ 2 := by
  have h1 : ‖f‖ ^ 2 = ∫ x in U, ‖v x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  have h2 : IntegrableOn (fun x => ‖v x‖ ^ 2) U μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) f f).congr ?_
    filter_upwards [hv] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  rw [h1]
  exact setIntegral_mono_set h2 (ae_of_all _ fun x => sq_nonneg _) hKU.eventuallyLE

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The operator on a difference. -/
theorem applySystem_smul_sub {u v m : E → F} {x : E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (hm : DifferentiableAt ℝ m x) (s : ℝ) :
    applySystem b a (fun y => s • (u y - v y) - m y) x =
      s • (applySystem b a u x - applySystem b a v x) - applySystem b a m x := by
  have h1 := ((hu.hasFDerivAt.sub hv.hasFDerivAt).const_smul s).sub hm.hasFDerivAt
  simp only [applySystem]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show fderiv ℝ (fun y => s • (u y - v y) - m y) x = _ from h1.fderiv]
  simp

namespace IsQuadraticSystem

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiffOn_polar (h : IsQuadraticSystem b a g U c₀ c₁ c₂) :
    ContDiffOn ℝ ∞ (fun x => polar (c₂ x)) U := by
  refine contDiffOn_clm_apply.2 fun p => contDiffOn_clm_apply.2 fun q => ?_
  have h2 : ∀ v w : F, ContDiffOn ℝ ∞ (fun x => c₂ x v w) U := fun v w =>
    (h.contDiffOn_two.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact contDiffOn_const.smul ((h2 p q).add (h2 q p))

/-- Solutions which are bounded on compact sets are bounded in every order. -/
theorem isBddSobolev (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4) {u : ℕ → E → F}
    (hu : ∀ n, IsQuadraticSolution b a U c₀ c₁ c₂ (u n))
    (hb : ∀ K, IsCompact K → K ⊆ U → ∃ C, ∀ᶠ n in atTop, ∀ x ∈ K, ‖u n x‖ ≤ C) (k : ℕ) :
    IsBddSobolev μ b U k u := by
  refine h.isBddSobolev_of_quadratic hE (fun n => (hu n).contDiffOn)
    (isLocBdd_of_bound (fun n => (hu n).contDiffOn.continuousOn) fun K hK hKU => ?_)
    (R := fun _ => c₀) (fun k => isBddSobolev_const h.isOpen k h.contDiffOn_zero) h.contDiffOn_one
    h.contDiffOn_two (fun n => (hu n).eq) k
  obtain ⟨C, hC⟩ := hb K hK hKU
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  choose D hD using fun n =>
    hK.exists_bound_of_continuousOn ((hu n).contDiffOn.continuousOn.mono hKU)
  refine ⟨max C (∑ n ∈ Finset.range N, |D n|), fun n x hx => ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (hN n hn x hx).trans (le_max_left _ _)
  · refine ((hD n x hx).trans (le_abs_self _)).trans (le_max_of_le_right ?_)
    exact Finset.single_le_sum (f := fun n => |D n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hn)

/-- **Convergence of the differences with all derivatives.** -/
theorem tendsto_iteratedFDeriv_sub (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4)
    {u : ℕ → E → F} {u₀ : E → F} (hu : ∀ n, IsQuadraticSolution b a U c₀ c₁ c₂ (u n))
    (hu₀ : IsQuadraticSolution b a U c₀ c₁ c₂ u₀) (hb : ∀ k, IsBddSobolev μ b U k u)
    {m : ℕ → E → F} (hm : ∀ k, IsBddSobolev μ b U k m)
    (heq : ∀ n, IsLinearisedSolution b a U c₁ c₂ u₀ (m n))
    {s : ℕ → ℝ} (h0 : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => ∫ x in K, ‖s n • (u n x - u₀ x) - m n x‖ ^ 2 ∂μ) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {x : ℕ → E} (hx : ∀ n, x n ∈ K) (k : ℕ) :
    Tendsto (fun n => s n • (iteratedFDeriv ℝ k (u n) (x n) - iteratedFDeriv ℝ k u₀ (x n)) -
      iteratedFDeriv ℝ k (m n) (x n)) atTop (𝓝 0) := by
  have hcd : ∀ {f : E → F} {y : E}, ContDiffOn ℝ ∞ f U → y ∈ U → ContDiffAt ℝ ∞ f y :=
    fun hf hy => hf.contDiffAt (h.isOpen.mem_nhds hy)
  have hd : ∀ {f : E → F} {y : E}, ContDiffOn ℝ ∞ f U → y ∈ U → DifferentiableAt ℝ f y :=
    fun hf hy => (hcd hf hy).differentiableAt (by simp)
  have hms : ∀ n, ContDiffOn ℝ ∞ (m n) U := (hm 0).contDiffOn
  set r : ℕ → E → F := fun n y => s n • (u n y - u₀ y) - m n y
  have hrs : ∀ n, ContDiffOn ℝ ∞ (r n) U := fun n =>
    (contDiffOn_const.smul ((hu n).contDiffOn.sub hu₀.contDiffOn)).sub (hms n)
  have hr0 : IsBddSobolev μ b U 0 r := by
    refine ⟨hrs, fun n => (hrs n).continuousOn, fun K hK hKU => ?_⟩
    obtain ⟨C, hC⟩ := (h0 K hK hKU).bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  have hneg : ∀ k, IsBddSobolev μ b U k fun n y => u n y + -u₀ y := fun k =>
    (hb k).add h.isOpen (isBddSobolev_const h.isOpen k hu₀.contDiffOn.neg)
  have hr : ∀ k, IsBddSobolev μ b U k r :=
    isBddSobolev_of_linear h.toIsDiracSystemOn hE (v := fun n y => u n y + u₀ y)
      (R := fun n y => polar (c₂ y) (u n y + -u₀ y) (m n y))
      (fun k => (hb k).add h.isOpen (isBddSobolev_const h.isOpen k hu₀.contDiffOn))
      (fun k => (hneg (k + 1)).bilinear h.isOpen hE (hm (k + 1)) h.contDiffOn_polar) hr0
      h.contDiffOn_one h.contDiffOn_polar fun n y hy => by
        rw [applySystem_smul_sub (hd (hu n).contDiffOn hy) (hd hu₀.contDiffOn hy) (hd (hms n) hy),
          (hu n).eq y hy, hu₀.eq y hy, (heq n).eq y hy, add_assoc (c₁ y (m n y)), ← two_smul_polar]
        have h1 := polar_add_sub (c₂ y) (u n y) (u₀ y)
        rw [show c₀ y + c₁ y (u n y) + c₂ y (u n y) (u n y) -
            (c₀ y + c₁ y (u₀ y) + c₂ y (u₀ y) (u₀ y)) = c₁ y (u n y - u₀ y) +
            polar (c₂ y) (u n y + u₀ y) (u n y - u₀ y) by rw [h1, map_sub]; abel]
        simp only [r, map_add, map_sub, map_neg, map_smul, _root_.add_apply, _root_.neg_apply]
        module
  refine (tendsto_iteratedFDeriv_zero h.isOpen hr h0 hK hKU hx k).congr fun n => ?_
  have hxU := hKU (hx n)
  have hk : ∀ {f : E → F}, ContDiffOn ℝ ∞ f U → ContDiffAt ℝ k f (x n) := fun hf =>
    (hcd hf hxU).of_le (by exact_mod_cast le_top)
  have h1 : ContDiffOn ℝ ∞ (fun y => u n y - u₀ y) U := (hu n).contDiffOn.sub hu₀.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun y => s n • (u n y - u₀ y)) U := contDiffOn_const.smul h1
  have h3 := fun_iteratedFDeriv_sub_apply (hk h2) (hk (hms n))
  rw [iteratedFDeriv_const_smul_apply' (hk h1),
    fun_iteratedFDeriv_sub_apply (hk (hu n).contDiffOn) (hk hu₀.contDiffOn)] at h3
  exact h3

/-- **Limits of difference quotients** in square mean are smooth and solve the linearised
equation. -/
theorem exists_linearised (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4)
    (hUc : Convex ℝ U) {u : ℕ → E → F} {u₀ : E → F}
    (hu : ∀ n, IsQuadraticSolution b a U c₀ c₁ c₂ (u n))
    (hu₀ : IsQuadraticSolution b a U c₀ c₁ c₂ u₀) (hb : ∀ k, IsBddSobolev μ b U k u)
    {s : ℕ → ℝ} (hs : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    {q : ℕ → Lp F 2 (μ.restrict U)} {q₀ : Lp F 2 (μ.restrict U)} (hq : Tendsto q atTop (𝓝 q₀))
    (hqu : ∀ n, q n =ᵐ[μ.restrict U] fun x => s n • (u n x - u₀ x)) :
    ∃ l : E → F, IsLinearisedSolution b a U c₁ c₂ u₀ l ∧ q₀ =ᵐ[μ.restrict U] l := by
  have hd : ∀ {f : E → F} {y : E}, ContDiffOn ℝ ∞ f U → y ∈ U → DifferentiableAt ℝ f y :=
    fun hf hy => (hf.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt (by simp)
  set r : ℕ → E → F := fun n y => s n • (u n y - u₀ y)
  have hrs : ∀ n, ContDiffOn ℝ ∞ (r n) U := fun n =>
    contDiffOn_const.smul ((hu n).contDiffOn.sub hu₀.contDiffOn)
  have heq : ∀ n, ∀ y ∈ U, applySystem b a (r n) y =
      c₁ y (r n y) + polar (c₂ y) (u n y + u₀ y) (r n y) := fun n y hy => by
    have h1 := applySystem_smul_sub (b := b) (a := a) (m := fun _ => 0) (hd (hu n).contDiffOn hy)
      (hd hu₀.contDiffOn hy) (differentiableAt_const _) (s n)
    have h2 : applySystem b a (fun _ : E => (0 : F)) y = 0 := by simp [applySystem]
    simp only [sub_zero, h2] at h1
    rw [h1, (hu n).eq y hy, hu₀.eq y hy]
    have h3 := polar_add_sub (c₂ y) (u n y) (u₀ y)
    simp only [r, map_smul]
    rw [h3, map_sub]
    module
  have hr0 : IsBddSobolev μ b U 0 r := by
    refine ⟨hrs, fun n => (hrs n).continuousOn, fun K hK hKU => ?_⟩
    obtain ⟨C, hC⟩ := (hq.norm.pow 2).bddAbove_range
    exact ⟨C, fun n => (setIntegral_norm_sq_le (q n) (hqu n) hKU).trans (hC ⟨n, rfl⟩)⟩
  have hr : ∀ k, IsBddSobolev μ b U k r :=
    isBddSobolev_of_linear h.toIsDiracSystemOn hE (v := fun n y => u n y + u₀ y)
      (R := fun _ _ => 0) (fun k => (hb k).add h.isOpen (isBddSobolev_const h.isOpen k
        hu₀.contDiffOn)) (fun k => isBddSobolev_const h.isOpen k contDiffOn_const) hr0
      h.contDiffOn_one h.contDiffOn_polar fun n y hy => by rw [heq n y hy, zero_add]
  obtain ⟨φ, w, hφ, hw, hw0, hwk⟩ := exists_subseq_tendsto_of_isBddSobolev (b := b) h.isOpen hr
    h.isOpen hUc Subset.rfl
  refine ⟨w, ⟨hw, fun x hx => ?_⟩, ?_⟩
  · have hrx : Tendsto (fun n => r (φ n) x) atTop (𝓝 (w x)) := hw0.tendsto_at hx
    have hux : Tendsto (fun n => u (φ n) x) atTop (𝓝 (u₀ x)) := by
      have h1 := ((hs.comp hφ.tendsto_atTop).smul hrx).add_const (u₀ x)
      rw [zero_smul, zero_add] at h1
      refine h1.congr fun n => ?_
      simp only [r, Function.comp_apply, smul_smul, inv_mul_cancel₀ (hs0 _), one_smul,
        sub_add_cancel]
    have hdx : ∀ v, Tendsto (fun n => fderiv ℝ (r (φ n)) x v) atTop (𝓝 (fderiv ℝ w x v)) :=
      fun v => by
      have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) F
        fun _ => v).continuous.tendsto _).comp ((hwk 1).tendsto_at hx)
      simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
        iteratedFDeriv_one_apply] using h1
    have hl : Tendsto (fun n => applySystem b a (r (φ n)) x) atTop (𝓝 (applySystem b a w x)) :=
      tendsto_finsetSum _ fun i _ => ((a i x).continuous.tendsto _).comp (hdx _)
    have hp : Tendsto (fun n => polar (c₂ x) (u (φ n) x + u₀ x)) atTop
        (𝓝 (polar (c₂ x) (u₀ x + u₀ x))) :=
      ((polar (c₂ x)).continuous.tendsto _).comp (hux.add_const _)
    have hrt : Tendsto (fun n => c₁ x (r (φ n) x) + polar (c₂ x) (u (φ n) x + u₀ x) (r (φ n) x))
        atTop (𝓝 (c₁ x (w x) + polar (c₂ x) (u₀ x + u₀ x) (w x))) :=
      (((c₁ x).continuous.tendsto _).comp hrx).add
        ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (hp.prodMk_nhds hrx))
    rw [tendsto_nhds_unique (hl.congr fun n => heq _ x hx) hrt, ← two_smul ℝ (u₀ x), map_smul,
      _root_.smul_apply, two_smul_polar, add_assoc]
  · obtain ⟨ψ, hψ, hae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hq.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [hae, ae_all_iff.2 hqu, ae_restrict_mem h.isOpen.measurableSet] with x h1 h2 hx
    refine tendsto_nhds_unique h1 (((hw0.tendsto_at hx).comp hψ.tendsto_atTop).congr fun n => ?_)
    exact (h2 _).symm

end IsQuadraticSystem

end FurtherProofs.PropertyP.Interior
