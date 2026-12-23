/-
The Chern-Simons-Dirac functional with a tame perturbation, its gradient, and the symmetry of the
derivative of the gradient.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Curves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The perturbed functional

The perturbed gradient is the formal gradient of a function of smooth pairs, so its derivative is
symmetric for the scalar product of fields.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsGradientOf e f q`: the map `q` is the gradient of `f`.
* `FurtherProofs.MonopoleKnot.chernSimonsDirac he u`: the functional without a perturbation.

## Main results

* `FurtherProofs.MonopoleKnot.IsGradientOf.fieldInner_fieldDerivative`: the derivative of a
  gradient is symmetric.
* `FurtherProofs.MonopoleKnot.isGradientOf_chernSimonsDirac`: the gradient of the functional.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

section Jet

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

variable (e) in
/-- The first order jet of the pair `(2 Φ, a)`, in which the library writes the density. -/
def doubledJet (x : MonopoleFloer.Field Y) (y : Y) :
    (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
  (((2 : ℝ) • x.2 y, x.1 y), fun i => frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The jet of `(2 Φ, a)` through the jets of `Φ` and of the components of `a`. -/
theorem doubledJet_eq {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (y : Y) :
    doubledJet e x y = (((2 : ℝ) • x.2 y, x.1 y),
      fun i => ((2 : ℝ) • frameDeriv e i x.2 y, fun j => frameDeriv e i (fun z => x.1 z j) y)) := by
  have hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) x.2 y := hx.2.mdifferentiableAt (by simp)
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ))
      (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y :=
    MDifferentiableAt.prodMk_space (hψ.const_smul 2) (hx.1.mdifferentiableAt (by simp))
  refine Prod.ext rfl (funext fun i => Prod.ext ?_ (funext fun j => ?_))
  · exact (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hd).symm.trans
      (frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]) hψ)
  · exact (frameDeriv_clm_apply e i ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))) hd).symm

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The jet of a pair moved by a variation. -/
theorem doubledJet_add_smul {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) (s : ℝ) (y : Y) :
    doubledJet e (x + s • h) y = doubledJet e x y + s • doubledJet e h y := by
  have hd : ∀ {z : MonopoleFloer.Field Y}, IsSmoothField z →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) (fun y => ((2 : ℝ) • z.2 y, z.1 y)) y :=
    fun hz => MDifferentiableAt.prodMk_space ((hz.2.mdifferentiableAt (by simp)).const_smul (2 : ℝ))
      (hz.1.mdifferentiableAt (by simp))
  have h1 : (fun z => ((2 : ℝ) • (x + s • h).2 z, (x + s • h).1 z)) = fun z =>
      ((2 : ℝ) • x.2 z, x.1 z) + s • ((2 : ℝ) • h.2 z, h.1 z) :=
    funext fun z => by simp [smul_comm s]
  refine Prod.ext (congrFun h1 y) (funext fun i => ?_)
  exact (congrArg (fun f => frameDeriv e i f y) h1).trans ((frameDeriv_fun_add e i (hd hx)
    ((hd hh).const_smul s)).trans (congrArg _ (frameDeriv_const_smul i s (hd hh))))

/-- At the jet of `(2 Φ, a)` the Seiberg-Witten map is minus the gradient, with the spinor part
doubled. -/
theorem seibergWittenAt_doubledJet (u : (x : Y) → TangentSpace (𝓡 3) x)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (y : Y) :
    seibergWittenAt he u 0 y (doubledJet e x y) =
      (-((2 : ℝ) • (gradient he u (fun _ => 0) x).2 y), -(gradient he u (fun _ => 0) x).1 y) := by
  rw [doubledJet_eq hx]
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [seibergWittenAt, gradient, diracOperator, Pi.zero_apply, Prod.snd_zero, add_zero,
      smul_neg, neg_neg]
    exact dirac_smul he u y (x.1 y) 2 (x.2 y) fun i => frameDeriv e i x.2 y
  · simp only [seibergWittenAt, gradient, starCurvature, im_quadratic_eq_cliffordCLM, Pi.neg_apply]
    simp
    ring

end Jet

variable (e) in
/-- On smooth pairs the map `q` is the gradient of the function `f` for the scalar product of
fields. -/
def IsGradientOf (f : MonopoleFloer.Field Y → ℝ)
    (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop :=
  ∀ x h, IsSmoothField x → IsSmoothField h →
    HasDerivAt (fun s : ℝ => f (x + s • h)) (fieldInner e (q x) h) 0

/-- The derivative of a function with a gradient along a line. -/
theorem IsGradientOf.hasDerivAt_line {f : MonopoleFloer.Field Y → ℝ} (hf : IsGradientOf e f q)
    {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • h)) (fieldInner e (q (x + s • h)) h) s := by
  have h1 := hf _ _ (isSmoothField_add_smul hx hh s) hh
  rw [← sub_self s] at h1
  refine (h1.comp_sub_const s s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ => ?_)
  simp only [sub_smul]
  congr 1
  abel

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The density of the scalar product of two smooth families. -/
theorem contMDiff_fieldInner {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z w : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (hw : IsSmoothFamily w) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : P × Y =>
      ⟪(z p.1).2 p.2, (w p.1).2 p.2⟫ + (1 / 4) * ∑ k, (z p.1).1 p.2 k * (w p.1).1 p.2 k :=
  ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp (hz.2.prodMk_space hw.2)).add
    (contMDiff_const.mul (ContMDiff.sum fun k _ => (contMDiff_pi_space.1 hz.1 k).mul
      (contMDiff_pi_space.1 hw.1 k)))

include he in
/-- The scalar product of two smooth families. -/
theorem contDiff_fieldInner {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {z w : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) : ContDiff ℝ ∞ fun p => fieldInner e (z p) (w p) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have key := ParametricManifoldIntegral.contDiffOn_integral (μ := frameVolume e) (w := fun _ => 1)
    isOpen_univ continuous_const (contMDiff_fieldInner hz hw).contMDiffOn
  simpa only [fieldInner, one_smul, contDiffOn_univ] using key

include he in
/-- The derivative of the scalar product of a smooth map with a smooth field. -/
theorem hasDerivAt_fieldInner (hq : IsSmoothMap q) {x h k : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) (hk : IsSmoothField k) :
    HasDerivAt (fun s : ℝ => fieldInner e (q (x + s • h)) k)
      (fieldInner e (fieldDerivative q ![h] x) k) 0 := by
  have hz := hq.isSmoothFamily (isSmoothFamily_add_smul hx hh)
  refine (hasDerivAt_integral he (contMDiff_fieldInner hz (isSmoothFamily_const hk)) 0).congr_deriv
    (integral_congr_ae (ae_of_all _ fun y => ?_))
  have hc := contDiff_of_isSmoothFamily hz y
  have h1 : HasDerivAt (fun s : ℝ => (q (x + s • h)).1 y) ((fieldDerivative q ![h] x).1 y) 0 :=
    (hc.1.differentiable (by simp) 0).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (q (x + s • h)).2 y) ((fieldDerivative q ![h] x).2 y) 0 :=
    (hc.2.differentiable (by simp) 0).hasDerivAt
  have h3 := (h2.inner ℝ (hasDerivAt_const (0 : ℝ) (k.2 y))).add ((HasDerivAt.fun_sum
    fun j (_ : j ∈ Finset.univ) => (hasDerivAt_pi.1 h1 j).mul_const (k.1 y j)).const_mul (1 / 4))
  refine h3.deriv.trans ?_
  simp

include he in
/-- **The chain rule for a function with a gradient.** -/
theorem IsGradientOf.hasDerivAt_comp {f : MonopoleFloer.Field Y → ℝ} (hf : IsGradientOf e f q)
    (hq : IsSmoothMap q) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (t : ℝ) :
    HasDerivAt (fun s => f (z s)) (fieldInner e (q (z t)) (timeDeriv 1 z t)) t := by
  obtain ⟨w, hw, h1, h2⟩ := exists_isSmoothFamily_eq_add_smul (isSmoothFamily_shift hz t)
  simp only [timeDeriv_shift, zero_add] at h1 h2
  have hsm : ∀ {v : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily v → ∀ s, IsSmoothField (v s) :=
    fun hv s => by
      have h : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (s, y) :=
        contMDiff_const.prodMk contMDiff_id
      exact ⟨hv.1.comp h, hv.2.comp h⟩
  set A : ℝ × ℝ → ℝ := fun p => fieldInner e (q (z t + p.1 • w p.2)) (w p.2) with hA
  have hAc : Continuous A := by
    have hp1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ) × Y => p.1.1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp contMDiff_fst
    have hp2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : (ℝ × ℝ) × Y => (p.1.2, p.2) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have hW : IsSmoothFamily fun p : ℝ × ℝ => w p.2 := ⟨hw.1.comp hp2, hw.2.comp hp2⟩
    have hZ : IsSmoothFamily fun p : ℝ × ℝ => z t + p.1 • w p.2 :=
      ⟨((hsm hz t).1.comp contMDiff_snd).add (hp1.smul hW.1),
        ((hsm hz t).2.comp contMDiff_snd).add (hp1.smul hW.2)⟩
    exact (contDiff_fieldInner he (hq.isSmoothFamily hZ) hW).continuous
  -- the mean value theorem along the segment to each point of the path
  have hmean : ∀ s : ℝ, ∃ τ ∈ Ioo (0 : ℝ) 1, f (z (s + t)) - f (z t) = s * A (τ * s, s) := by
    intro s
    have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => f (z t + (τ * s) • w s)) (A (τ * s, s) * s) τ :=
      fun τ => HasDerivAt.comp (h₂ := fun σ : ℝ => f (z t + σ • w s)) (h := fun τ => τ * s) τ
        (hf.hasDerivAt_line (hsm hz t) (hsm hw s) (τ * s)) (hasDerivAt_mul_const s)
    obtain ⟨τ, hτ, h⟩ := exists_hasDerivAt_eq_slope _ _ one_pos
      (fun τ _ => (hd τ).continuousAt.continuousWithinAt) fun τ _ => hd τ
    refine ⟨τ, hτ, ?_⟩
    simp only [one_mul, zero_mul, zero_smul, add_zero, sub_zero, div_one, ← h1] at h
    rw [← h, mul_comm]
  choose τ hτ hm using hmean
  have h3 : HasDerivAt (fun s => f (z (s + t))) (A (0, 0)) 0 := by
    refine hasDerivAt_iff_tendsto_slope_zero.2 ?_
    have h4 : Filter.Tendsto (fun s : ℝ => (τ s * s, s)) (𝓝 0) (𝓝 (0, 0)) := by
      refine Filter.Tendsto.prodMk_nhds (squeeze_zero_norm (fun s => ?_) tendsto_norm_zero)
        Filter.tendsto_id
      rw [norm_mul, Real.norm_of_nonneg (hτ s).1.le]
      exact mul_le_of_le_one_left (norm_nonneg s) (hτ s).2.le
    refine (((hAc.tendsto (0, 0)).comp h4).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [zero_add, hm, smul_eq_mul, Function.comp_apply]
    rw [inv_mul_cancel_left₀ hs]
  rw [← sub_self t] at h3
  have h5 := h3.comp_sub_const t t
  simp only [sub_add_cancel] at h5
  simpa [hA, h2] using h5

include he in
/-- **The derivative of a gradient is symmetric.** -/
theorem IsGradientOf.fieldInner_fieldDerivative {f : MonopoleFloer.Field Y → ℝ}
    (hf : IsGradientOf e f q) (hq : IsSmoothMap q) {x h k : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) (hk : IsSmoothField k) :
    fieldInner e (fieldDerivative q ![h] x) k = fieldInner e (fieldDerivative q ![k] x) h := by
  set z : ℝ × ℝ → MonopoleFloer.Field Y := fun p => x + p.1 • h + p.2 • k with hz
  have hzs : IsSmoothFamily z := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ) × Y => p.1.1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ) × Y => p.1.2 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_fst
    exact ⟨((hx.1.comp contMDiff_snd).add (h1.smul (hh.1.comp contMDiff_snd))).add
        (h2.smul (hk.1.comp contMDiff_snd)),
      ((hx.2.comp contMDiff_snd).add (h1.smul (hh.2.comp contMDiff_snd))).add
        (h2.smul (hk.2.comp contMDiff_snd))⟩
  set G : MonopoleFloer.Field Y → ℝ × ℝ → ℝ := fun w p => fieldInner e (q (z p)) w with hG
  have hGs : ∀ w, IsSmoothField w → Differentiable ℝ (G w) := fun w hw =>
    (contDiff_fieldInner he (hq.isSmoothFamily hzs) (isSmoothFamily_const hw)).differentiable
      (by simp)
  -- the partial derivatives of the function
  have h1 : ∀ s t : ℝ, HasDerivAt (fun s => f (z (s, t))) (G h (s, t)) s := fun s t => by
    simpa only [hG, hz, add_right_comm x] using
      hf.hasDerivAt_line (isSmoothField_add_smul hx hk t) hh s
  have h2 : ∀ s t : ℝ, HasDerivAt (fun t => f (z (s, t))) (G k (s, t)) t := fun s t =>
    hf.hasDerivAt_line (isSmoothField_add_smul hx hh s) hk t
  have h3 : ∀ p, HasFDerivAt (fun p => f (z p))
      (G h p • ContinuousLinearMap.fst ℝ ℝ ℝ + G k p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p
    have hT := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
    have key := hasStrictFDerivAt_uncurry_coprod (u := p) (f := fun s t => f (z (s, t)))
      (f₁ := fun s t => ContinuousLinearMap.toSpanSingleton ℝ (G h (s, t)))
      (f₂ := fun s t => ContinuousLinearMap.toSpanSingleton ℝ (G k (s, t)))
      (Filter.Eventually.of_forall fun v => (h1 v.1 v.2).hasFDerivAt)
      (Filter.Eventually.of_forall fun v => (h2 v.1 v.2).hasFDerivAt)
      (hT.comp (hGs h hh).continuous).continuousAt (hT.comp (hGs k hk).continuous).continuousAt
    refine key.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change v.1 * G h p + v.2 * G k p = G h p * v.1 + G k p * v.2
    ring
  have h4 : HasFDerivAt
      (fun p => G h p • ContinuousLinearMap.fst ℝ ℝ ℝ + G k p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((fderiv ℝ (G h) 0).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (fderiv ℝ (G k) 0).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 :=
    ((hGs h hh 0).hasFDerivAt.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((hGs k hk 0).hasFDerivAt.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have h5 : fderiv ℝ (G k) 0 (1, 0) = fderiv ℝ (G h) 0 (0, 1) := by
    simpa using second_derivative_symmetric h3 h4 (1, 0) (0, 1)
  have h6 : HasDerivAt (fun s : ℝ => G k (s, 0)) (fderiv ℝ (G k) 0 (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => (s, (0 : ℝ))) (hGs k hk 0).hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _))
  have h7 : HasDerivAt (fun t : ℝ => G h (0, t)) (fderiv ℝ (G h) 0 (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => ((0 : ℝ), t)) (hGs h hh 0).hasFDerivAt
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id (0 : ℝ)))
  simp only [hG, hz, zero_smul, add_zero] at h6 h7
  rw [(hasDerivAt_fieldInner he hq hx hh hk).unique h6,
    (hasDerivAt_fieldInner he hq hx hk hh).unique h7]
  exact h5

variable [T2Space Y] (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The Chern-Simons-Dirac functional `-(1/8) ∫ (A - A₀) ∧ (F_A + F_{A₀}) + (1/2) ∫ ⟨D_A Φ, Φ⟩`. -/
def chernSimonsDirac (x : MonopoleFloer.Field Y) : ℝ :=
  -(1 / 8) * ∫ y, chernSimonsDiracDensity he u 0 y (doubledJet e x y) ∂frameVolume e

/-- **The gradient of the Chern-Simons-Dirac functional.** -/
theorem isGradientOf_chernSimonsDirac
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) :
    IsGradientOf e (chernSimonsDirac he u) (gradient he u fun _ => 0) := by
  intro x h hx hh
  have hdir := contMDiff_direction he u hu hu0
  have hpair : ∀ {z : MonopoleFloer.Field Y}, IsSmoothField z →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (fun y => ((2 : ℝ) • z.2 y, z.1 y)) := fun hz =>
    (((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz.2).prodMk_space hz.1
  have key := (hasDerivAt_integral_chernSimonsDiracDensity (η := 0) he (hdir.of_le (by simp))
    (direction_dotProduct_frameDeriv_of_unit hdir fun y => by
      simpa only [dotProduct, Fin.sum_univ_three, ← sq] using
        direction_sq_add_sq_add_sq he u (hu0 y)) (fun k => by simp)
    ((hpair hx).of_le (by simp)) ((hpair hh).of_le (by simp))).const_mul (-(1 / 4) : ℝ)
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    refine (congrArg (fun v => -(1 / 4) * configurationPairing v ((2 : ℝ) • h.2 y, h.1 y))
      (seibergWittenAt_doubledJet he u hx y)).trans ?_
    simp [configurationPairing, Quaternion.inner_def, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [chernSimonsDirac, doubledJet_add_smul hx hh]
    simp only [doubledJet]
    ring

end FurtherProofs.MonopoleKnot
