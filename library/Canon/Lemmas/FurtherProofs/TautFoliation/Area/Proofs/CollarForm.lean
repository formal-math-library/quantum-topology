/-
An area form on the surface of a flow, with primitives along its circles.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Action
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Average
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.OrbitIntegral
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Reading

/-!
# The area form of a flow with a weight

Let `l` be a one-form on a closed three-manifold with a flow, and `g` a function which is zero near
the lower graph and one near the upper graph.  The integral of `dg ∧ l` along the orbits is a
one-form `η` on the surface of the orbits between the graphs, and `dη` is the integral of `dg ∧ dl`.
The integral of `(1 - g) l` along the orbits is a primitive of `η` along the circle of a saddle of
index one, that of `-g l` along the circle of a saddle of index two.  So the form `η` has the
actions which the integrals of `l` along the orbits between the saddles give.

## Main definitions

* `FurtherProofs.TautFoliation.IsWeight H l g`: what is asked of the function and the form.

## Main results

* `FurtherProofs.TautFoliation.IsWeight.extDeriv_lineAverage`
* `FurtherProofs.TautFoliation.FlowReading.exists_areaForm`
-/

open Set Filter Module Manifold HeegaardFloer FloerAnalysis
open GaugeAnalysis.ContactExistence (frame IsNonnegAt IsPositiveAt exists_positive_basis isNonnegAt_iff
  isPositiveAt_iff)
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {g : M.carrier → ℝ}

/-- The function `g` is zero near the lower and one near the upper graph of the flow `H`.  The form
`l` vanishes near the saddles, and the field lies in the kernel of `dl` on the orbits out of a
saddle of index one where `g` is not one, and on the orbits into a saddle of index two where `g` is
not zero. -/
structure IsWeight (H : LinearZeroFlow M)
    (l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (g : M.carrier → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g
  isSmoothForm : IsSmoothForm (𝓡 3) l
  low : ∀ x ∈ H.lowGraph, ∀ᶠ y in 𝓝 x, g y = 0
  high : ∀ x ∈ H.highGraph, ∀ᶠ y in 𝓝 x, g y = 1
  eq_zero_one : ∀ p ∈ H.zeros 1, ∀ᶠ x in 𝓝 p, l x = 0
  eq_zero_two : ∀ q ∈ H.zeros 2, ∀ᶠ x in 𝓝 q, l x = 0
  unstable : ∀ p ∈ H.zeros 1, ∀ x, Tendsto (fun t => H.flow t x) atBot (𝓝 p) → g x ≠ 1 →
    ∀ v, extDeriv (𝓡 3) l x ![H.field x, v] = 0
  stable : ∀ q ∈ H.zeros 2, ∀ x, Tendsto (fun t => H.flow t x) atTop (𝓝 q) → g x ≠ 0 →
    ∀ v, extDeriv (𝓡 3) l x ![H.field x, v] = 0

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {C : S × ℝ → M.carrier}

omit [RiemannSurface S] in
/-- The derivative along a closed curve. -/
theorem hasDerivAt_comp_curve {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {A : S → ℝ} {θ : ℝ}
    (hA : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) A (c (Circle.exp θ))) :
    HasDerivAt (fun θ : ℝ => A (c (Circle.exp θ)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) A (c (Circle.exp θ)) (velocity c (Circle.exp θ))) θ := by
  have h0 : Circle.exp θ * Circle.exp 0 = Circle.exp θ := by rw [Circle.exp_zero, mul_one]
  have hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => c (Circle.exp θ * Circle.exp u)) 0 := by
    have h := (hc.comp (contDiff_const.add contDiff_id).contMDiff :
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 ((fun θ : ℝ => c (Circle.exp θ)) ∘ fun u => θ + u))
    simp only [Function.comp_def, Circle.exp_add] at h
    exact h.mdifferentiable one_ne_zero 0
  rw [FloerAnalysis.MOV.velocity_eq_mfderiv hγ]
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) A (c (Circle.exp θ * Circle.exp 0)) := by rwa [h0]
  let L : ℝ →L[ℝ] ℝ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) A (c (Circle.exp θ * Circle.exp 0))).comp
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => c (Circle.exp θ * Circle.exp u)) 0)
  have h2 : HasFDerivAt (A ∘ fun u : ℝ => c (Circle.exp θ * Circle.exp u)) L (θ - θ) := by
    rw [sub_self]
    exact hasMFDerivAt_iff_hasFDerivAt.1 (h1.hasMFDerivAt.comp (0 : ℝ) hγ.hasMFDerivAt)
  have h3 : L 1 = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) A (c (Circle.exp θ))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => c (Circle.exp θ * Circle.exp u)) 0 (1 : ℝ)) :=
    congrArg (fun s : Circle => (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) A (c s))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => c (Circle.exp θ * Circle.exp u)) 0 (1 : ℝ))) h0
  rw [← h3]
  refine (h2.hasDerivAt.comp_sub_const θ θ).congr_of_eventuallyEq (.of_forall fun u => ?_)
  simp only [Function.comp_apply, ← Circle.exp_add, add_sub_cancel]

variable [CompactSpace S] (hC : IsFlowCollar ℂ H C) (hH : H.HasBranchesToExtrema)
  (h : IsWeight H l g)

include hC hH h

/-- From some time on the ends of the lines lie where the weight is constant. -/
theorem IsWeight.exists_time : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ x,
    (∀ᶠ y in 𝓝 (C (x, -T)), g y = 0) ∧ (∀ᶠ y in 𝓝 (C (x, T)), g y = 1) ∧
      (∀ p ∈ H.zeros 1, x ∈ comingFrom C p → l (C (x, -T)) = 0) ∧
        ∀ q ∈ H.zeros 2, x ∈ goingTo C q → l (C (x, T)) = 0 := by
  have hK : IsCompact (range fun x : S => C (x, 0)) :=
    isCompact_range (hC.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨T₁, h₁⟩ := LinearZeroFlow.exists_time_mapsTo_lowGraph hH
    (isOpen_setOfPred_eventually_nhds (p := fun y => g y = 0)) h.low hK (disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩
      exact (hC.mem_range_iff.1 (mem_range_self _)).2))
  obtain ⟨T₂, h₂⟩ := LinearZeroFlow.exists_time_mapsTo_highGraph hH
    (isOpen_setOfPred_eventually_nhds (p := fun y => g y = 1)) h.high hK (disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩
      exact (hC.mem_range_iff.1 (mem_range_self _)).1))
  have h₃ : ∀ᶠ T : ℝ in atTop, ∀ p ∈ H.zeros 1, ∀ x ∈ comingFrom C p, l (C (x, -T)) = 0 := by
    refine (H.zeros 1).eventually_all.2 fun p hp => ?_
    obtain ⟨a, -, har, ha⟩ := hC.exists_circle hH hp
    filter_upwards [tendsto_neg_atTop_atBot.eventually (ha _ (h.eq_zero_one p hp))] with T hT x hx
    obtain ⟨u, rfl⟩ := har.ge hx
    exact hT u
  have h₄ : ∀ᶠ T : ℝ in atTop, ∀ q ∈ H.zeros 2, ∀ x ∈ goingTo C q, l (C (x, T)) = 0 := by
    refine (H.zeros 2).eventually_all.2 fun q hq => ?_
    have hq' : q ∈ H.reverse.zeros 1 := (H.reverse_zeros (show 1 ≤ 3 by omega)).symm ▸ hq
    obtain ⟨a, -, har, ha⟩ := hC.reverse.exists_circle hH.reverse hq'
    filter_upwards [tendsto_neg_atTop_atBot.eventually (ha _ (h.eq_zero_two q hq))] with T hT x hx
    obtain ⟨u, rfl⟩ := har.ge ((comingFrom_timeReversed q).ge hx)
    exact (congrArg (fun t => l (C (a u, t)) = 0) (neg_neg T)).mp (hT u)
  obtain ⟨T₃, hT₃⟩ := (h₃.and h₄).exists_forall_of_atTop
  refine ⟨max (max T₁ T₂) (max T₃ 0), (le_max_right _ _).trans (le_max_right _ _), fun T hT x => ?_⟩
  obtain ⟨⟨hT₁, hT₂⟩, hT', -⟩ := (max_le_iff.1 hT).imp max_le_iff.1 max_le_iff.1
  refine ⟨?_, ?_, fun p hp hx => (hT₃ T hT').1 p hp x hx, fun q hq hx => (hT₃ T hT').2 q hq x hx⟩
  · have := h₁ T hT₁ ⟨x, rfl⟩
    rwa [hC.flow_eq] at this
  · have := h₂ T hT₂ ⟨x, rfl⟩
    rwa [hC.flow_eq] at this

omit [CompactSpace S] hH

variable (l C) in
/-- The form `l` on the collar. -/
def collarForm : (p : S × ℝ) → TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) p [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C l

omit hC h [RiemannSurface S] in
/-- The value of the form on the collar. -/
theorem collarForm_apply (p : S × ℝ) (u : ℂ × ℝ) : collarForm l C p (fun _ => u) =
    l (C p) fun _ => mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C p u := rfl

/-- The derivative of the form on the collar in the direction of the line. -/
theorem IsWeight.extDeriv_collarForm (x : S) (t : ℝ) (v : ℂ) :
    extDeriv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (collarForm l C) (x, t) ![((0, 1) : ℂ × ℝ), ((v, 0) : ℂ × ℝ)] =
      extDeriv (𝓡 3) l (C (x, t)) ![H.field (C (x, t)),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (x, t) ((v, 0) : ℂ × ℝ)] := by
  rw [collarForm, extDeriv_pullback h.isSmoothForm hC.isLocalDiffeomorph.contMDiff, pullback_apply]
  refine congrArg (extDeriv (𝓡 3) l (C (x, t))) (funext fun i => ?_)
  fin_cases i
  · exact (hC.mfderiv_vertical x t 1).trans (one_smul ℝ _)
  · rfl

/-- The action weighted by `1 - g` has the averaged form as its differential at the points whose
orbits come from a saddle. -/
theorem IsWeight.mfderiv_low {x : S} {T : ℝ} (h0 : l (C (x, -T)) = 0) (h1 : g (C (x, T)) = 1)
    {p : M.carrier} (hp : p ∈ H.zeros 1) (hx : x ∈ comingFrom C p) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (weightedAction (fun z => 1 - g (C z)) (collarForm l C) T) x v =
      lineAverage (g ∘ C) (collarForm l C) T x fun _ => v := by
  have hCs := hC.isLocalDiffeomorph.contMDiff
  have hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) := h.contMDiff.comp hCs
  have hl : IsSmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (collarForm l C) := h.isSmoothForm.pullback hCs
  have hg' : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun z => 1 - g (C z) :=
    contMDiff_const.sub hg
  have h2 : lineAverage (fun z => 1 - g (C z)) (collarForm l C) T x =
    -lineAverage (g ∘ C) (collarForm l C) T x := lineAverage_one_sub hg x
  have h3 : ∫ t in -T..T, (1 - g (C (x, t))) *
      extDeriv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (collarForm l C) (x, t)
        ![((0, 1) : ℂ × ℝ), ((v, 0) : ℂ × ℝ)] = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t _ => ?_).trans
      intervalIntegral.integral_zero
    by_cases hgt : g (C (x, t)) = 1
    · simp only [hgt, sub_self, zero_mul]
    · refine mul_eq_zero_of_right _ ((h.extDeriv_collarForm hC x t v).trans ?_)
      exact h.unstable p hp _ (hC.tendsto_atBot_iff.2 hx) hgt _
  have h4 : (1 - g (C (x, T))) * collarForm l C (x, T) (fun _ => ((v, 0) : ℂ × ℝ)) = 0 := by
    rw [h1, sub_self, zero_mul]
  have h5 : (1 - g (C (x, -T))) * collarForm l C (x, -T) (fun _ => ((v, 0) : ℂ × ℝ)) = 0 := by
    rw [collarForm_apply, h0]
    exact mul_zero _
  refine (mfderiv_weightedAction hg' hl x v).trans ?_
  rw [h2, h3, h4, h5]
  have key : ∀ a : ℝ, 0 - 0 - -a - 0 = a := fun a => by ring
  exact key _

/-- The action weighted by `g` has the opposite of the averaged form as its differential at the
points whose orbits go to a saddle. -/
theorem IsWeight.mfderiv_high {x : S} {T : ℝ} (h0 : g (C (x, -T)) = 0) (h1 : l (C (x, T)) = 0)
    {q : M.carrier} (hq : q ∈ H.zeros 2) (hx : x ∈ goingTo C q) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (weightedAction (g ∘ C) (collarForm l C) T) x v =
      -lineAverage (g ∘ C) (collarForm l C) T x fun _ => v := by
  have hCs := hC.isLocalDiffeomorph.contMDiff
  have h3 : ∫ t in -T..T, g (C (x, t)) *
      extDeriv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (collarForm l C) (x, t)
        ![((0, 1) : ℂ × ℝ), ((v, 0) : ℂ × ℝ)] = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t _ => ?_).trans
      intervalIntegral.integral_zero
    by_cases hgt : g (C (x, t)) = 0
    · simp only [hgt, zero_mul]
    · refine mul_eq_zero_of_right _ ((h.extDeriv_collarForm hC x t v).trans ?_)
      exact h.stable q hq _ (hC.tendsto_atTop_iff.2 hx) hgt _
  have h4 : g (C (x, T)) * collarForm l C (x, T) (fun _ => ((v, 0) : ℂ × ℝ)) = 0 := by
    rw [collarForm_apply, h1]
    exact mul_zero _
  have h5 : g (C (x, -T)) * collarForm l C (x, -T) (fun _ => ((v, 0) : ℂ × ℝ)) = 0 := by
    rw [h0, zero_mul]
  refine (mfderiv_weightedAction (h.contMDiff.comp hCs) (h.isSmoothForm.pullback hCs) x v).trans ?_
  have key : ∀ {a b i s : ℝ}, a = 0 → b = 0 → i = 0 → a - b - s - i = -s := fun h h' h'' => by
    rw [h, h', h'']
    ring
  exact key h4 h5 h3

variable (g l C) in
/-- The value of `dg ∧ dl` on the direction of the line and the frame of the surface. -/
def lineDensity (x : S) (t : ℝ) : ℝ :=
  pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
    (differential (𝓡 3) g) (extDeriv (𝓡 3) l)) (x, t)
      ![((0, 1) : ℂ × ℝ), ((1, 0) : ℂ × ℝ), ((Complex.I, 0) : ℂ × ℝ)]

/-- The density is continuous along the lines. -/
theorem IsWeight.continuous_lineDensity (x : S) : Continuous (lineDensity l g C x) := by
  refine ((ContinuousAlternatingMap.apply ℝ ℂ ℝ ![(1 : ℂ), Complex.I]).continuous.comp
    (continuous_timeInsertion (((h.isSmoothForm.extDeriv.differential_wedge h.contMDiff).pullback
      hC.isLocalDiffeomorph.contMDiff).isSmoothFormOn (univ ×ˢ univ)) (mem_univ x))).congr
        fun t => congrArg (pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C _ (x, t)) (funext fun i => ?_)
  fin_cases i <;> rfl

omit hC h [RiemannSurface S] in
/-- The density vanishes where the weight is constant. -/
theorem lineDensity_eq_zero {x : S} {t r : ℝ} (hr : ∀ᶠ y in 𝓝 (C (x, t)), g y = r) :
    lineDensity l g C x t = 0 := by
  rw [lineDensity, pullback_apply, differential_wedge_eq_zero
    ((hasMFDerivAt_const r _).congr_of_eventuallyEq hr)]
  rfl

/-- **The derivative of the averaged form** is the integral along the lines of `dg ∧ dl`. -/
theorem IsWeight.extDeriv_lineAverage {x : S} {T : ℝ} (h0 : ∀ᶠ y in 𝓝 (C (x, -T)), g y = 0)
    (h1 : ∀ᶠ y in 𝓝 (C (x, T)), g y = 1) :
    extDeriv 𝓘(ℝ, ℂ) (lineAverage (g ∘ C) (collarForm l C) T) x ![(1 : ℂ), Complex.I] =
      ∫ t in -T..T, lineDensity l g C x t := by
  have hCs := hC.isLocalDiffeomorph.contMDiff
  have hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) := h.contMDiff.comp hCs
  have hl : IsSmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (collarForm l C) := h.isSmoothForm.pullback hCs
  have hconst : ∀ {t r : ℝ}, (∀ᶠ y in 𝓝 (C (x, t)), g y = r) →
      HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ) (g ∘ C) (x, t) 0 := fun {t r} hr =>
    (hasMFDerivAt_const r _).congr_of_eventuallyEq (hCs.continuous.continuousAt.eventually hr)
  have hpull : wedgeOne (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
      (differential (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (g ∘ C))
      (extDeriv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (collarForm l C)) =
        pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
          (differential (𝓡 3) g) (extDeriv (𝓡 3) l)) := by
    have hd : differential (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (g ∘ C) =
        pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (differential (𝓡 3) g) :=
      extDeriv_pullback (isSmoothForm_functionForm h.contMDiff) hCs
    rw [pullback_wedgeOne, ← extDeriv_pullback h.isSmoothForm hCs, ← hd]
    rfl
  rw [FurtherProofs.TautFoliation.extDeriv_lineAverage hg hl (hconst h0) (hconst h1), hpull]
  refine (timeIntegral_apply (((h.isSmoothForm.extDeriv.differential_wedge h.contMDiff).pullback
    hCs).isSmoothFormOn (univ ×ˢ univ)) (mem_univ x) ![(1 : ℂ), Complex.I]).trans
      (intervalIntegral.integral_congr fun t _ => congrArg
        (pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C _ (x, t)) (funext fun i => ?_))
  fin_cases i <;> rfl

omit hC h in
/-- On the surface of a positive collar the direction of the line and a positive frame form a
positive frame. -/
theorem IsPositiveCollar.exists_pos (hC : IsPositiveCollar C) (x : S) (t : ℝ)
    {b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (C (x, t)))}
    (h₀ : b₀.orientation = (Manifold.Orientation.ofOther M.orientation).toFun (C (x, t))) :
    ∃ c : ℝ, 0 < c ∧ ∀ Ω : (y : M.carrier) → TangentSpace (𝓡 3) y [⋀^Fin 3]→L[ℝ] ℝ,
      Ω (C (x, t)) ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (x, t) ((0, 1) : ℂ × ℝ),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (x, t) ((1, 0) : ℂ × ℝ),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (x, t) ((Complex.I, 0) : ℂ × ℝ)] =
          c * Ω (C (x, t)) (frame b₀) := by
  obtain ⟨oS, hoS, hpres⟩ := hC
  obtain ⟨L, hL, hLo⟩ := hpres (x, t)
  have hn : finrank ℝ (ℂ × ℝ) = 3 := by simp
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rw [Diag.prod_orientation_eq hoS (fun _ => rfl) hn] at hLo
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := b₀
  let dC : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) C (x, t)
  set b3 : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b.reindex (finCongr hn') with hb3
  have hb : b = b3.reindex (finCongr hn'.symm) := by
    apply Basis.eq_of_apply_eq
    intro i
    simp [hb3]
  have hpos := (Manifold.reindex_map_orientation_eq_iff hn hn' L.finrank_eq
    ((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv) b3 L).1
    (hLo.trans (h₀.symm.trans (congrArg Basis.orientation hb)))
  have hfun : (fun i => L (((Complex.basisOneI.prod
      (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv) i)) =
      (![dC (1, 0), dC (Complex.I, 0), dC (0, 1)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) := by
    have hL' : ∀ (i : Fin 2 ⊕ Fin 1) (v : ℂ × ℝ), Sum.elim (LinearMap.inl ℝ ℂ ℝ ∘ Complex.basisOneI)
        (LinearMap.inr ℝ ℂ ℝ ∘ Basis.singleton (Fin 1) ℝ) i = v →
        L (((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv)
          (finSumFinEquiv i)) = dC v := fun i v hv =>
      (hL _).trans (by
        rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply, hv]
        rfl)
    funext i
    fin_cases i
    · exact hL' (.inl 0) _ (by simp)
    · exact hL' (.inl 1) _ (by simp)
    · exact hL' (.inr 0) _ (by simp)
  set w : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![dC (0, 1), dC (1, 0), dC (Complex.I, 0)] with hw
  have hrot : (![dC (1, 0), dC (Complex.I, 0), dC (0, 1)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      w ∘ finRotate 3 := by
    funext i
    fin_cases i <;> rfl
  have hdet : b3.det (w ∘ finRotate 3) = b3.det w := by
    rw [AlternatingMap.map_perm, sign_finRotate, neg_one_sq, one_smul]
  replace hpos := hpos.trans_eq ((congrArg (fun f : Fin 3 → EuclideanSpace ℝ (Fin 3) => b3.det f)
    (hfun.trans hrot)).trans hdet)
  refine ⟨b3.det w, hpos, fun Ω => ?_⟩
  have h1 := DFunLike.congr_fun ((Ω (C (x, t))).toAlternatingMap.eq_smul_basis_det b3) w
  rw [AlternatingMap.smul_apply, smul_eq_mul, mul_comm] at h1
  refine h1.trans (congrArg (b3.det w * ·) (congrArg (Ω (C (x, t))) (funext fun i => ?_)))
  exact (Basis.reindex_apply _ _ _).trans rfl

omit hC h in
/-- On a positive collar the density has the sign of the form `dg ∧ dl`. -/
theorem IsPositiveCollar.sign_iff (hC : IsPositiveCollar C) (x : S) (t : ℝ) :
    (IsNonnegAt (Manifold.Orientation.ofOther M.orientation) (wedgeOne (𝓡 3)
      (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡 3) g) (extDeriv (𝓡 3) l)) (C (x, t)) ↔
        0 ≤ lineDensity l g C x t) ∧
    (IsPositiveAt (Manifold.Orientation.ofOther M.orientation) (wedgeOne (𝓡 3)
      (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡 3) g) (extDeriv (𝓡 3) l)) (C (x, t)) ↔
        0 < lineDensity l g C x t) := by
  obtain ⟨b₀, h₀⟩ :=
    exists_positive_basis (Manifold.Orientation.ofOther M.orientation) (C (x, t))
  obtain ⟨c, hc, he⟩ := hC.exists_pos x t h₀
  have h1 : lineDensity l g C x t = c * wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (differential (𝓡 3) g) (extDeriv (𝓡 3) l) (C (x, t)) (frame b₀) := by
    rw [← he, lineDensity, pullback_apply]
    refine congrArg (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡 3) g)
      (extDeriv (𝓡 3) l) (C (x, t))) (funext fun i => ?_)
    fin_cases i <;> rfl
  rw [h1, isNonnegAt_iff _ h₀, isPositiveAt_iff _ h₀]
  exact ⟨(mul_nonneg_iff_of_pos_left hc).symm, (mul_pos_iff_of_pos_left hc).symm⟩

end

variable {D : PointedDiagram}

/-- **The area form of a flow with a weight**, on the surface of a diagram read off from the flow:
it has primitives along the circles, whose difference at a common point is the integral of `l` along
the orbit.  It is non-negative at the orbits where `dg ∧ dl` is non-negative. -/
theorem FlowReading.exists_areaForm (R : FlowReading H D) (hH : H.HasBranchesToExtrema)
    (h : IsWeight H l g) :
    ∃ (η : (x : D.Surface) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) (A B : D.Surface → ℝ),
      IsSmoothForm 𝓘(ℝ, ℂ) η ∧ IsPrimitiveAlong D.lower η A ∧ IsPrimitiveAlong D.upper η B ∧
      (∀ p ∈ H.zeros 1, ∀ q ∈ H.zeros 2, ∀ x ∈ comingFrom R.collar p, x ∈ goingTo R.collar q →
        A x - B x = orbitIntegral H l (R.collar (x, 0))) ∧
      ∀ x, (∀ t, IsNonnegAt (Manifold.Orientation.ofOther M.orientation)
          (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡 3) g)
            (extDeriv (𝓡 3) l)) (R.collar (x, t))) →
        0 ≤ extDeriv 𝓘(ℝ, ℂ) η x ![(1 : ℂ), Complex.I] ∧
        ((∃ t, IsPositiveAt (Manifold.Orientation.ofOther M.orientation)
          (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡 3) g)
            (extDeriv (𝓡 3) l)) (R.collar (x, t))) →
          0 < extDeriv 𝓘(ℝ, ℂ) η x ![(1 : ℂ), Complex.I]) := by
  have hC := R.isFlowCollar
  set C := R.collar
  have hCs := hC.isLocalDiffeomorph.contMDiff
  have hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) := h.contMDiff.comp hCs
  have hl : IsSmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (collarForm l C) := h.isSmoothForm.pullback hCs
  have hg' : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun z => 1 - g (C z) :=
    contMDiff_const.sub hg
  obtain ⟨T, h0T, hT⟩ := h.exists_time hC hH
  refine ⟨lineAverage (g ∘ C) (collarForm l C) T,
    weightedAction (fun z => 1 - g (C z)) (collarForm l C) T,
    fun x => -weightedAction (g ∘ C) (collarForm l C) T x,
    isSmoothForm_lineAverage hg hl, fun k θ => ?_, fun k θ => ?_, fun p hp q hq x hxp hxq => ?_,
    fun x hx => ?_⟩
  · have hA := hasDerivAt_comp_curve (D.isCurveFamily_lower.contMDiff k) (θ := θ)
      ((contMDiff_weightedAction (T := T) hg' hl).mdifferentiable (by simp) _)
    have hk : D.lower k (Circle.exp θ) ∈ comingFrom C (R.lowIndex k) :=
      R.range_lower k ▸ mem_range_self _
    obtain ⟨-, h1, h2, -⟩ := hT T le_rfl (D.lower k (Circle.exp θ))
    rwa [h.mfderiv_low hC (h2 _ (R.lowIndex k).2 hk) h1.self_of_nhds (R.lowIndex k).2 hk] at hA
  · have hB := hasDerivAt_comp_curve (D.isCurveFamily_upper.contMDiff k) (θ := θ)
      ((contMDiff_weightedAction (T := T) hg hl).mdifferentiable (by simp) _)
    have hk : D.upper k (Circle.exp θ) ∈ goingTo C (R.highIndex k) :=
      R.range_upper k ▸ mem_range_self _
    obtain ⟨h1, -, -, h2⟩ := hT T le_rfl (D.upper k (Circle.exp θ))
    rw [h.mfderiv_high hC h1.self_of_nhds (h2 _ (R.highIndex k).2 hk) (R.highIndex k).2 hk] at hB
    exact hB.neg.congr_deriv (neg_neg (G := ℝ) _)
  · refine (sub_neg_eq_add _ _).trans ((weightedAction_add hg hl x).trans
      ((intervalIntegral.integral_congr fun t _ => ?_).trans
        (intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_)))
    · refine (congrArg (l (C (x, t))) (funext fun i => ?_)).trans
        (congrArg (fun y => l y ![H.field y]) (hC.flow_eq x t).symm)
      rw [Subsingleton.elim i 0]
      exact (hC.mfderiv_vertical x t 1).trans (one_smul ℝ _)
    · refine by_contra fun hn => ht ?_
      have h0 : l (C (x, t)) = 0 := by
        rcases not_and_or.1 hn with hn | hn
        · exact neg_neg t ▸ (hT (-t) (le_neg_of_le_neg (not_lt.1 hn)) x).2.2.1 p hp hxp
        · exact (hT t (not_le.1 hn).le x).2.2.2 q hq hxq
      rw [← hC.flow_eq] at h0
      exact DFunLike.congr_fun h0 _
  · obtain ⟨h0, h1, -, -⟩ := hT T le_rfl x
    rw [h.extDeriv_lineAverage hC h0 h1]
    have hpos := fun t => (R.isPositive.sign_iff x t).1.1 (hx t)
    refine ⟨intervalIntegral.integral_nonneg (neg_le_self h0T) fun t _ => hpos t,
      fun ⟨t, ht⟩ => ?_⟩
    have ht' := (R.isPositive.sign_iff x t).2.1 ht
    have hlt : |t| < T := lt_of_not_ge fun hle => ht'.ne' (by
      rcases le_abs.1 hle with h' | h'
      · exact lineDensity_eq_zero (hT t h' x).2.1
      · exact lineDensity_eq_zero (neg_neg t ▸ (hT (-t) h' x).1))
    exact intervalIntegral.integral_pos (neg_lt_self ((abs_nonneg t).trans_lt hlt))
      (h.continuous_lineDensity hC x).continuousOn (fun t _ => hpos t)
      ⟨t, ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩, ht'⟩

end FurtherProofs.TautFoliation

end
