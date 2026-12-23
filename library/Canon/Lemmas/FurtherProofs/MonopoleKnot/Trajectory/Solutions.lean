/-
Solutions of the linear equation along a path of pairs, point by point.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.FlowPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugePaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Primitive

/-!
# Solutions along a path of pairs

The extended Hessian along a path of pairs gives a linear equation on paths of sections.  A solution
which is smooth in every order is a path `(ξ, h)` of functions and variations with
`ξ' = -S* h` and `h' = -D h - S ξ`, up to the right hand side.

## Main results

* `FurtherProofs.MonopoleKnot.IsJetScale.hasDerivAt_of_coe`: derivatives at each point.
* `FurtherProofs.MonopoleKnot.hasDerivAt_triple`: the equation for functions and variations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold MeasureTheory MonopoleFloer UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_nonneg jetNorm_clm_le)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- The derivatives of the components of a path of sections at a point. -/
theorem hasDerivAt_components {Y : Type*} {v : ℝ → Y → SpinorPair} {w : Y → SpinorPair} {t : ℝ}
    {y : Y} (h : HasDerivAt (fun s => v s y) (w y) t) :
    HasDerivAt (fun s => (extendedSection.symm (v s)).1 y) ((extendedSection.symm w).1 y) t ∧
      HasDerivAt (fun s => (extendedSection.symm (v s)).2.1 y) ((extendedSection.symm w).2.1 y) t ∧
        HasDerivAt (fun s => (extendedSection.symm (v s)).2.2 y)
          ((extendedSection.symm w).2.2 y) t := by
  have h1 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] W), HasDerivAt (fun s => B (extendedValue.symm (v s y)))
        (B (extendedValue.symm (w y))) t := fun B =>
    (B ∘L (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])).hasFDerivAt
      |>.comp_hasDerivAt t h
  exact ⟨h1 (.fst ℝ _ _), h1 (.fst ℝ _ _ ∘L .snd ℝ _ _), h1 (.snd ℝ _ _ ∘L .snd ℝ _ _)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- The derivative of a smooth family of sections in the mean is the derivative at each point. -/
theorem IsJetScale.hasDerivAt_of_coe {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] {T : Module.End ℝ (FrameFields e.isFrame P)} {hT : SolvableOperator T}
    (h : IsJetScale hT) {v : ℝ → FrameFields e.isFrame P}
    (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t)) {w : FrameFields e.isFrame P}
    {t : ℝ} (hd : HasDerivAt (fun s => (v s : Completion (FrameFields e.isFrame P)))
      (w : Completion (FrameFields e.isFrame P)) t) (y : Y) :
    HasDerivAt (fun s => v s y) (w y) t := by
  have hv' := FarTopology.InstantonClosed.contMDiff_timeDeriv hv
  have h1 := FarTopology.InstantonClosed.hasDerivAt_timePartial hv t
  have h2 := h.hasDerivAt_embed hv
    (v := .mk e.isFrame _ (FarTopology.InstantonClosed.contMDiff_slice hv' t)) h1 0
  simp only [SolvableOperator.embed_zero] at h2
  rw [← Completion.coe_injective _ (h2.unique hd)]
  exact h1 y

/-- **Convergence in every order** is smooth convergence. -/
theorem IsJetScale.tendsSmoothly [T2Space Y] [ConnectedSpace Y] {P : Type} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] {T : Module.End ℝ (FrameFields e.isFrame P)}
    {hT : SolvableOperator T} (h : IsJetScale hT) {l : Filter ℝ} {p : ℝ → FrameFields e.isFrame P}
    {x : FrameFields e.isFrame P}
    (hp : ∀ n, Tendsto (fun t => hT.embed n (p t)) l (𝓝 (hT.embed n x))) :
    TendsSmoothly e.toFun l (fun t => ⇑(p t)) ⇑x := fun w ε hε => by
  obtain ⟨n, C, hL⟩ := h.exists_evaluation w
  choose L hL hL' using hL
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hp n)).const_mul C
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const hε] with t ht y
  have h2 := hL' y (p t - x)
  rw [map_sub, hL, hL, map_sub] at h2
  exact h2.trans_lt ht

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The triples of a smooth family of sections. -/
theorem isSmoothFamily_triple {v : ℝ → Y → SpinorPair}
    (hv : FarTopology.InstantonClosed.IsSmoothFamily v) :
    FarTopology.InstantonClosed.IsSmoothFamily (fun t => (extendedSection.symm (v t)).1) ∧
      IsSmoothFamily fun t => (extendedSection.symm (v t)).2 :=
  isSmoothFamily_extendedSection_iff.1 (by simpa only [LinearEquiv.apply_symm_apply] using hv)

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Sections that converge smoothly are triples that converge smoothly. -/
theorem tendsSmoothly_triple {l : Filter ℝ} {p : ℝ → FrameFields e.isFrame SpinorPair}
    {x : FrameFields e.isFrame SpinorPair} (h : TendsSmoothly e.toFun l (fun t => ⇑(p t)) ⇑x) :
    TendsSmoothly e.toFun l (fun t => (extendedSection.symm (p t)).1) (extendedSection.symm x).1 ∧
      TendsToField e.toFun l (fun t => (extendedSection.symm (p t)).2)
        (extendedSection.symm x).2 := by
  have h1 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] W),
        TendsSmoothly e.toFun l (fun t y => B (extendedValue.symm (p t y)))
          fun y => B (extendedValue.symm (x y)) := fun B =>
    tendsSmoothly_clm_apply e.isFrame (fun t => (p t).contMDiff) x.contMDiff
      (A := fun _ => B ∘L (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ]))
      contMDiff_const h
  exact ⟨h1 (.fst ℝ _ _), h1 (.fst ℝ _ _ ∘L .snd ℝ _ _), h1 (.snd ℝ _ _ ∘L .snd ℝ _ _)⟩

/-- The norms of the components of a section are bounded by its jet norm. -/
theorem exists_norm_triple_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : FrameFields e.isFrame SpinorPair,
    jetNorm e.toFun k (extendedSection.symm v).1 ≤ C * jetNorm e.toFun k ⇑v ∧
      fieldNorm e.toFun k (extendedSection.symm v).2 ≤ C * jetNorm e.toFun k ⇑v := by
  set E := (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])
  have h1 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] W) (v : FrameFields e.isFrame SpinorPair),
        jetNorm e.toFun k (fun y => B (E (v y))) ≤ ‖B ∘L E‖ * jetNorm e.toFun k ⇑v := fun B v =>
    jetNorm_clm_le e.isFrame (B ∘L E) k v.contMDiff
  set A := fun i : Fin 3 => (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘L
    .fst ℝ _ ℍ[ℝ] ∘L .snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])
  set B := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L .snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])
  set D := ContinuousLinearMap.fst ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])
  refine ⟨‖D ∘L E‖ + (k + 1) * (‖B ∘L E‖ + ∑ i, ‖A i ∘L E‖), by positivity, fun v => ⟨?_, ?_⟩⟩
  · refine (h1 D v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (jetNorm_nonneg _ _))
  · refine (fieldNorm_le_jetNorm e.isFrame (isSmoothExtended_symm v.contMDiff).2 k).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _))
        (jetNorm_nonneg _ _)))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_mul, Finset.sum_mul]
    exact add_le_add (h1 B v) (Finset.sum_le_sum fun i _ => h1 (A i) v)

/-- The components of a decaying path of sections decay. -/
theorem IsJetScale.exists_norm_triple_le_exp
    {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T}
    (h : IsJetScale hT) {r : ℝ} (hr : 0 < r) {g : ℝ → FrameFields e.isFrame SpinorPair}
    (hg : g ∈ InstantonKnot.weightedPaths hT (-r) r) (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t,
      jetNorm e.toFun k (extendedSection.symm (g t)).1 ≤ A * Real.exp (-r * |t|) ∧
        fieldNorm e.toFun k (extendedSection.symm (g t)).2 ≤ A * Real.exp (-r * |t|) := by
  obtain ⟨A, hA, h1⟩ := exists_norm_triple_le (e := e) k
  obtain ⟨B, hB⟩ := h.exists_jetNorm_le k
  obtain ⟨C, hC, h2⟩ := exists_norm_embed_le_exp hr hg k
  have h3 : ∀ t, A * jetNorm e.toFun k ⇑(g t) ≤ A * (|B| * C) * Real.exp (-r * |t|) := fun t => by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hB _).trans (mul_le_mul (le_abs_self B) (h2 t) (norm_nonneg _)
      (abs_nonneg B))) hA
  exact ⟨A * (|B| * C), by positivity, fun t =>
    ⟨(h1 (g t)).1.trans (h3 t), (h1 (g t)).2.trans (h3 t)⟩⟩

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- **The equation for functions and variations** along a path `x` of pairs. -/
theorem hasDerivAt_triple (h : IsJetScale hT) (hq : IsSmoothMap q) {x : ℝ → MonopoleFloer.Field Y}
    (hx : ∀ t, IsSmoothField (x t)) {f v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t))
    (hs : InstantonKnot.SolvesPath (freeOperator (he := e.isFrame) hn)
      (fun t => pairTerm hn hq (pairSection e.isFrame (hx t))) f v) :
    (∀ t y, HasDerivAt (fun s => (extendedSection.symm (v s)).1 y)
      ((extendedSection.symm (f t)).1 y -
        orbitAdjoint e.isFrame u (x t) (extendedSection.symm (v t)).2 y) t) ∧
    ∀ t, timeDeriv 1 (fun s => (extendedSection.symm (v s)).2) t = (extendedSection.symm (f t)).2 -
      (fieldDerivative (gradient e.isFrame u q) ![(extendedSection.symm (v t)).2] (x t) +
        orbitDirection e.isFrame u (x t) (extendedSection.symm (v t)).1) := by
  set D : ℝ → Extended Y := fun t => extendedSection.symm (f t) -
    pairHessian e.isFrame u q (x t) (extendedSection.symm (v t)) with hD
  have h1 : ∀ t y, HasDerivAt (fun s => v s y) (extendedSection (D t) y) t := fun t y => by
    have h2 := h.hasDerivAt_of_coe hv (hs t) y
    rw [add_sub_assoc, ← LinearMap.sub_apply, freeOperator_sub_pairTerm] at h2
    refine h2.congr_deriv ?_
    rw [hD, map_sub, LinearEquiv.apply_symm_apply, LinearMap.neg_apply, ← sub_eq_add_neg]
    rfl
  have h2 := fun t y => hasDerivAt_components (h1 t y)
  simp only [LinearEquiv.symm_apply_apply] at h2
  refine ⟨fun t y => (h2 t y).1, fun t => ?_⟩
  rw [timeDeriv_one]
  exact Prod.ext (funext fun y => (h2 t y).2.1.deriv) (funext fun y => (h2 t y).2.2.deriv)

end FurtherProofs.MonopoleKnot
