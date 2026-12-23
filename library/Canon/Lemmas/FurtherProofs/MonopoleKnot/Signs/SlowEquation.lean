/-
The operators that orient monopoles as equations on slow paths of sections.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# Equations on slow paths

The operators that orient monopoles act on slow paths of triples of a function, a one-form and a
spinor.  In the sections they are `d/dt - T + K(t)` with the free operator `T`, if the deformed
operators of the points of the path are `K(t) - T`.  So they are linear.

## Main results

* `FurtherProofs.MonopoleKnot.pathOperator_eq_iff`: the equation in the sections.
* `FurtherProofs.MonopoleKnot.isLinearMap_pathOperator`: the operators are linear.
* `FurtherProofs.MonopoleKnot.eq_zero_of_evalForms`: evaluations separate paths.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice
  hasDerivAt_timePartial)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (SolvesPath)

/-- The derivative of a path of triples in the sections. -/
theorem extendedSection_extendedTimeDeriv {Y : Type*} {v : ExtendedPath Y} {t : ℝ} {y : Y}
    {g : SpinorPair} (hg : HasDerivAt (fun s => extendedSection (v s) y) g t) :
    extendedSection (extendedTimeDeriv v t) y = g := by
  have h : HasDerivAt (fun s => ((v s).1 y, (v s).2.1 y, (v s).2.2 y))
      (extendedValue.symm g) t := by
    simpa [extendedSection_eq, Function.comp_def] using
      (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt
        t hg
  have h1 := (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivAt t h
  have h2 := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp_hasDerivAt t h
  have h3 := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt t h2
  have h4 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt t h2
  rw [extendedSection_eq, ← extendedValue.apply_symm_apply g]
  exact congrArg extendedValue (Prod.ext h1.deriv (Prod.ext (funext fun i =>
    (hasDerivAt_pi.1 h3 i).deriv) h4.deriv))

/-- Evaluations are linear. -/
theorem isLinearMap_of_mem_evalForms {Y : Type*} {l : ExtendedPath Y → ℝ} (hl : l ∈ evalForms Y) :
    IsLinearMap ℝ l := by
  obtain ⟨p, a, w, z, rfl⟩ := hl
  constructor
  · intro v v'
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, inner_add_right,
      Finset.sum_add_distrib]
    ring
  · intro c v
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right,
      mul_left_comm _ c, ← Finset.mul_sum, mul_add]

/-- Evaluations separate paths. -/
theorem eq_zero_of_evalForms {Y : Type*} {v : ExtendedPath Y} (h : ∀ l ∈ evalForms Y, l v = 0) :
    v = 0 := by
  refine funext fun t => Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y =>
    funext fun i => ?_) (funext fun y => ext_inner_left ℝ fun z => ?_))
  · simpa using h _ ⟨(t, y), 1, 0, 0, rfl⟩
  · simpa [Pi.single_apply] using h _ ⟨(t, y), 0, Pi.single i 1, 0, rfl⟩
  · simpa using h _ ⟨(t, y), 0, 0, z, rfl⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {δ : ℝ}

/-- The sections of a slow path are a smooth family. -/
theorem isSmoothFamily_slowSections (v : slowPaths Y δ) :
    FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(slowSections he δ v t) :=
  ((mem_range_slowSections_iff he δ).1 ⟨v, rfl⟩).1

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {K : ℝ → End ℝ (FrameFields he SpinorPair)} {γ : ℝ → BlownUp Y} {s : ℝ → ℝ}
  (hK : ∀ t (v : FrameFields he SpinorPair),
    extendedSection (deformedHessian he u q (s t) (γ t) (extendedSection.symm ⇑v)) =
      ⇑(K t v - freeOperator hn v))

include hu hu0 hK

/-- The values of the operator on a slow path. -/
private theorem exists_solvesPath (v : slowPaths Y δ) :
    ∃ f, SolvesPath (freeOperator hn) K f (slowSections he δ v) ∧
      ∀ t, extendedSection (pathOperator he u q γ s v t) = ⇑(f t) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hv := isSmoothFamily_slowSections (he := e.isFrame) v
  let g (t : ℝ) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (contMDiff_slice (contMDiff_timeDeriv hv) t)
  have hT := solvableOperator_freeOperator hu hu0 hn
  refine ⟨fun t => g t + (K t (slowSections e.isFrame δ v t) -
    freeOperator hn (slowSections e.isFrame δ v t)), fun t => ?_, fun t => ?_⟩
  · have h := (isJetScale_freeOperator hu hu0 hn hT).hasDerivAt_embed hv (v := g t)
      (hasDerivAt_timePartial hv t) 0
    simp only [hT.embed_zero] at h
    have h1 (a b c : FrameFields e.isFrame SpinorPair) : a = a + (b - c) + c - b := by abel
    exact h.congr_deriv (congrArg _ (h1 _ _ _))
  · rw [pathOperator, map_add, FrameFields.coe_add, ← hK, coe_slowSections,
      extendedSection.symm_apply_apply]
    exact congrArg (· + _) (funext fun y => extendedSection_extendedTimeDeriv
      (hasDerivAt_timePartial hv t y))

/-- **The equation of the operator** on slow paths in the sections. -/
theorem pathOperator_eq_iff (v w : slowPaths Y δ) : pathOperator he u q γ s v = w ↔
    SolvesPath (freeOperator hn) K (slowSections he δ w) (slowSections he δ v) := by
  obtain ⟨f, hf, hfv⟩ := exists_solvesPath hu hu0 hK v
  have h (t : ℝ) : pathOperator he u q γ s v t = w.1 t ↔ f t = slowSections he δ w t := by
    rw [← extendedSection.injective.eq_iff, hfv, ← coe_slowSections he]
    exact DFunLike.coe_injective.eq_iff
  refine ⟨fun h' => ?_, fun h' => funext fun t => (h t).2 (congrFun (hf.unique h') t)⟩
  rwa [← funext fun t => (h t).1 (congrFun h' t)]

/-- The operator is linear on slow paths. -/
theorem isLinearMap_pathOperator :
    IsLinearMap ℝ fun v : slowPaths Y δ => pathOperator he u q γ s v where
  map_add v w := by
    obtain ⟨f, hf, hfv⟩ := exists_solvesPath hu hu0 hK v
    obtain ⟨g, hg, hgw⟩ := exists_solvesPath hu hu0 hK w
    obtain ⟨k, hk, hkvw⟩ := exists_solvesPath hu hu0 hK (v + w)
    rw [map_add] at hk
    refine funext fun t => extendedSection.injective ?_
    rw [hkvw, hk.unique (hf.add hg), Pi.add_apply, Pi.add_apply, map_add, hfv, hgw]
    rfl
  map_smul c v := by
    obtain ⟨f, hf, hfv⟩ := exists_solvesPath hu hu0 hK v
    obtain ⟨k, hk, hkv⟩ := exists_solvesPath hu hu0 hK (c • v)
    rw [map_smul] at hk
    refine funext fun t => extendedSection.injective ?_
    rw [hkv, hk.unique (hf.smul c), Pi.smul_apply, Pi.smul_apply, map_smul, hfv]
    rfl

end FurtherProofs.MonopoleKnot
