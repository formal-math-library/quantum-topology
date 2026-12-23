/-
Operators on the sections over a slice which commute with Green operators up to terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EvolutionFredholm

/-!
# Operators on sections over slices

An operator which takes smooth sections over one slice to smooth sections over another one, and
which commutes with the operators of first order there up to a bounded term, also commutes with the
inverses of the evolution operators over the cylinders, up to such a term.

## Main result

* `FurtherProofs.InstantonKnot.hasCommutator_completion`: this commutator.
-/

open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace
open Manifold MeasureTheory Set UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {σ : Fin n → V →L[ℝ] V}
  {N' : Type} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N'] [T2Space N']
  [CompactSpace N'] [MeasurableSpace N'] [BorelSpace N'] {n' : ℕ} {T' : MetricFrame I N' n'}
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F' : MetricBundle T' V'} {σ' : Fin n' → V' →L[ℝ] V'}

/-- **Operators on sections over slices** which commute with the operators of first order up to a
bounded term. -/
theorem hasCommutator_completion (h : IsParallelSymbol F F σ)
    (hs : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (h' : IsParallelSymbol F' F' σ') (hs' : ∀ i p q, ⟪σ' i p, q⟫ = -⟪p, σ' i q⟫)
    (hcl' : ∀ i j p, σ' i (σ' j p) + σ' j (σ' i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {β' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
    (hβ : (F.evolution σ (.const ℝ β)).IsInvertible)
    {R : PathOperator (Completion (SmoothSection F))}
    {R' : PathOperator (Completion (SmoothSection F'))}
    (hR : ∀ K, R (F.sliceEquiv (F.evolution σ (.const ℝ β) K)) =
      F.sliceEquiv (F.cylinder.jetValue K))
    (hR' : ∀ K, R' (F'.sliceEquiv (F'.evolution σ' (.const ℝ β') K)) =
      F'.sliceEquiv (F'.cylinder.jetValue K))
    {x y : SmoothSection F →L[ℝ] SmoothSection F'}
    (hxy : ∀ s, h'.operator (x s) = x (h.operator s) + y s)
    (hx : ∀ u (hu : F.cylinder.IsSmooth u), F'.cylinder.IsSmooth fun p => x (hu.path p.1) p.2) :
    HasCommutator R R' x.completion
      (y.completion + β' ∘L x.completion - x.completion ∘L β) := fun g => by
  set X := x.completion
  set X' := y.completion + β' ∘L X - X ∘L β with hX'
  obtain ⟨g, rfl⟩ := F.sliceEquiv.surjective g
  obtain ⟨K, rfl⟩ := hβ.bijective.surjective g
  let G (K : F.cylinder.jets) := F.sliceEquiv (F.evolution σ (.const ℝ β) K)
  refine MetricBundle.jets_induction (P := fun K => X.compLpL 2 volume (R (G K)) -
    R' (X.compLpL 2 volume (G K)) = R' (X'.compLpL 2 volume (R (G K))))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun K u hc hu => ?_) K
  have hc' : HasCompactSupport fun p : ℝ × N' => x (hu.isSmooth.path p.1) p.2 := by
    refine .intro ((hc.isCompact.image continuous_fst).prod isCompact_univ) fun p hp => ?_
    have h0 : hu.isSmooth.path p.1 = 0 := DFunLike.ext _ _ fun y =>
      image_eq_zero_of_notMem_tsupport fun h => hp ⟨⟨_, h, rfl⟩, mem_univ _⟩
    rw [h0, map_zero]
    rfl
  obtain ⟨K', hK'⟩ := (hx u hu.isSmooth).exists_isJet hc'
  have h1 (t : ℝ) : hK'.isSmooth.cylinder_deriv_zero.path t =
      x (hu.isSmooth.cylinder_deriv_zero.path t) :=
    (hK'.isSmooth.hasDerivAt_path t).unique
      (x.hasFDerivAt.comp_hasDerivAt t (hu.isSmooth.hasDerivAt_path t))
  have h2 : X.compLpL 2 volume (F.sliceEquiv (F.cylinder.jetValue K)) =
      F'.sliceEquiv (F'.cylinder.jetValue K') := by
    refine Lp.ext ?_
    filter_upwards [X.coeFn_compLpL (p := 2) (F.sliceEquiv (F.cylinder.jetValue K)),
      hu.isSmooth.coeFn_sliceEquiv hu.fst_ae_eq, hK'.isSmooth.coeFn_sliceEquiv hK'.fst_ae_eq]
      with t h2 h3 h4
    exact h2.trans ((congrArg X h3).trans
      ((x.completion_apply_coe (hu.isSmooth.path t)).trans h4.symm))
  have h3 : F'.sliceEquiv (F'.evolution σ' (.const ℝ β') K') = X.compLpL 2 volume (G K) +
      X'.compLpL 2 volume (F.sliceEquiv (F.cylinder.jetValue K)) := by
    refine Lp.ext ?_
    filter_upwards [X.coeFn_compLpL (p := 2) (G K),
      X'.coeFn_compLpL (p := 2) (F.sliceEquiv (F.cylinder.jetValue K)),
      hu.isSmooth.coeFn_sliceEquiv (f := F.cylinder.jetValue K) hu.fst_ae_eq,
      h.coeFn_sliceEquiv_evolution (B := .const ℝ β) hs hcl hu,
      h'.coeFn_sliceEquiv_evolution (B := .const ℝ β') hs' hcl' hK',
      Lp.coeFn_add (X.compLpL 2 volume (G K))
        (X'.compLpL 2 volume (F.sliceEquiv (F.cylinder.jetValue K)))] with t h3 h4 h5 h6 h7 h8
    have h9 : hK'.isSmooth.path t = x (hu.isSmooth.path t) := rfl
    rw [h8, Pi.add_apply, h3, h4, h5, h6, h7, h1]
    simp only [h9, hX', X, hxy, BoundedContinuousFunction.const_apply, map_add, Completion.coe_add,
      ContinuousLinearMap.completion_apply_coe, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply]
    abel
  rw [hR, h2, ← hR' K', h3, map_add, add_sub_cancel_left]

end FurtherProofs.InstantonKnot
