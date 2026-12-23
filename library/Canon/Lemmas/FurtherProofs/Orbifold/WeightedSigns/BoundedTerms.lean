/-
Evolution operators over the cylinder of an orbifold with any bounded term.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathPlancherel
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Solvable
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EvolutionFredholm

/-!
# Evolution operators which do not depend on the time

Let `D` be an operator of Dirac type over a closed orbifold and `B` a bounded operator on the square
integrable sections.  The operator `d/dt + D + B` over the cylinder is an isomorphism if it and its
adjoint are bounded below on paths with compact support.  This holds for `B - δ` for all small `δ`
except perhaps zero.

## Main definition

* `FurtherProofs.Orbifold.IsPathBelow`: lower bounds on paths.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.isInvertible_evolution_const`: isomorphisms.
* `FurtherProofs.Orbifold.IsParallelSymbol.eventually_isInvertible_evolution_sub_smul`: **small
  shifts** of any bounded term.
-/

open scoped BoundedContinuousFunction RealInnerProductSpace Topology
open Filter MeasureTheory UniformSpace Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open FarTopology.InstantonClosed.Cylinder (exists_eigenBasis)
open InstantonKnot (IsClear IsDiagonal countable_of_eigenvalues cylinderSymbol exists_isClear
  exists_forall_not_isEigenvalueAt isDiracSymbol_cylinderSymbol)

section Paths

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The operator `d/dt + D + B` is bounded below by `c` on the paths with compact support. -/
def IsPathBelow (D : End ℝ S) (B : Completion S →L[ℝ] Completion S) (c : ℝ) : Prop :=
  ∀ ⦃u u' : ℝ → S⦄, (∀ t, HasDerivAt u (u' t) t) → Continuous u' →
    (Continuous fun t => D (u t)) → HasCompactSupport u → c ^ 2 * ∫ t, ‖u t‖ ^ 2 ≤
      ∫ t, ‖((u' t + D (u t) : S) : Completion S) + B (u t)‖ ^ 2

/-- The lower bound for an operator with known eigenvectors. -/
private theorem isPathBelow_of_isClear {ι : Type*} [Countable ι]
    {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ} {D : End ℝ S}
    {B : Completion S →L[ℝ] Completion S} {c : ℝ} (h : IsClear b lam B c)
    (hD : ∀ u : S, IsDiagonal b lam u (D u)) : IsPathBelow D B c := by
  intro u u' hu hu' hDu hs
  have h1 : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have h2 : Continuous fun t => (u t : Completion S) := (Completion.continuous_coe S).comp h1
  have h3 := h.mul_integral_norm_sq_le (v := fun t => (u t : Completion S))
    (f := fun t => ((u' t + D (u t) : S) : Completion S) + B (u t)) (fun k t => ?_)
    (((Completion.continuous_coe S).comp (hu'.add hDu)).add (B.continuous.comp h2)) h2
      (hs.comp_left (g := ((↑) : S → Completion S)) Completion.coe_zero)
  · simpa only [Completion.norm_coe] using h3
  · refine ((innerSL ℝ (b k) ∘L Completion.toComplL).hasFDerivAt.comp_hasDerivAt t
      (hu t)).congr_deriv ?_
    have h4 := hD (u t) k
    simp only [ContinuousLinearMap.comp_apply, Completion.coe_toComplL, innerSL_apply_apply,
      Completion.coe_add, inner_sub_right, inner_add_right]
    linarith

/-- **Small shifts** of a bounded term are bounded below on paths, and so are the adjoints. -/
theorem eventually_exists_isPathBelow {D : End ℝ S} (hD : SpectralFlow.RegularOperator D)
    (B : Completion S →L[ℝ] Completion S) : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∃ c > 0,
      IsPathBelow D (B - δ • .id ℝ _) c ∧
        IsPathBelow (-D) (-ContinuousLinearMap.adjoint (B - δ • .id ℝ _)) c := by
  obtain ⟨ι, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hD
  obtain ⟨γ, hγ, h⟩ := exists_forall_not_isEigenvalueAt (b := b) hfin B
  have := countable_of_eigenvalues hfin
  have h1 (u : S) : IsDiagonal b lam u (D u) := fun k => by
    rw [← hb, Completion.inner_coe, Completion.inner_coe, ← hD.isSymmetric, he,
      real_inner_smul_left]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hγ)] with δ hδ hδγ
  obtain ⟨c, hc, h2⟩ := exists_isClear (b := b) hfin (isCompact_singleton (x := δ)) (B := B)
    fun m hm ω => by
      obtain rfl := Set.mem_singleton_iff.1 hm
      exact h m ω hδ (mem_ball_zero_iff.1 hδγ).le
  refine ⟨c, hc, isPathBelow_of_isClear (h2 δ rfl) h1,
    isPathBelow_of_isClear ((h2 δ rfl).adjoint hfin hc).neg fun u k => ?_⟩
  rw [LinearMap.neg_apply, Completion.coe_neg, inner_neg_right, h1 u k, Pi.neg_apply, neg_mul]

end Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V}

/-- The lower bound on jets with compact support. -/
private theorem IsPathBelow.mul_norm_jetValue_le {D : End ℝ (SmoothSection F)}
    {B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c : ℝ}
    (h₀ : IsPathBelow D B c) (hc : 0 ≤ c) {J : F.cylinder.jets} {u : ℝ × N → V}
    (hJ : F.cylinder.IsJet J.1 u) (hu : HasCompactSupport u)
    (hD : Continuous fun t => D (hJ.isSmooth.path t)) {f : Lp V 2 T.cylinder.volume}
    (hf : F.sliceEquiv f =ᵐ[volume] fun t => ((hJ.isSmooth.cylinder_deriv_zero.path t +
      D (hJ.isSmooth.path t) : SmoothSection F) : Completion (SmoothSection F)) +
        B (hJ.isSmooth.path t)) : c * ‖F.cylinder.jetValue J‖ ≤ ‖f‖ := by
  have h1 := h₀ hJ.isSmooth.hasDerivAt_path hJ.isSmooth.cylinder_deriv_zero.continuous_path hD
    (hJ.isSmooth.hasCompactSupport_path hu)
  have h2 := PropertyP.norm_sq_eq_integral (hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq)
  have h3 := PropertyP.norm_sq_eq_integral hf
  rw [F.sliceEquiv.norm_map] at h2 h3
  simp only [Completion.norm_coe] at h2
  refine (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg f) two_ne_zero).1 ?_
  exact (mul_pow _ _ _).trans_le ((congrArg (c ^ 2 * ·) h2).trans_le (h1.trans_eq h3.symm))

namespace IsParallelSymbol

variable (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  {B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
include h hs hcl

/-- **Evolution operators which do not depend on the time** are isomorphisms if they and their
adjoints are bounded below on paths. -/
theorem isInvertible_evolution_const [Nonempty N] {c : ℝ} (hc : 0 < c)
    (h₁ : IsPathBelow h.operator B c)
    (h₂ : IsPathBelow (-h.operator) (-ContinuousLinearMap.adjoint B) c) :
    (F.evolution β (.const ℝ B)).IsInvertible := by
  rw [evolution_eq]
  obtain ⟨K, hK⟩ := F.exists_isCurvatureBound_cylinder
  have h3 (J : F.cylinder.jets) (u : ℝ × N → V) (hJ : F.cylinder.IsJet J.1 u)
      (hu : HasCompactSupport u) : c * ‖F.cylinder.jetValue J‖ ≤
        ‖F.cylinder.diracOperator (cylinderSymbol β) (F.sliceTerm (.const ℝ B)) J‖ := by
    rw [MetricBundle.diracOperator_eq_add]
    exact h₁.mul_norm_jetValue_le hc.le hJ hu (h.isSmooth_operator_path hJ.isSmooth).continuous_path
      (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_diracOperator h hs hcl hJ))
  have h4 (J : F.cylinder.jets) (u : ℝ × N → V) (hJ : F.cylinder.IsJet J.1 u)
      (hu : HasCompactSupport u) : c * ‖F.cylinder.jetValue J‖ ≤
        ‖F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm (.const ℝ B)) J‖ := by
    rw [← norm_neg (F.cylinder.formalAdjoint _ _ J), neg_formalAdjoint_eq]
    exact h₂.mul_norm_jetValue_le hc.le hJ hu
      (h.isSmooth_operator_path hJ.isSmooth).neg.continuous_path
      (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_formalAdjoint h hs hJ))
  exact MetricBundle.isInvertible_diracOperator (h.cylinder.isFredholm
    (isDiracSymbol_cylinderSymbol hs hcl) hK (isExhaustion_sqrt T) hK isLayered_sliceTerm (R := 0)
    (fun J u hJ hu _ => (le_inv_mul_iff₀ hc).2 (h3 J u hJ hu)) fun J u hJ hu _ =>
      (le_inv_mul_iff₀ hc).2 (h4 J u hJ hu)) hc h3 h4

/-- **Small shifts** of any bounded term give isomorphisms over the cylinder. -/
theorem eventually_isInvertible_evolution_sub_smul [Nonempty N]
    (B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), (F.evolution β (.const ℝ (B - δ • .id ℝ _))).IsInvertible := by
  obtain ⟨_, _, h1⟩ := h.exists_isDirac hs hcl (h.isSymmetric_operator hs) (Y := 0)
    (fun k _ => contMDiffOn_const.congr fun u _ => map_zero (F.cover.turn k u))
    fun _ _ => (add_zero _).symm
  filter_upwards [eventually_exists_isPathBelow h1.solvableOperator.toRegularOperator B]
    with δ ⟨c, hc, h2, h3⟩
  exact h.isInvertible_evolution_const hs hcl hc h2 h3

end IsParallelSymbol

end FurtherProofs.Orbifold
