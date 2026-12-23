/-
Operators of Dirac type on a cylinder as evolution operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderSymbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.TimeOperator

/-!
# Operators of Dirac type on a cylinder

A symmetric operator `D` of Dirac type on a closed orbifold gives the operator `d/dt + D` of Dirac
type on the cylinder.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_isCurvatureBound_cylinder`: the curvature of a
  bundle which comes from the slice is bounded.
* `FurtherProofs.Orbifold.IsParallelSymbol.isTimeOperator`: the operator on the cylinder.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (cylinderSymbol cylinderSymbol_succ isDiracSymbol_cylinderSymbol translate)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type} [TopologicalSpace N]
  [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V}

/-- The symbol on the cylinder is parallel. -/
theorem IsParallelSymbol.cylinder (h : IsParallelSymbol F F β) :
    IsParallelSymbol F.cylinder F.cylinder (cylinderSymbol β) :=
  InstantonKnot.IsParallelSymbol.cylinder h

variable [FiniteDimensional ℝ V]

/-- The curvature of a bundle which comes from the slice is bounded. -/
theorem MetricBundle.exists_isCurvatureBound_cylinder [CompactSpace N] (F : MetricBundle T V) :
    ∃ C, F.cylinder.IsCurvatureBound C := by
  obtain ⟨C, hC⟩ := F.cylinder.exists_norm_curvatureMap_le
    (isCompact_singleton.prod isCompact_univ : IsCompact (({0} : Set ℝ) ×ˢ univ))
  refine ⟨|C|, isCurvatureBound_of_curvatureMap (abs_nonneg C) fun p i j => ?_⟩
  have h1 : translate N (-p.1) p ∈ ({0} : Set ℝ) ×ˢ univ :=
    ⟨mem_singleton_iff.2 (add_neg_cancel p.1), mem_univ _⟩
  rw [(F.isIdentification_translate (-p.1)).curvatureMap_eq (mem_univ p)]
  exact (hC _ h1 i j).trans (le_abs_self C)

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace N]

/-- The operator on the slices in terms of the derivatives on the cylinder. -/
private theorem IsParallelSymbol.operator_path (h : IsParallelSymbol F F β) {u : ℝ × N → V}
    (hu : F.cylinder.IsSmooth u) (p : ℝ × N) :
    h.operator (hu.path p.1) p.2 = ∑ i : Fin n, β i (F.cylinder.deriv i.succ u p) := by
  rw [h.operator_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (β i) (MetricBundle.cylinder_deriv_succ (hu.isDiffAt p) i).symm

/-- **The operator `d/dt + D`** on the cylinder for an operator `D` of Dirac type. -/
theorem IsParallelSymbol.isTimeOperator [T2Space N] [MeasurableSpace N] [BorelSpace N]
    (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p) :
    IsTimeOperator (-h.operator) (F.cylinder.diracOperator (cylinderSymbol β) 0) where
  isSmooth hu := (h.isSmooth_operator_path hu).neg
  ae_eq {J u} hJ := by
    filter_upwards [hJ.coeFn_diracOperator (cylinderSymbol β)] with p hp
    have h1 : (-h.operator) (hJ.isSmooth.path p.1) p.2 =
        -(∑ i : Fin n, β i (F.cylinder.deriv i.succ u p)) :=
      congrArg _ (h.operator_path hJ.isSmooth p)
    rw [hp, Fin.sum_univ_succ, h1, sub_neg_eq_add]
    rfl
  exists_jet {f g} hfg := by
    obtain ⟨τ, hτ⟩ := T.exists_isEndSystem_cylinder
    obtain ⟨C, hC⟩ := F.exists_isCurvatureBound_cylinder
    have h1 : F.cylinder.IsWeakSolution (cylinderSymbol β) f g := fun u hu hc => by
      refine neg_eq_iff_eq_neg.1
        ((hfg u hu hc).symm.trans (integral_congr_ae (.of_forall fun p => ?_)))
      have h2 : (-h.operator) (hu.path p.1) p.2 =
          -(∑ i : Fin n, β i (F.cylinder.deriv i.succ u p)) := congrArg _ (h.operator_path hu p)
      simp only [h2, Fin.sum_univ_succ, cylinderSymbol_succ, hs, inner_add_right, inner_neg_right,
        inner_sum, Finset.sum_neg_distrib]
      rfl
    obtain ⟨J, hJ, hJ'⟩ := h1.exists_jet h.cylinder (isDiracSymbol_cylinderSymbol hs hcl)
      hτ.isExhaustion hC (Lp.memLp f) (Lp.memLp g)
    exact ⟨J, hJ.trans (Lp.toLp_coeFn f _), hJ'.trans (Lp.toLp_coeFn g _)⟩

end FurtherProofs.Orbifold
