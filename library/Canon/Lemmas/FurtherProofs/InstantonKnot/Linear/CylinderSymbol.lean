/-
Operators of Dirac type on a cylinder as evolution operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TimeOperator

/-!
# Operators of Dirac type on a cylinder

A symmetric operator `D` of Dirac type on a closed manifold gives the operator `d/dt + D` of Dirac
type on the cylinder.

## Main definition

* `FurtherProofs.InstantonKnot.cylinderSymbol β`: the symbol of the operator on the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isCurvatureBound_cylinder`: the curvature of a
  bundle which comes from the slice is bounded.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.isTimeOperator`: the operator on the cylinder.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {β : Fin n → V →L[ℝ] V}

/-- The symbol of the operator `d/dt + D` for an operator `D` with the symbol `β`. -/
def cylinderSymbol (β : Fin n → V →L[ℝ] V) : Fin (n + 1) → V →L[ℝ] V := Fin.cons (.id ℝ V) β

@[simp]
theorem cylinderSymbol_zero (β : Fin n → V →L[ℝ] V) : cylinderSymbol β 0 = .id ℝ V := rfl

@[simp]
theorem cylinderSymbol_succ (β : Fin n → V →L[ℝ] V) (i : Fin n) : cylinderSymbol β i.succ = β i :=
  rfl

/-- A skew symbol with the Clifford relations gives a symbol of Dirac type on the cylinder. -/
theorem isDiracSymbol_cylinderSymbol (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p) :
    PropertyP.IsDiracSymbol (cylinderSymbol β) where
  inner_add_inner i j p q := by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [two_mul]
    · simp [hs, (Fin.succ_ne_zero j).symm]
    · simp [hs]
    · have h1 := congrArg (⟪p, ·⟫) (hcl i j q)
      rw [inner_add_right, real_inner_smul_right] at h1
      simp only [cylinderSymbol_succ, hs, Fin.succ_inj]
      rw [← neg_add, h1]
      split_ifs <;> ring
  surjective i p := by
    refine Fin.cases ⟨p, rfl⟩ (fun i => ⟨-β i p, ?_⟩) i
    have h1 : (2 : ℝ) • β i (β i p) = (2 : ℝ) • -p := by rw [two_smul, hcl, if_pos rfl]; simp
    rw [cylinderSymbol_succ, map_neg, smul_right_injective V two_ne_zero h1, neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N n}
  {F : MetricBundle T V}

/-- The symbol on the cylinder is parallel. -/
theorem IsParallelSymbol.cylinder (h : IsParallelSymbol F F β) :
    IsParallelSymbol F.cylinder F.cylinder (cylinderSymbol β) where
  turn {k x} hk i p := by
    have h1 : T.cylinder.turn k x = cylinderTurn (T.turn k x.2) := rfl
    have h2 (v : V) : F.cylinder.turn k x v = F.turn k x.2 v := rfl
    rw [Fin.sum_univ_succ, h1]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa [h2] using h.turn hk i p
  form {k x} hk i j p := by
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · have h1 (v : V) : F.cylinder.form k 0 x v = 0 := rfl
      simp [h1, T.cylinder_connection_zero hk]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [T.cylinder_connection_right_zero hk]
      · have h1 (v : V) : F.cylinder.form k i.succ x v = F.form k i x.2 v := rfl
        simpa [h1, T.cylinder_connection_left_zero hk, T.cylinder_connection_succ hk] using
          h.form hk i j p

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

variable [MeasurableSpace E] [BorelSpace E] [T2Space N] [CompactSpace N]

/-- The operator on the slices in terms of the derivatives on the cylinder. -/
private theorem IsParallelSymbol.operator_path (h : IsParallelSymbol F F β) {u : ℝ × N → V}
    (hu : F.cylinder.IsSmooth u) (p : ℝ × N) :
    h.operator (hu.path p.1) p.2 = ∑ i : Fin n, β i (F.cylinder.deriv i.succ u p) := by
  rw [h.operator_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (β i) (MetricBundle.cylinder_deriv_succ (hu.isDiffAt p) i).symm

/-- **The operator `d/dt + D`** on the cylinder for an operator `D` of Dirac type. -/
theorem IsParallelSymbol.isTimeOperator [MeasurableSpace N] [BorelSpace N]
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

end FurtherProofs.InstantonKnot
