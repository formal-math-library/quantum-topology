import Canon.Gauge.SUConnection
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Existence
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Connections on the trivial `SU(n)`-bundle

`Canon.IsSUConnection` and `Gauge.IsSUConnection` say of a one-form with values in complex `n × n`
matrices that it is a connection on the trivial `SU(n)`-bundle. A form of the first kind is a linear
map on each tangent space, one of the second kind an alternating map in one variable. On manifolds
of finite dimension the two kinds of forms correspond, and the two notions agree.

## Main results

* `existsUnique_form`: the correspondence of the forms.
* `isSUConnection_iff`: the two notions agree.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Set

set_option maxSynthPendingDepth 3

namespace Published3.Links.SUConnection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A matrix-valued one-form given by linear maps is that of exactly one form given by alternating
maps. -/
theorem existsUnique_form (A : Canon.MatrixOneForm I M n) :
    ∃! η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ,
      ∀ x v, η x ![v] = A x v := by
  refine ⟨fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E _ (0 : Fin 1)
    (LinearMap.toContinuousLinearMap (A x : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)), fun _ _ => rfl,
    fun η hη => funext fun x => ContinuousAlternatingMap.ext fun v => ?_⟩
  have hv : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [hv, hη]
  rfl

variable [IsManifold I ∞ M] [BoundarylessManifold I M]
  {A : Canon.MatrixOneForm I M n}
  {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}

/-- Smoothness of the two kinds of forms. -/
theorem isSmoothForm_iff (h : ∀ x v, η x ![v] = A x v) :
    Manifold.IsSmoothForm I η ↔ A.IsSmooth := by
  have hη : ∀ x₀ : M, ∀ y ∈ (extChartAt I x₀).target, ∀ v : E,
      Manifold.formInChartB I x₀ η y ![v] = A.pullback (extChartAt I x₀).symm y v := by
    intro x₀ y hy v
    rw [Canon.MatrixOneForm.pullback, ← h]
    refine (Manifold.formInChart_apply x₀ η y _).trans (congrArg _ (funext fun i => ?_))
    rw [Subsingleton.elim i 0]
    exact (DFunLike.congr_fun (Canon.mfderiv_extChartAt_symm hy) v).symm
  constructor
  · intro hs x₀ v i j
    let entry : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    let ev : (E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      ContinuousAlternatingMap.apply ℝ _ _ ![v]
    exact ((entry.comp ev).contDiff.comp_contDiffOn (hs x₀)).congr fun y hy =>
      congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) (hη x₀ y hy v).symm
  · intro hs x₀
    let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
      (F := Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)
    have hl : ContDiffOn ℝ ∞ (fun y => e.symm (Manifold.formInChartB I x₀ η y))
        (extChartAt I x₀).target := by
      refine contDiffOn_clm_apply.2 fun v => ?_
      have hsum : ContDiffOn ℝ ∞ (fun y => ∑ i, ∑ j, A.pullback (extChartAt I x₀).symm y v i j •
          Matrix.single i j (1 : ℂ)) (extChartAt I x₀).target :=
        ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hs x₀ v i j).smul_const _
      refine hsum.congr fun y hy => ?_
      have hv : e.symm (Manifold.formInChartB I x₀ η y) v =
          Manifold.formInChartB I x₀ η y ![v] :=
        congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
      rw [hv, hη x₀ y hy]
      conv_lhs => rw [Matrix.matrix_eq_sum_single (A.pullback _ y v)]
      simp [Matrix.smul_single]
    exact (e.toContinuousLinearEquiv.contDiff.comp_contDiffOn hl).congr fun y _ =>
      (e.apply_symm_apply _).symm

/-- The two notions of a connection on the trivial `SU(n)`-bundle agree. -/
theorem isSUConnection_iff (h : ∀ x v, η x ![v] = A x v) :
    Gauge.IsSUConnection I M n η ↔ Canon.IsSUConnection A := by
  constructor
  · rintro ⟨B, rfl⟩
    have hB := fun x v => (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).1
      (h x v ▸ B.mem_lieAlgebra' x ![v])
    exact ⟨fun x v => (hB x v).1, fun x v => (hB x v).2, (isSmoothForm_iff h).1 B.smooth'⟩
  · intro hA
    refine ⟨⟨η, (isSmoothForm_iff h).2 hA.contDiffOn, fun x v => ?_⟩, rfl⟩
    have hv : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [hv, h]
    exact (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).2
      ⟨hA.conjTranspose_eq_neg _ _, hA.trace_eq_zero _ _⟩

end Published3.Links.SUConnection
