/-
The curvature of connections that correspond under a change of frames; isomorphic marked
connections are flat, or critical for the zero perturbation, together.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Canon.Lemmas.GaugeAnalysis.WebCritical
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra

/-!
# Covariance of the curvature

If rotations `τ` of the frames carry the connection `B` to `B'` then `F(B') τ = τ F(B)`.  Hence
flatness, and criticality for the zero perturbation, are properties of a class of isomorphic
marked connections.

## Main results

* `GaugeAnalysis.curvature_mul_of_carries`: `F(B') τ = τ F(B)` at the points of the charts.
* `GaugeAnalysis.mem_criticalSet_nil_iff_of_isIso`: isomorphic marked connections are critical for the
  zero perturbation together.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ}

/-- Mixed partial derivatives commute. -/
theorem pderiv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Coord n → F}
    {x : Coord n} (hf : ContDiffAt ℝ ∞ f x) (μ ν : Fin n) :
    pderiv μ (pderiv ν f) x = pderiv ν (pderiv μ f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (1 : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero
  have e : ∀ v u, fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
    intro v u
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  show fderiv ℝ (fun y => fderiv ℝ f y _) x _ = fderiv ℝ (fun y => fderiv ℝ f y _) x _
  rw [e, e]
  exact (hf.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas n I M S}

/-- The curvatures of connections that correspond under rotations of the frames correspond. -/
theorem curvature_mul_of_carries {τ : FrameZeroForm A} {B B' : FrameOneForm A}
    (hτ : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i))
    (hB : ∀ i μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i))
    (hB' : ∀ i μ, ContDiffOn ℝ ∞ (fun x => B' i x μ) (A.domain i)) (h : Carries τ B B')
    {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (μ ν : Fin n) :
    curvature B' i x μ ν * τ i x = τ i x * curvature B i x μ ν := by
  have hnhds : A.domain i ∈ 𝓝 x := (A.isOpen_domain i).mem_nhds hx
  have dτ : DifferentiableAt ℝ (τ i) x := ((hτ i).contDiffAt hnhds).differentiableAt (by simp)
  have dB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x := fun μ =>
    ((hB i μ).contDiffAt hnhds).differentiableAt (by simp)
  have dB' : ∀ μ, DifferentiableAt ℝ (fun y => B' i y μ) x := fun μ =>
    ((hB' i μ).contDiffAt hnhds).differentiableAt (by simp)
  have dpτ : ∀ μ, DifferentiableAt ℝ (pderiv μ (τ i)) x := fun μ =>
    DifferentiableAt.clm_apply
      ((((hτ i).contDiffAt hnhds).fderiv_right (m := (1 : WithTop ℕ∞))
        (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero) (differentiableAt_const _)
  have key : ∀ μ ν, pderiv μ (fun y => B' i y ν) x * τ i x + B' i x ν * pderiv μ (τ i) x =
      pderiv μ (τ i) x * B i x ν + τ i x * pderiv μ (fun y => B i y ν) x -
        pderiv μ (pderiv ν (τ i)) x := fun μ ν => by
    have e : (fun y => B' i y ν * τ i y) =ᶠ[𝓝 x]
        fun y => τ i y * B i y ν - pderiv ν (τ i) y :=
      Filter.mem_of_superset hnhds fun y hy => h i y hy ν
    rw [← pderiv_mul_end (dB' ν) dτ μ, ← pderiv_mul_end dτ (dB ν) μ]
    show fderiv ℝ (fun y => B' i y ν * τ i y) x _ = _
    have dp : DifferentiableAt ℝ (fun y => τ i y * B i y ν) x := dτ.mul (dB ν)
    rw [e.fderiv_eq, fderiv_fun_sub dp (dpτ ν)]
    rfl
  have k1 := eq_sub_iff_add_eq.2 (key μ ν)
  have k2 := eq_sub_iff_add_eq.2 (key ν μ)
  have b : ∀ μ ν, B' i x μ * B' i x ν * τ i x =
      τ i x * B i x μ * B i x ν - pderiv μ (τ i) x * B i x ν - B' i x μ * pderiv ν (τ i) x := by
    intro μ ν
    rw [mul_assoc, h i x hx ν, mul_sub, ← mul_assoc, h i x hx μ, sub_mul]
  simp only [curvature, add_mul, sub_mul, mul_add, mul_sub, k1, k2, b, mul_assoc,
    pderiv_comm ((hτ i).contDiffAt hnhds) μ ν]
  abel

variable {U w : Set M}

/-- A marked connection isomorphic to a flat one is flat. -/
theorem curvature_eq_zero_of_isIso {c c' : MarkedConnection A U w} {τ : FrameZeroForm A}
    (h : c.IsIso c' τ) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (μ ν : Fin n) :
    curvature c'.form i x μ ν = 0 ↔ curvature c.form i x μ ν = 0 := by
  have e := curvature_mul_of_carries h.1.1 c.isConnection.1 c'.isConnection.1 h.2.1 hx μ ν
  have hτ := (h.1.2.1 i x hx).1
  have hτ' : τ i x * star (τ i x) = 1 := by
    have h1 : ((star (τ i x) : End3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) *
        (τ i x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 :=
      congrArg ContinuousLinearMap.toLinearMap hτ
    exact ContinuousLinearMap.coe_injective (mul_eq_one_comm.1 h1)
  constructor
  · intro h0
    rw [h0, zero_mul] at e
    have := congrArg (star (τ i x) * ·) e.symm
    simpa [← mul_assoc, hτ] using this
  · intro h0
    rw [h0, mul_zero] at e
    have := congrArg (· * star (τ i x)) e
    simpa [mul_assoc, hτ'] using this

/-- Isomorphic marked connections are critical for the zero perturbation together, so that its
critical classes do not depend on the representatives. -/
theorem mem_criticalSet_nil_iff_of_isIso {A : BifoldAtlas 3 I M S} (g : BifoldMetric A)
    {c c' : MarkedConnection A U w} {τ : FrameZeroForm A} (h : c.IsIso c' τ) :
    c'.form ∈ criticalForms g ([] : Perturbation A U w) c'.spin ↔
      c.form ∈ criticalForms g ([] : Perturbation A U w) c.spin := by
  simp only [mem_criticalSet_nil_iff, c.isConnection, c'.isConnection, true_and]
  exact forall_congr' fun i => forall_congr' fun x => forall_congr' fun hx =>
    forall_congr' fun μ => forall_congr' fun ν => curvature_eq_zero_of_isIso h hx μ ν

end GaugeAnalysis

end
