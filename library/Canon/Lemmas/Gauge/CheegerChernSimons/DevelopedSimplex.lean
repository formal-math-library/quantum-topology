/-
Simplices developed into the special linear group by a developing map.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicPeriods
import Canon.Lemmas.Gauge.CheegerChernSimons.FromPrimitives
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Developed simplices

Let `A` be a connection for `SL(n, ℂ)` on a manifold and `F` a developing map of `A`, a map from
the universal cover to `SL(n, ℂ)` that is a primitive of `A` in every sheet.  A smooth simplex
`σ` extends to a smooth map `f` of the whole affine space, which lifts to the cover; `F` on the
lift is then a smooth map `u` with `du = u f^* A`.  So `F` on a lift of `σ` is a smooth simplex of
`SL(n, ℂ)`, read in an open set of matrices, and the cubic trace form of `a⁻¹ da` has the same
integral over it as that of `A` over `σ`.

## Main results

* `Gauge.exists_developedMap`: the smooth map `u`.
* `Gauge.exists_smoothSimplex_developed`: `F` on a lift of a smooth simplex is smooth.
* `Gauge.exists_developedSimplex`: the equality of the integrals in dimension three.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open TopologicalSpace (Opens)
open Manifold (SmoothSimplex)
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace UniversalCover

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {x₀ : X}

/-- Every singular simplex lifts to the universal cover. -/
theorem exists_lift_stdSimplex (hX : SemilocallySimplyConnected X) {k : ℕ}
    (σ : C(stdSimplex ℝ (Fin (k + 1)), X)) :
    ∃ s : C(stdSimplex ℝ (Fin (k + 1)), UniversalCover X x₀), ∀ t, (s t).proj = σ t := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (isCoveringMap_proj (x₀ := x₀) hX).existsUnique_continuousMap_lifts σ
    (stdSimplex.vertex 0)
    ⟨σ (stdSimplex.vertex 0),
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ (σ (stdSimplex.vertex 0)))⟩ rfl
  exact ⟨F, congrFun hF⟩

end UniversalCover

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] {x₀ : M} {n : ℕ}
  {A : Connection I M (specialLinearMker n)}

/-- A developing map on a lift of a smooth simplex extends to a smooth map `u` of the affine space
with values of determinant one and `du = u f^* A`, where `f` extends the simplex. -/
theorem exists_developedMap (F : C(UniversalCover M x₀, Matrix.SpecialLinearGroup (Fin n) ℂ))
    (hprim : ∀ (W : Set M) (s : M → UniversalCover M x₀), IsOpen W → ContinuousOn s W →
      (∀ y ∈ W, (s y).proj = y) →
        IsUnitPrimitiveOn A W fun y => Matrix.SpecialLinearGroup.toGL (F (s y)))
    {k : ℕ} (σ : SmoothSimplex I M k) (s : C(stdSimplex ℝ (Fin (k + 1)), UniversalCover M x₀))
    (hs : ∀ t, (s t).proj = σ.1 t) :
    ∃ (f : (Fin (k + 1) → ℝ) → M) (hf : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ f)
      (u : (Fin (k + 1) → ℝ) → Matrix (Fin n) (Fin n) ℂ),
      σ = (SmoothSimplex.inclusion k).map hf ∧
      ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ u ∧
      (∀ a, (u a).det = 1) ∧
      (∀ t : stdSimplex ℝ (Fin (k + 1)), u t.1 = F (s t)) ∧
      ∀ a w, NormedSpace.fromTangentSpace (u a)
          (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) u a w) =
        u a * A (f a) ![mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) I f a w] := by
  obtain ⟨f, hf, hσ⟩ := σ.exists_eq_map_inclusion
  have hcov := UniversalCover.isCoveringMap_proj (x₀ := x₀)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M)
  have h0 : (s (stdSimplex.vertex 0)).proj = f (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 := by
    rw [hs, hσ]; rfl
  obtain ⟨φ, ⟨hφ0, hφ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩
    (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 (s (stdSimplex.vertex 0)) h0
  have hφs : (fun t : stdSimplex ℝ (Fin (k + 1)) => φ t.1) = s :=
    hcov.eq_of_comp_eq (φ.continuous.comp continuous_subtype_val) s.continuous
      (funext fun t => (congrFun hφ t.1).trans (by rw [Function.comp_apply, hs, hσ]; rfl))
      (stdSimplex.vertex 0) hφ0
  set u : (Fin (k + 1) → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun a => (F (φ a)).1 with hu
  have hloc : ∀ a, ∃ (W : Set M) (h : M → (Matrix (Fin n) (Fin n) ℂ)ˣ),
      f a ∈ W ∧ IsUnitPrimitiveOn A W h ∧ u =ᶠ[𝓝 a] fun b => (h (f b) : Matrix (Fin n) (Fin n) ℂ) := by
    intro a
    obtain ⟨e, hae, he⟩ := hcov.isLocalHomeomorph (φ a)
    have hpa : ∀ b, φ b ∈ e.source → e (φ b) = f b := fun b _ =>
      (congrFun he (φ b)).symm.trans (congrFun hφ b)
    refine ⟨e.target, fun y => Matrix.SpecialLinearGroup.toGL (F (e.symm y)), ?_,
      hprim e.target e.symm e.open_target e.continuousOn_symm fun y hy =>
        (congrFun he (e.symm y)).trans (e.right_inv hy), ?_⟩
    · exact hpa a hae ▸ e.map_source hae
    · filter_upwards [φ.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hae)]
        with b hb
      show (F (φ b)).1 = (F (e.symm (f b))).1
      rw [← hpa b hb, e.left_inv hb]
  refine ⟨f, hf, u, hσ, fun a => ?_, fun a => (F (φ a)).2,
    fun t => congrArg (fun w => (F w).1) (congrFun hφs t), fun a w => ?_⟩
  · obtain ⟨W, h, haW, hh, heq⟩ := hloc a
    exact ((hh.contMDiffAt _ haW).comp a (hf a)).congr_of_eventuallyEq heq
  · obtain ⟨W, h, haW, hh, heq⟩ := hloc a
    rw [heq.mfderiv_eq]
    refine (congrArg (fun T : (Fin (k + 1) → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T w)
      (mfderiv_comp (I' := I) (I'' := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (g := fun y => (h y : Matrix (Fin n) (Fin n) ℂ)) (f := f) a
        ((hh.contMDiffAt _ haW).mdifferentiableAt (by simp))
        ((hf a).mdifferentiableAt (by simp)))).trans ?_
    rw [show u a = (h (f a) : Matrix (Fin n) (Fin n) ℂ) from heq.eq_of_nhds]
    exact hh.deriv_eq (f a) haW _

variable {O : Opens (Matrix (Fin n) (Fin n) ℂ)}

/-- A developing map on a lift of a smooth simplex is a smooth simplex of any open set of matrices
that contains `SL(n, ℂ)`. -/
theorem exists_smoothSimplex_developed
    (F : C(UniversalCover M x₀, Matrix.SpecialLinearGroup (Fin n) ℂ))
    (hprim : ∀ (W : Set M) (s : M → UniversalCover M x₀), IsOpen W → ContinuousOn s W →
      (∀ y ∈ W, (s y).proj = y) →
        IsUnitPrimitiveOn A W fun y => Matrix.SpecialLinearGroup.toGL (F (s y)))
    (hO : ∀ a : Matrix.SpecialLinearGroup (Fin n) ℂ, (a : Matrix (Fin n) (Fin n) ℂ) ∈ O)
    {k : ℕ} (σ : SmoothSimplex I M k) (s : C(stdSimplex ℝ (Fin (k + 1)), UniversalCover M x₀))
    (hs : ∀ t, (s t).proj = σ.1 t) :
    ∃ δ : SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) O k,
      ∀ t, (δ.1 t : Matrix (Fin n) (Fin n) ℂ) = F (s t) := by
  obtain ⟨f, hf, u, -, hus, hdet, hval, -⟩ := exists_developedMap F hprim σ s hs
  exact ⟨(SmoothSimplex.inclusion k).map (f := fun a => (⟨u a, hO ⟨u a, hdet a⟩⟩ : O))
    ((ContMDiff.subtypeVal_comp_iff O _).1 hus), hval⟩

/-- **The cubic form on a developed simplex.**  A developing map on a lift of a three-simplex `σ`
gives a simplex of `SL(n, ℂ)` over which the cubic trace form of `a⁻¹ da` integrates to the
integral of that of the connection over `σ`. -/
theorem exists_developedSimplex
    (F : C(UniversalCover M x₀, Matrix.SpecialLinearGroup (Fin n) ℂ))
    (hprim : ∀ (W : Set M) (s : M → UniversalCover M x₀), IsOpen W → ContinuousOn s W →
      (∀ y ∈ W, (s y).proj = y) →
        IsUnitPrimitiveOn A W fun y => Matrix.SpecialLinearGroup.toGL (F (s y)))
    (hO : ∀ a : Matrix.SpecialLinearGroup (Fin n) ℂ, (a : Matrix (Fin n) (Fin n) ℂ) ∈ O)
    (g : GaugeTransformation 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) O (specialLinearMker n))
    (hg : ∀ x : O, (x : Matrix (Fin n) (Fin n) ℂ).det = 1 → g x = (x : Matrix (Fin n) (Fin n) ℂ))
    (σ : SmoothSimplex I M 3) (s : C(stdSimplex ℝ (Fin 4), UniversalCover M x₀))
    (hs : ∀ t, (s t).proj = σ.1 t) :
    ∃ δ : SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) O 3,
      (∀ t, (δ.1 t : Matrix (Fin n) (Fin n) ℂ) = F (s t)) ∧
      ∀ L : ℂ →L[ℝ] ℝ, δ.integral 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (realCubicForm L g) =
        σ.integral I (fun x => L.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) := by
  obtain ⟨f, hf, u, rfl, hus, hdet, hval, hder⟩ := exists_developedMap F hprim σ s hs
  set v : (Fin 4 → ℝ) → O := fun a => ⟨u a, hO ⟨u a, hdet a⟩⟩
  have hv : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ v :=
    (ContMDiff.subtypeVal_comp_iff O _).1 hus
  refine ⟨(SmoothSimplex.inclusion 3).map hv, hval, fun L => ?_⟩
  have hgv : (g.comap hv).toFun = u := funext fun a => hg _ (hdet a)
  have hθ : ∀ a w, (g.comap hv).maurerCartan a ![w] =
      A (f a) ![mfderiv 𝓘(ℝ, Fin 4 → ℝ) I f a w] := fun a w => by
    rw [GaugeTransformation.maurerCartan_apply, GaugeTransformation.differentialForm_apply, hgv,
      hder, ← mul_assoc, Matrix.adjugate_mul, hdet, one_smul, one_mul]
  rw [SmoothSimplex.integral_map, SmoothSimplex.integral_map, ← realCubicForm_comap L g hv]
  refine congrArg (fun Ω => SmoothSimplex.integral 𝓘(ℝ, Fin 4 → ℝ) Ω _) (funext fun a =>
    ContinuousAlternatingMap.ext fun w => ?_)
  rw [realCubicForm_apply, Manifold.pullback_apply, hθ, hθ, hθ, ← traceCLM_apply,
    ← A.cubicFormOf_apply traceCLM_mul_comm]
  refine congrArg (fun z => L (A.cubicFormOf (traceCLM n) (f a) z)) ?_
  exact (eq_vecCons_three (fun i => mfderiv 𝓘(ℝ, Fin 4 → ℝ) I f a (w i))).symm

end Gauge

end
