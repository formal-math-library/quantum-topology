/-
Irreducible anti-self-dual connections over the product of a surface and a flat plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ClosedCokernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Solution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Laplacian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Harmonic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.AdjointBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductCurvature

/-!
# Anti-self-dual connections over the product of a surface and a flat plane

On a four-manifold which is locally the product of a surface and a flat plane, the curvature term
for the adjoint of the deformation operator only sees the curvature of the surface, if the
connection is anti-self-dual.  So on a closed manifold, for a surface of curvature `κ ≥ 0`, the
cokernel consists of parallel pairs, and it is zero for an irreducible connection.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor`: the manifolds.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.divergence_gradient`: the formula of
  Weitzenböck.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.surjective_deformationOperator`:
  irreducible anti-self-dual connections are regular.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The last two vectors of the frame are parallel, and the surfaces orthogonal to them have the
curvature `κ x` at the point `x`. -/
structure MetricFrame.HasPlaneFactor (T : MetricFrame I M 4) (κ : M → ℝ) : Prop where
  turn {k : T.Index} {x : M} (hk : x ∈ T.source k) (i : Fin 4) {j : Fin 4} (hj : 2 ≤ j) :
    T.turn k x i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
  connection {k : T.Index} {x : M} (hk : x ∈ T.source k) (i m : Fin 4) {j : Fin 4} (hj : 2 ≤ j) :
    T.connection k i x j m = 0
  riemann {k : T.Index} {x : M} (hk : x ∈ T.source k) (i j : Fin 4) :
    T.riemann k i j x = (κ x * planeForm 0 1 i j) • planeForm 0 1

/-- The case of constant curvature. -/
theorem MetricFrame.isSurfaceTimesPlane_iff {κ : ℝ} :
    T.IsSurfaceTimesPlane κ ↔ T.HasPlaneFactor fun _ => κ :=
  ⟨fun h => ⟨h.turn, h.connection, h.riemann⟩, fun h => ⟨h.turn, h.connection, h.riemann⟩⟩

variable [FiniteDimensional ℝ E] {κ : M → ℝ}

namespace MetricFrame.HasPlaneFactor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (hT : T.HasPlaneFactor κ) (F : MetricBundle T V)
include hT

/-- The symbol is parallel in the directions of the plane. -/
private theorem isParallel_valueSymbol {j : Fin 4} (hj : 2 ≤ j) :
    IsParallel F.forms F.values (valueSymbol V j).toLinearMap where
  turn {k x} hk p := by
    have h := F.isParallelSymbol_valueSymbol.turn hk j p
    simp only [hT.turn hk _ hj, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact h
  form {k x} hk i p := by
    have h := F.isParallelSymbol_valueSymbol.form hk i j p
    simpa [T.connection_swap k i _ j, hT.connection hk i _ hj] using h

/-- The second component of the values is a section. -/
theorem isParallel_values_proj_one :
    IsParallel F.values F (PiLp.projₗ 2 (fun _ : Fin 4 => V) 1) := by
  have h := F.isParallel_values_proj.comp ((hT.isParallel_valueSymbol F (j := 3) (by decide)).comp
    (hT.isParallel_valueSymbol F (j := 2) le_rfl).adjoint)
  refine (congrArg (IsParallel F.values F) (LinearMap.ext fun p => ?_)).mp h
  have h1 : ContinuousLinearMap.adjoint (valueSymbol V 2) p = -valueSymbol V 2 p :=
    congrArg (fun L : (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] _ => L p) (adjoint_valueSymbol_succ 1)
  refine (congrArg (fun q => valueSymbol V 3 q 0) h1).trans ?_
  simp [valueSymbol_apply, symbolMatrix, Fin.sum_univ_four]

variable [BoundarylessManifold I M] {F} {k : T.Index} {x : M} (hk : x ∈ T.source k)
  (hF : ∀ q m, PropertyP.selfDual (fun i j => F.gaugeCurvature k i j x q) m = 0)
include hk hF

/-- **The curvature term** in the formula of Weitzenböck for the adjoint operator, for a bundle with
anti-self-dual curvature. -/
theorem sum_inner_values (v p : PiLp 2 fun _ : Fin 4 => V) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) v,
      (-ContinuousLinearMap.adjoint (valueSymbol V i)) (F.values.gaugeCurvature k j i x p)⟫ =
        -(2 * κ x * (⟪v 2, p 2⟫ + ⟪v 3, p 3⟫)) := by
  have h1 (m : Fin 3) : PropertyP.selfDual (fun j i => F.values.gaugeCurvature k j i x p) m =
      (if m = 0 then κ x else 0) • WithLp.toLp 2 ![0, 0, p 3, -p 2] := by
    ext b : 1
    have h2 := hF (p b) m
    rw [PropertyP.selfDual] at h2 ⊢
    simp only [PiLp.add_apply, F.values_gaugeCurvature_apply hk, F.forms_gaugeCurvature_apply hk,
      hT.riemann hk]
    rw [add_add_add_comm, add_add_add_comm (F.gaugeCurvature k 0 m.succ x (p b)), h2, zero_add]
    fin_cases m <;> fin_cases b <;>
      simp [planeForm, Matrix.single_apply, Fin.sum_univ_four, valueSymbol_apply, symbolMatrix]
  rw [sum_inner_adjoint_eq]
  · simp only [h1]
    simp [Fin.sum_univ_succ, PiLp.inner_apply, valueSymbol_apply, symbolMatrix,
      real_inner_smul_right]
    ring
  · intro i j
    rw [F.values.gaugeCurvature_swap k i j]
    rfl

end MetricFrame.HasPlaneFactor

variable {F : QuaternionBundle T} {A : M → FormSpace} [BoundarylessManifold I M]

/-- The curvature of an anti-self-dual connection in a gauge. -/
private theorem selfDual_gaugeCurvature (hA : F.IsSolution 0 A) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) (q : ℍ[ℝ]) (m : Fin 3) : PropertyP.selfDual (fun i j =>
      (F.recentre hA.isConnection.1).gaugeCurvature k i j x q) m = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set F' := F.recentre hA.isConnection.1
  obtain ⟨p, rfl⟩ := (F'.turn k x).surjective q
  have h1 (i j : Fin 4) : F'.curvatureMap i j x p = ⁅F.curvature A i j x, p⁆ :=
    QuaternionBundle.curvatureMap_recentre ..
  have h2 := PropertyP.selfDual_rotated (T.turn_mem k x)
    (F := fun i j => F'.turn k x (F'.curvatureMap i j x p)) (fun i j => ?_) (fun i => ?_) m
  · simp only [← F'.sum_turn_curvatureMap hk]
    exact h2
  · rw [h1, h1, F.curvature_swap A i j, ← map_neg]
    congr 1
    simp [Ring.lie_def, add_comm, sub_eq_add_neg]
  · have h3 : F.selfDualCurvature A i x = 0 :=
      (add_zero _).symm.trans (hA.selfDualCurvature_add i x)
    have h4 : F'.turn k x ⁅F.selfDualCurvature A i x, p⁆ = 0 := by simp [h3, Ring.lie_def]
    rw [← h4]
    simp only [PropertyP.selfDual, QuaternionBundle.selfDualCurvature, h1, ← map_add, Ring.lie_def,
      add_mul, mul_add, add_sub_add_comm]

namespace MetricFrame.HasPlaneFactor

variable (hT : T.HasPlaneFactor κ)
include hT

/-- **The formula of Weitzenböck** for the adjoint equation of an anti-self-dual connection. -/
theorem divergence_gradient (hA : F.IsSolution 0 A) {w : M → FormSpace}
    (hw : F.values.IsSmooth w) (h0 : ∀ x, ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
      ((F.recentre hA.isConnection.1).values.deriv i w x) = 0) (x : M) :
    (F.recentre hA.isConnection.1).values.divergence
      ((F.recentre hA.isConnection.1).values.gradient w) x =
        κ x • WithLp.toLp 2 ![0, 0, w x 2, w x 3] := by
  set F' := F.recentre hA.isConnection.1
  have hk := T.mem_source_index x
  have h := F'.isParallelSymbol_valueSymbol.adjoint
  refine ext_inner_left ℝ fun v => ?_
  have h1 := (h.inner_divergence_gradient isDiracSymbol_valueSymbol.adjoint hw h0 x v).trans
    (congrArg Neg.neg ((h.sum_inner_turn hk v fun a b =>
      (F'.values.sum_turn_curvatureMap hk a b (w x)).symm).trans
        (hT.sum_inner_values hk (selfDual_gaugeCurvature hA hk) _ _)))
  have h2 := (F'.values.turn (T.index x) x).inner_map_map v (w x)
  have h3 (a : FormSpace) : F'.values.turn (T.index x) x a 0 = F'.turn (T.index x) x (a 0) :=
    (F'.isParallel_values_proj.turn hk a).symm
  have h4 (a : FormSpace) : F'.values.turn (T.index x) x a 1 = F'.turn (T.index x) x (a 1) :=
    ((hT.isParallel_values_proj_one F'.toMetricBundle).turn hk a).symm
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four, h3, h3, h4, h4,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map] at h2
  have h5 : ⟪v, WithLp.toLp 2 ![0, 0, w x 2, w x 3]⟫ = ⟪v 2, w x 2⟫ + ⟪v 3, w x 3⟫ := by
    simp [PiLp.inner_apply, Fin.sum_univ_four]
  rw [real_inner_smul_right, h5]
  linear_combination h1 / 2 + κ x * h2

variable [ConnectedSpace M]

/-- For an irreducible anti-self-dual connection there are no parallel pairs. -/
private theorem eq_zero_of_mem_parallelSections (hpos : ∃ x, 0 < κ x) (hA : F.IsSolution 0 A)
    (hirr : F.IsIrreducible A) {w : M → FormSpace}
    (hw : w ∈ (F.recentre hA.isConnection.1).values.parallelSections)
    (hre : ∀ x i, (w x i).re = 0) : w = 0 := by
  set F' := F.recentre hA.isConnection.1
  have h0 (f : M → ℍ[ℝ]) (hf : f ∈ F'.parallelSections) (h : ∀ x, (f x).re = 0) : f = 0 :=
    hirr f hf.1 h (QuaternionBundle.gradient_recentre hA.isConnection.1 f ▸ hf.2)
  have h1 := h0 _ (F'.isParallel_values_proj.mem_parallelSections hw) fun x => hre x 0
  have h2 := h0 _ ((hT.isParallel_values_proj_one _).mem_parallelSections hw) fun x => hre x 1
  obtain ⟨x₀, hx₀⟩ := hpos
  have h3 (x : M) (i : Fin 4) : F'.values.deriv i w x = 0 := congrArg (· i) (congrFun hw.2 x)
  have h4 : F'.values.divergence (F'.values.gradient w) x₀ = _ :=
    hT.divergence_gradient hA hw.1 (fun x => by simp [F', h3]) x₀
  have h5 (i : Fin 4) : F'.values.forms.deriv i 0 x₀ = 0 :=
    MetricBundle.deriv_eq_zero_of_notMem_tsupport _ (by simp [tsupport])
  simp only [hw.2, MetricBundle.divergence, h5, PiLp.zero_apply, Finset.sum_const_zero] at h4
  have h6 := (smul_eq_zero.1 h4.symm).resolve_left hx₀.ne'
  have h7 : w x₀ = 0 := by
    ext i : 1
    fin_cases i
    exacts [congrFun h1 x₀, congrFun h2 x₀, (congrArg (fun a : FormSpace => a 2) h6 :),
      (congrArg (fun a : FormSpace => a 3) h6 :)]
  funext x
  have h8 := MetricBundle.norm_eq_of_deriv_eq_zero isOpen_univ isPreconnected_univ
    (fun y _ => hw.1.isDiffAt y) (fun y _ => h3 y) (mem_univ x) (mem_univ x₀)
  rwa [h7, norm_zero, norm_eq_zero] at h8

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Irreducible anti-self-dual connections** over the product of a flat plane and a surface of
curvature `κ ≥ 0` are regular. -/
theorem surjective_deformationOperator (hκ : ∀ x, 0 ≤ κ x) (hpos : ∃ x, 0 < κ x)
    (hA : F.IsSolution 0 A) (hirr : F.IsIrreducible A) :
    Function.Surjective (F.deformationOperator hA.isConnection
      ((isCompact_range hA.isConnection.1.continuous_norm).bddAbove.imp
        fun _ h x => h ⟨x, rfl⟩)) := by
  refine QuaternionBundle.surjective_deformationOperator_of_forall hA.isConnection _
    fun w hw hre h0 => ?_
  have h1 := MetricBundle.gradient_eq_zero_of_inner_divergence
    (F := (F.recentre hA.isConnection.1).values) T.isExhaustion_zero hw
    (MetricBundle.IsSmooth.memLp hw 2 (.of_compactSpace _)) fun x => by
      rw [hT.divergence_gradient hA hw h0, real_inner_smul_right]
      refine mul_nonneg (hκ x) ?_
      simp only [PiLp.inner_apply, Fin.sum_univ_four, Matrix.cons_val, inner_zero_right, zero_add]
      exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  exact hT.eq_zero_of_mem_parallelSections hpos hA hirr ⟨hw, h1⟩ hre

end MetricFrame.HasPlaneFactor

end FurtherProofs.InstantonKnot
