/-
Sections and metrics which are given in one gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic

/-!
# Data in one gauge

A function on the domain of a gauge which vanishes off a closed part of it is a section of a bundle
over the whole manifold.  In the same way a field of matrices which is constant off a closed part
changes the metric.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.ofGauge`: the section.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.ofGauge`: the change of the metric.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_ofGauge`: the section is smooth.
* `FurtherProofs.InstantonKnot.MetricBundle.read_ofGauge`: the section in the gauge.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.turned_ofGauge`: the matrices in the gauge.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {k : T.Index} {C : Set M} {x : M}

namespace MetricBundle

/-- The section which is `g` in the gauge `k` over the set `C`, and zero elsewhere. -/
def ofGauge (F : MetricBundle T V) (k : T.Index) (C : Set M) (g : M → V) : M → V :=
  C.indicator fun x => (F.turn k x).symm (g x)

variable (F : MetricBundle T V) {g : M → V}

/-- The section in the gauge. -/
theorem read_ofGauge (h0 : x ∉ C → g x = 0) : F.read k (F.ofGauge k C g) x = g x := by
  by_cases hx : x ∈ C
  · rw [read, ofGauge, indicator_of_mem hx, LinearIsometryEquiv.apply_symm_apply]
  · rw [read, ofGauge, indicator_of_notMem hx, map_zero, h0 hx]

/-- **The section is smooth.** -/
theorem isSmooth_ofGauge [FiniteDimensional ℝ V] (hC : IsClosed C) (hCk : C ⊆ T.source k)
    (hg : ContMDiffOn I 𝓘(ℝ, V) ∞ g (T.source k)) (h0 : ∀ x ∈ T.source k, x ∉ C → g x = 0) :
    F.IsSmooth (F.ofGauge k C g) := fun l x hl => by
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hx : x ∈ C
  · have hk := hCk hx
    let b := stdOrthonormalBasis ℝ V
    have h1 : F.read l (F.ofGauge k C g) =ᶠ[𝓝 x] fun y =>
        ∑ i, inner ℝ (b i) (g y) • F.turn l y ((F.turn k y).symm (b i)) := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy
      have h2 := F.read_ofGauge (k := k) (C := C) (h0 y hy)
      have h3 : F.ofGauge k C g y = (F.turn k y).symm (g y) := by
        rw [← h2, read, LinearIsometryEquiv.symm_apply_apply]
      rw [read, h3]
      conv_lhs => rw [← b.sum_repr (g y)]
      simp only [map_sum, map_smul, b.repr_apply_apply]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
    refine contMDiffAt_finsetSum fun i _ => ?_
    have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => inner ℝ (b i) (g y)) x :=
      (innerSL ℝ (b i)).contMDiff.contMDiffAt.comp x
        (hg.contMDiffAt ((T.isOpen_source k).mem_nhds hk))
    exact h2.smul ((F.contMDiffOn_turn l k (b i)).contMDiffAt
      (((T.isOpen_source l).inter (T.isOpen_source k)).mem_nhds ⟨hl, hk⟩))
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
    rw [read, ofGauge, indicator_of_notMem hy, map_zero]

end MetricBundle

namespace MetricFrame.Stretch

variable (k) in
open Classical in
/-- The change of the metric which is `P` in the gauge `k` over the set `C`, and trivial elsewhere.
-/
def ofGauge {P : M → Matrix (Fin n) (Fin n) ℝ} (hC : IsClosed C) (hCk : C ⊆ T.source k)
    (hP : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => P x i j) (T.source k))
    (hdet : ∀ x ∈ C, 0 < (P x).det) (h1 : ∀ x ∈ T.source k, x ∉ C → P x = 1) : T.Stretch where
  toFun x := if x ∈ C then (T.turn k x)ᵀ * P x * T.turn k x else 1
  det_pos x := by
    by_cases hx : x ∈ C
    · rw [if_pos hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2, one_mul, mul_one]
      exact hdet x hx
    · rw [if_neg hx, Matrix.det_one]
      exact one_pos
  contMDiffOn l i j x hl := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hx : x ∈ C
    · have hk := hCk hx
      have h2 : (fun y => (T.turn l y * (if y ∈ C then (T.turn k y)ᵀ * P y * T.turn k y else 1) *
          (T.turn l y)ᵀ) i j) =ᶠ[𝓝 x] fun y =>
            ∑ b, (∑ a, T.change l k y i a * P y a b) * T.change l k y j b := by
        filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy
        have h3 : (if y ∈ C then (T.turn k y)ᵀ * P y * T.turn k y else 1) =
            (T.turn k y)ᵀ * P y * T.turn k y := by
          by_cases hyC : y ∈ C
          · rw [if_pos hyC]
          · rw [if_neg hyC, h1 y hy hyC, mul_one, transpose_mul_turn]
        have h4 : T.turn l y * ((T.turn k y)ᵀ * P y * T.turn k y) * (T.turn l y)ᵀ =
            T.change l k y * P y * (T.change l k y)ᵀ := by
          rw [change, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        rw [h3, h4]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ h2
      exact contMDiffAt_finsetSum fun b _ => (contMDiffAt_finsetSum fun a _ =>
        (T.contMDiffAt_change hl hk i a).mul ((hP a b).contMDiffAt ((T.isOpen_source k).mem_nhds
          hk))).mul (T.contMDiffAt_change hl hk j b)
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
      rw [if_neg hy, mul_one, turn_mul_transpose]

variable {P : M → Matrix (Fin n) (Fin n) ℝ} (hC : IsClosed C) (hCk : C ⊆ T.source k)
  (hP : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => P x i j) (T.source k))
  (hdet : ∀ x ∈ C, 0 < (P x).det) (h1 : ∀ x ∈ T.source k, x ∉ C → P x = 1)

/-- The matrices in the gauge. -/
theorem turned_ofGauge (hx : x ∈ T.source k) :
    (ofGauge k hC hCk hP hdet h1).turned k x = P x := by
  by_cases hxC : x ∈ C
  · have h2 : (ofGauge k hC hCk hP hdet h1).toFun x = (T.turn k x)ᵀ * P x * T.turn k x :=
      if_pos hxC
    rw [turned, h2]
    simp only [← Matrix.mul_assoc, turn_mul_transpose, one_mul]
    rw [Matrix.mul_assoc, turn_mul_transpose, mul_one]
  · have h2 : (ofGauge k hC hCk hP hdet h1).toFun x = 1 := if_neg hxC
    rw [turned, h2, mul_one, turn_mul_transpose, h1 x hx hxC]

end MetricFrame.Stretch

end FurtherProofs.InstantonKnot
