/-
Sections with given covariant derivatives at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PointCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt

/-!
# Sections with given derivatives at a point

At a point of a manifold the value and the covariant derivatives of a smooth section of a vector
bundle are arbitrary.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_deriv_eq`.
-/

open scoped ContDiff Topology Manifold
open Manifold

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Sections with given covariant derivatives** and a given value at a point. -/
theorem MetricBundle.exists_deriv_eq (F : MetricBundle T V) (x : M) (w : V) (c : Fin n → V) :
    ∃ f, F.IsSmoothAt f x ∧ f x = w ∧ ∀ i, F.deriv i f x = c i := by
  set k := T.index x
  have hk := T.mem_source_index x
  obtain ⟨φ, hφ0, hφ, hφ'⟩ := T.exists_pointCoordinates hk
  set v : Fin n → V := fun i => F.turn k x (c i) - F.form k i x (F.turn k x w)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] V :=
    ∑ a, (EuclideanSpace.proj (𝕜 := ℝ) a).smulRight (∑ j, T.turn k x a j • v j)
  let f (y : M) : V := (F.turn k y).symm (F.turn k x w + L (φ y))
  have hf (y : M) : F.read k f y = F.turn k x w + L (φ y) := (F.turn k y).apply_symm_apply _
  have hs : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => L (φ y)) x :=
    L.contDiff.contMDiff.contMDiffAt.comp x hφ.self_of_nhds
  have hfx : f x = w := by simp [f, hφ0]
  have hfs : F.IsSmoothAt f x := (F.isSmoothAt_iff hk).2 <| by
    rw [funext hf]
    exact contMDiffAt_const.add hs
  refine ⟨f, hfs, hfx, fun i => (F.turn k x).injective ?_⟩
  have h1 : frameDeriv T.frame i φ x = ∑ a, T.turn k x a i • EuclideanSpace.single a (1 : ℝ) :=
    (congrArg (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ x) (T.frame_eq_sum_gauge k i x)).trans
      ((map_sum _ _ _).trans (Finset.sum_congr rfl fun a _ =>
        (map_smul _ _ _).trans (congrArg _ (hφ' a))))
  have h2 (a : Fin n) : L (EuclideanSpace.single a 1) = ∑ j, T.turn k x a j • v j := by
    simp [L]
  have h3 (j : Fin n) :
      ∑ a, T.turn k x a i * T.turn k x a j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [← T.transpose_mul_turn k x, Matrix.mul_apply]
    rfl
  have h4 : frameDeriv T.frame i (F.read k f) x = v i := by
    rw [funext hf, frameDeriv_fun_add _ _ mdifferentiableAt_const (hs.mdifferentiableAt (by simp)),
      frameDeriv_fun_const, zero_add, frameDeriv_clm_apply _ _ L
        (hφ.self_of_nhds.mdifferentiableAt (by simp)), h1, map_sum]
    simp only [map_smul, h2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, h3, Matrix.one_apply]
  rw [F.turn_deriv hk hfs.isDiffAt i, h4, MetricBundle.read, hfx, sub_add_cancel]

end FurtherProofs.InstantonKnot
