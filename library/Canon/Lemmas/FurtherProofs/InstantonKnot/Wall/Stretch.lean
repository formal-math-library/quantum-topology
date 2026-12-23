/-
Products of a surface and a plane of any size.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Bracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Equality

/-!
# The size of the plane

Let a four-manifold be locally the product of a surface and a flat plane.  When the lengths along
the planes are divided by `s` it is again such a product, with the same surfaces.  The part of the
curvature of a bundle which lies along the planes is multiplied by `s ^ 2`.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.planeStretch`: the new metric.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.isSurfaceTimesPlane_stretch`: the
  stretched product is a product.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.hasConstantCurvature_stretch`: the
  curvature of bundles over it.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ s : ℝ}

/-- The metric for which lengths along the planes are divided by `s`. -/
def MetricFrame.IsSurfaceTimesPlane.planeStretch (hT : T.IsSurfaceTimesPlane κ) (hs : 0 < s) :
    T.Stretch where
  toFun _ := Matrix.diagonal ![1, 1, s, s]
  det_pos x := by simpa [Matrix.det_diagonal, Fin.prod_univ_four] using mul_pos hs hs
  contMDiffOn k i j := by
    refine (contMDiffOn_const (c := Matrix.diagonal ![1, 1, s, s] i j)).congr fun x hx => ?_
    obtain ⟨a, b, hab, h⟩ := hT.exists_turn_eq hx
    rw [h, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp <;> grind

/-- The factors of the vectors of the frame. -/
private abbrev factor (s : ℝ) : Fin 4 → ℝ := ![1, 1, s, s]

private theorem factor_ne_zero (hs : 0 < s) (i : Fin 4) : factor s i ≠ 0 := by
  fin_cases i <;> simp [hs.ne']

namespace MetricFrame.IsSurfaceTimesPlane

variable (hT : T.IsSurfaceTimesPlane κ) (hs : 0 < s) {k : T.Index} {x : M}

omit [FiniteDimensional ℝ E] in
include hT in
private theorem turn_mul_factor (hk : x ∈ T.source k) (i j : Fin 4) :
    T.turn k x i j * factor s j = factor s i * T.turn k x i j := by
  obtain ⟨a, b, -, h⟩ := hT.exists_turn_eq hk
  rw [h]
  fin_cases i <;> fin_cases j <;> simp

omit [FiniteDimensional ℝ E] in
private theorem gauge_stretch (hk : x ∈ T.source k) (i : Fin 4) :
    (T.stretch (hT.planeStretch hs)).gauge k i x = factor s i • T.gauge k i x :=
  MetricFrame.gauge_stretch rfl (hT.turn_mul_factor hk) i

private theorem bracket_stretch (hk : x ∈ T.source k) (i j m : Fin 4) :
    (T.stretch (hT.planeStretch hs)).bracket k i j m x =
      factor s i * factor s j * (factor s m)⁻¹ * T.bracket k i j m x := by
  have := FiniteDimensional.complete ℝ E
  rw [MetricFrame.bracket_stretch (f := fun i _ => factor s i)
    (fun y hy i => hT.gauge_stretch hs hy i) hk (factor_ne_zero hs)
    (fun _ => mdifferentiableAt_const)]
  simp only [frameDeriv_fun_const, mul_zero, ite_self, add_zero, sub_zero]
  ring

private theorem leviCivita_stretch (hk : x ∈ T.source k) (i j m : Fin 4) :
    (T.stretch (hT.planeStretch hs)).leviCivita k i j m x =
      factor s i * T.leviCivita k i j m x := by
  have h (i j m : Fin 4) : (T.stretch (hT.planeStretch hs)).bracket k i j m x =
      factor s i * T.leviCivita k i j m x - factor s j * T.leviCivita k j i m x := by
    have h1 (i : Fin 4) {j m : Fin 4} := hT.leviCivita_eq_zero hk i (j := j) (m := m)
    rw [hT.bracket_stretch hs hk, ← T.leviCivita_sub]
    fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [h1]
  change (_ - _ + _) / 2 = _
  linear_combination (h i j m - h j m i + h m i j - factor s i * T.leviCivita_swap k i m j x -
    factor s j * T.leviCivita_swap k j m i x + factor s m * T.leviCivita_swap k m j i x) / 2

omit [FiniteDimensional ℝ E] in
private theorem frameDeriv_stretch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hk : x ∈ T.source k) (i j : Fin 4) {f g : M → V} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (h : ∀ y ∈ T.source k, g y = factor s j • f y) :
    frameDeriv ((T.stretch (hT.planeStretch hs)).gauge k) i g x =
      (factor s i * factor s j) • frameDeriv (T.gauge k) i f x := by
  have h1 : g =ᶠ[𝓝 x] fun y => (factor s j • ContinuousLinearMap.id ℝ V) (f y) := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy using h y hy
  have h2 := frameDeriv_clm_apply (T.gauge k) i (factor s j • ContinuousLinearMap.id ℝ V) hf
  rw [frameDeriv, hT.gauge_stretch hs hk, map_smul, h1.mfderiv_eq, mul_smul]
  exact congrArg (factor s i • ·) h2

/-- **The stretched product is a product**, of the same surface and a plane. -/
theorem isSurfaceTimesPlane_stretch : (T.stretch (hT.planeStretch hs)).IsSurfaceTimesPlane κ where
  turn := hT.turn
  connection {k x} hk i m j hj := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hT.leviCivita_stretch hs hk, hT.leviCivita_eq_zero hk a (.inl hj), mul_zero, mul_zero]
  riemann {k x} hk i j := by
    have h1 : (T.stretch (hT.planeStretch hs)).riemann k i j x =
        (factor s i * factor s j) • T.riemann k i j x := by
      ext m l
      have h (i j : Fin 4) := hT.frameDeriv_stretch hs hk i j
        ((T.contMDiffAt_leviCivita hk j m l).mdifferentiableAt (by simp))
        fun y hy => hT.leviCivita_stretch hs hy j m l
      change _ - _ + (∑ p, (_ * _ - _ * _) + ∑ p, _ * _) =
        (factor s i * factor s j) * (_ - _ + (∑ p, _ + ∑ p, _))
      rw [h, h, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [hT.leviCivita_stretch hs hk, hT.bracket_stretch hs hk, smul_eq_mul]
      refine congrArg₂ (· + ·) (by ring) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun p _ => by ring) (Finset.sum_congr rfl fun p _ => ?_))
      have hp := factor_ne_zero hs p
      field_simp
    rw [h1, hT.riemann hk]
    fin_cases i <;> fin_cases j <;> simp [planeForm]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem gaugeCurvature_stretch (F : MetricBundle T V) (hk : x ∈ T.source k) (i j : Fin 4) :
    (F.stretch (hT.planeStretch hs)).gaugeCurvature k i j x =
      (factor s i * factor s j) • F.gaugeCurvature k i j x := by
  have h1 {x : M} (hx : x ∈ T.source k) (i : Fin 4) :
      (F.stretch (hT.planeStretch hs)).gaugeForm k i x = factor s i • F.gaugeForm k i x := by
    have h (j : Fin 4) :
        (F.stretch (hT.planeStretch hs)).form k j x = factor s j • F.form k j x := by
      simp [MetricBundle.stretch, planeStretch, Matrix.diagonal_apply, ite_smul]
    ext p
    refine ((F.stretch (hT.planeStretch hs)).gaugeForm_apply k i x p).trans ?_
    rw [smul_apply, F.gaugeForm_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h, smul_smul, ← hT.turn_mul_factor hx, mul_smul]
      rfl
  have h2 (i j : Fin 4) := hT.frameDeriv_stretch hs hk i j
    ((F.contMDiffAt_gaugeForm hk j).mdifferentiableAt (by simp)) fun y hy => h1 hy j
  change _ - _ + ⁅_, _⁆ - ∑ m, _ • _ = (factor s i * factor s j) • (_ - _ + ⁅_, _⁆ - ∑ m, _ • _)
  rw [h2, h2, smul_sub _ (_ + _), Finset.smul_sum]
  simp only [h1 hk, hT.bracket_stretch hs hk, Ring.lie_def]
  refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun p _ => ?_)
  · simp only [smul_mul_smul_comm, mul_comm (factor s j)]
    module
  · have hp := factor_ne_zero hs p
    rw [smul_smul, smul_smul]
    congr 1
    field_simp

/-- **The curvature over the stretched product.** -/
theorem hasConstantCurvature_stretch {F : MetricBundle T V} {n : V →ₗ[ℝ] V} {c₁ c₂ : ℝ}
    (h : F.HasConstantCurvature n c₁ c₂) :
    (F.stretch (hT.planeStretch hs)).HasConstantCurvature n c₁ (s ^ 2 * c₂) where
  isParallel := ⟨h.isParallel.turn, fun hk i p => by
    simp only [MetricBundle.stretch, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [h.isParallel.form hk]⟩
  apply_apply := h.apply_apply
  inner_apply := h.inner_apply
  gaugeCurvature {k x} hk i j p := by
    rw [hT.gaugeCurvature_stretch hs F hk, smul_apply, h.gaugeCurvature hk, smul_smul]
    congr 1
    fin_cases i <;> fin_cases j <;> simp [planeForm, ← sq]

end MetricFrame.IsSurfaceTimesPlane

end FurtherProofs.InstantonKnot
