/-
The covariant derivative of the image of a section under a field of linear maps, in a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces

/-!
# Fields of linear maps in a gauge

Let `Y` be a field of linear maps between the fibres of two metric bundles over one manifold, for
two Riemannian metrics.  The covariant derivative of `Y u` is that of `u`, carried over by `Y`, up
to a term of order zero, which is computed from the potentials in a gauge.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.read_gradient_field`: the formula.
* `FurtherProofs.InstantonKnot.MetricBundle.norm_gradient_field_le`: the bound.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' W} {k : T.Index} {k' : T'.Index} {x : M}
  {S : Matrix (Fin n) (Fin n) ℝ} {Y Z : M → V →L[ℝ] W} {u : M → V}

/-- **The covariant derivative of the image of a section** under a field of linear maps, in a
gauge. -/
theorem read_gradient_field (hk : x ∈ T.source k) (hk' : x ∈ T'.source k')
    (hS : ∀ i, T'.gauge k' i x = ∑ l, S i l • T.gauge k l x)
    (hZ : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] W) Z x)
    (hYZ : ∀ᶠ y in 𝓝 x, ∀ p, F'.turn k' y (Y y p) = Z y (F.turn k y p)) (hu : F.IsDiffAt u x)
    (i : Fin n) : F'.forms.read k' (F'.gradient fun y => Y y (u y)) x i =
      ∑ l, S i l • Z x (F.forms.read k (F.gradient u) x l) +
        (frameDeriv (T'.gauge k') i Z x (F.read k u x) + F'.gaugeForm k' i x (Z x (F.read k u x)) -
          ∑ l, S i l • Z x (F.gaugeForm k l x (F.read k u x))) := by
  have hb := (isDiffAt_iff hk).1 hu
  have h1 : F'.read k' (fun y => Y y (u y)) =ᶠ[𝓝 x] fun y => Z y (F.read k u y) :=
    hYZ.mono fun y hy => hy _
  have h2 : F'.IsDiffAt (fun y => Y y (u y)) x :=
    (isDiffAt_iff hk').2 ((hZ.clm_apply hb).congr_of_eventuallyEq h1)
  have h3 : frameDeriv (T'.gauge k') i (F'.read k' fun y => Y y (u y)) x =
      frameDeriv (T'.gauge k') i Z x (F.read k u x) +
        Z x (frameDeriv (T'.gauge k') i (F.read k u) x) :=
    (congrArg (fun L : TangentSpace I x →L[ℝ] W => L (T'.gauge k' i x)) h1.mfderiv_eq).trans
      (frameDeriv_fun_bilin _ _ (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hZ hb)
  have h4 : frameDeriv (T'.gauge k') i (F.read k u) x =
      ∑ l, S i l • frameDeriv (T.gauge k) l (F.read k u) x := by
    unfold frameDeriv
    rw [hS, map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  rw [forms_read_gradient hk' h2, h3, h4, h1.self_of_nhds]
  simp only [forms_read_gradient hk hu, map_add, map_sum, map_smul, smul_add,
    Finset.sum_add_distrib]
  abel

/-- **The covariant derivative of the image of a section** is bounded by that of the section and the
section itself. -/
theorem norm_gradient_field_le (hk : x ∈ T.source k) (hk' : x ∈ T'.source k')
    (hS : ∀ i, T'.gauge k' i x = ∑ l, S i l • T.gauge k l x)
    (hZ : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] W) Z x)
    (hYZ : ∀ᶠ y in 𝓝 x, ∀ p, F'.turn k' y (Y y p) = Z y (F.turn k y p)) {C : ℝ≥0}
    (hSC : ∀ i l, |S i l| ≤ C) (hZC : ‖Z x‖ ≤ C)
    (hdC : ∀ i, ‖(frameDeriv (T'.gauge k') i Z x : V →L[ℝ] W)‖ ≤ C)
    (hFC : ∀ i, ‖F.gaugeForm k i x‖ ≤ C) (hFC' : ∀ i, ‖F'.gaugeForm k' i x‖ ≤ C)
    (hu : F.IsDiffAt u x) : ‖F'.gradient (fun y => Y y (u y)) x‖ ≤
      √n * (n * C ^ 2 + C + C ^ 2 + n * C ^ 3) * (‖F.gradient u x‖ + ‖u x‖) := by
  have h0 : ‖F.read k u x‖ = ‖u x‖ := (F.turn k x).norm_map _
  have h1 : ‖F.forms.read k (F.gradient u) x‖ = ‖F.gradient u x‖ := (F.forms.turn k x).norm_map _
  have hZ' (p : V) : ‖Z x p‖ ≤ C * ‖p‖ := (Z x).le_of_opNorm_le hZC p
  have hsum {v : Fin n → V} {c : ℝ} (hv : ∀ l, ‖v l‖ ≤ c) (i : Fin n) :
      ‖∑ l, S i l • Z x (v l)‖ ≤ n * (C * (C * c)) := by
    refine (norm_sum_le_of_le (n := fun _ => C * (C * c)) _ fun l _ => ?_).trans_eq (by simp)
    rw [norm_smul]
    exact mul_le_mul (hSC i l) ((hZ' _).trans (mul_le_mul_of_nonneg_left (hv l) C.coe_nonneg))
      (norm_nonneg _) C.coe_nonneg
  rw [← (F'.forms.turn k' x).norm_map, mul_assoc]
  refine norm_le_of_forall (by positivity) fun i => ?_
  refine (congrArg norm (read_gradient_field hk hk' hS hZ hYZ hu i)).trans_le ?_
  have h2 := hsum (fun l => (PiLp.norm_apply_le (F.forms.read k (F.gradient u) x) l).trans_eq h1) i
  have h3 := hsum (fun l => (F.gaugeForm k l x).le_of_opNorm_le (hFC l) (F.read k u x)) i
  have h4 := ContinuousLinearMap.le_of_opNorm_le _ (hdC i) (F.read k u x)
  have h5 := ((F'.gaugeForm k' i x).le_of_opNorm_le (hFC' i) _).trans
    (mul_le_mul_of_nonneg_left (hZ' (F.read k u x)) C.coe_nonneg)
  rw [h0] at h3 h4 h5
  refine (norm_add_le _ _).trans ((add_le_add h2 ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h4 h5)) h3))).trans ?_)
  have h6 : 0 ≤ (C + C ^ 2 + n * C ^ 3 : ℝ) * ‖F.gradient u x‖ + n * C ^ 2 * ‖u x‖ := by
    positivity
  linarith

end FurtherProofs.InstantonKnot.MetricBundle
