/-
Bundles over four-orbifolds which are cones near a point are flat there.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConformalMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Conformal
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Cone

/-!
# Flat cones

Let a four-orbifold with a bundle be a cone near a point.  On the cylinder over the link some
connection does not depend on the time, and its curvature decays towards the vertex as it is bounded
in the metric of the cone.  So it is flat.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsConeAt.exists_curvature_eq_zero`
-/

open scoped ContDiff Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap translate)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : SliceDatum J} {q : M} {c : OpenPartialHomeomorph (ℝ × N.Slice) M} {r : ℝ}

/-- **Cones are flat**: some connection has no curvature near the vertex. -/
theorem IsConeAt.exists_curvature_eq_zero (h : F.IsConeAt N q c r) :
    ∃ A, F.IsConnection A ∧ ∀ x ∈ c.target, ∀ k l, F.curvature A k l x = 0 := by
  obtain ⟨U, B, b, hb, hB, A, β, hA, hβ⟩ := h.exists_static
  have hs {p : ℝ × N.Slice} : p ∈ c.source ↔ 0 < p.1 := by rw [h.source_eq]; rfl
  have h0 (p : ℝ × N.Slice) : 0 < (r * Real.exp (-p.1))⁻¹ :=
    inv_pos.2 (mul_pos h.radius_pos (Real.exp_pos _))
  have hl : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × N.Slice => (r * Real.exp (-p.1))⁻¹ := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => (r * Real.exp (-t))⁻¹ :=
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).inv fun t =>
        (mul_pos h.radius_pos (Real.exp_pos _)).ne'
    exact h1.contMDiff.comp contMDiff_fst
  have hR (p : ℝ × N.Slice) (hp : p ∈ c.source) : (r * Real.exp (-p.1))⁻¹ • B p ∈
      Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    hb.smul_mem_specialOrthogonalGroup h.isPositive hp (inv_pos.1 (h0 p)) (hB p (hs.1 hp))
  have hD {p : ℝ × N.Slice} (hp : 0 < p.1) : (fun p : ℝ × N.Slice => liftForm (β p.2)) =ᶠ[𝓝 p]
      fun p => formMap (B p) (U p).symm (A (c p)) + b p := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with z hz using
      (hβ z hz).symm
  -- the curvature of the connection which does not depend on the time
  have h1 {p : ℝ × N.Slice} (hp : 0 < p.1) (i m : Fin 4) :
      N.bundle.cylinder.curvature (fun p => liftForm (β p.2)) i m p =
        (U p).symm (PropertyP.rotated (B p) (fun a b => F.curvature A a b (c p)) i m) :=
    (curvature_congr (hD hp) i m).trans (hb.curvature_eq_of_stretch
      (G := N.frame.cylinder.conformal hl h0) (fun _ => rfl) hR (hs.2 hp) (hA.1.isSmoothAt _) i m)
  have h2 {p : ℝ × N.Slice} (hp : 0 < p.1) {s : ℝ} (hps : 0 ≤ s) (i m : Fin 4) :
      N.bundle.cylinder.curvature (fun p => liftForm (β p.2)) i m p =
        N.bundle.cylinder.curvature (fun p => liftForm (β p.2)) i m (p.1 + s, p.2) := by
    have h3 : 0 < (p.1 + s, p.2).1 := add_pos_of_pos_of_nonneg hp hps
    have h4 : N.bundle.cylinder.forms.IsSmoothAt (fun p => liftForm (β p.2)) (p.1 + s, p.2) :=
      ((hb.isSmoothAt_form (hs.2 h3) (hA.1.isSmoothAt _)).add
        (hb.isSmoothAt_shift (hs.2 h3))).congr_of_eventuallyEq (hD h3)
    exact curvature_comp (F := N.bundle.cylinder) (F' := N.bundle.cylinder)
      (A := fun p => liftForm (β p.2)) (j := translate N.Slice s)
      (N.bundle.toMetricBundle.isIdentification_translate s) (mem_univ p) h4.isDiffAt i m
  have hρ {p : ℝ × N.Slice} (hp : 0 < p.1) (k l : Fin 4) : |B p k l| ≤ r * Real.exp (-p.1) := by
    have h3 := congrFun (congrFun (hB p hp) k) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, ← sq] at h3
    exact abs_le_of_sq_le_sq (h3 ▸ Finset.single_le_sum (f := fun l => B p k l ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ l)) (inv_pos.1 (h0 p)).le
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ x in 𝓝 q, ∀ a b, ‖F.curvature A a b x‖ ≤ C := by
    have h3 := (hA.isSmooth_curvature.continuous_norm.tendsto q).eventually_le_const (lt_add_one _)
    exact ⟨_, h3.mono fun x hx a b => (PiLp.norm_apply_le
      (WithLp.toLp 2 fun b => F.curvature A a b x) b).trans ((PiLp.norm_apply_le
        (WithLp.toLp 2 fun a => WithLp.toLp 2 fun b => F.curvature A a b x) a).trans hx)⟩
  have h3 {p : ℝ × N.Slice} (hp : 0 < p.1) :
      PropertyP.rotated (B p) (fun a b => F.curvature A a b (c p)) = 0 := by
    funext i m
    have h4 : Tendsto (fun s : ℝ => c (p.1 + s, p.2)) atTop (𝓝 q) :=
      h.tendsto.comp (tendsto_comap_iff.2 (tendsto_atTop_add_const_left _ p.1 tendsto_id))
    have h5 : Tendsto (fun s : ℝ => 16 * (r * Real.exp (-(p.1 + s))) ^ 2 * C) atTop (𝓝 0) := by
      have h6 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_atTop_add_const_left _ p.1 tendsto_id)
      simpa using (((h6.const_mul r).pow 2).const_mul 16).mul_const C
    refine norm_le_zero_iff.1 ?_
    rw [← (U p).symm.norm_map, ← h1 hp]
    refine ge_of_tendsto h5 ?_
    filter_upwards [h4.eventually hC, eventually_ge_atTop 0] with s hs hs0
    have h6 : 0 < (p.1 + s, p.2).1 := add_pos_of_pos_of_nonneg hp hs0
    rw [h2 hp hs0, h1 h6, LinearIsometryEquiv.norm_map]
    have h7 (a b : Fin 4) : ‖(B (p.1 + s, p.2) i a * B (p.1 + s, p.2) m b) •
        F.curvature A a b (c (p.1 + s, p.2))‖ ≤ (r * Real.exp (-(p.1 + s))) ^ 2 * C := by
      have hc := (inv_pos.1 (h0 (p.1 + s, p.2))).le
      rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (mul_le_mul (hρ h6 i a) (hρ h6 m b) (abs_nonneg _) hc) (hs a b)
        (norm_nonneg _) (mul_nonneg hc hc)
    refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => h7 a b).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  refine ⟨A, hA, fun x hx k l => ?_⟩
  have h4 := hs.1 (c.map_target hx)
  have h5 := congrArg (PropertyP.rotated (B (c.symm x))⁻¹) (h3 h4)
  rw [PropertyP.rotated_rotated, Matrix.nonsing_inv_mul _
    (hb.det_pos h.isPositive (c.map_target hx)).ne'.isUnit, PropertyP.rotated_one,
    c.right_inv hx] at h5
  refine (congrFun (congrFun h5 k) l).trans ?_
  simp [PropertyP.rotated]

end FurtherProofs.Orbifold.QuaternionBundle
