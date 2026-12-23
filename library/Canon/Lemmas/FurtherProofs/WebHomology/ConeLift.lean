/-
Charts at the vertices of a web which lift to the orbifold.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.TightWeb.ConeChart
import Canon.Lemmas.FurtherProofs.WebHomology.Bifold

/-!
# Charts at the vertices of a web

At each vertex of a web there is a chart on all of space which lifts to the orbifold by the corner
map.  It may be chosen small and such that it keeps the orientation.

## Main definition

* `FurtherProofs.WebHomology.IsConeLift b f`: the map `f` lifts the chart `b`.

## Main result

* `FurtherProofs.WebHomology.IsBifold.exists_isConeLift`
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold.OrbifoldSpace TightWeb

/-- Space is mapped along its rays. -/
private theorem isLocalDiffeomorphAt_radial {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {x : Space} {d : ℝ}
    (hd : HasDerivAt φ d (‖x‖ ^ 2)) (h0 : 0 < φ (‖x‖ ^ 2))
    (h1 : 0 < φ (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * d) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun v : Space => φ (‖v‖ ^ 2) • v) x := by
  have h2 := (hd.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul
    (hasFDerivAt_id x)
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun y => ((hφ.comp (contDiff_norm_sq ℝ)).smul contDiff_id).contDiffAt) h2 ?_
  refine (fun h => ⟨h, LinearMap.injective_iff_surjective.1 h⟩) ((injective_iff_map_eq_zero _).2
    fun v hv => ?_)
  have h3 : φ (‖x‖ ^ 2) • v + (2 * d * ⟪x, v⟫) • x = 0 := by
    rw [← hv, mul_right_comm, mul_comm, ← mul_assoc]
    simp [mul_assoc]
  have h4 := congrArg (⟪x, ·⟫) h3
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right]
    at h4
  have h5 : ⟪x, v⟫ = 0 := by
    have h6 : (φ (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * d) * ⟪x, v⟫ = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_left h1.ne'
  rw [h5, mul_zero, zero_smul, add_zero] at h3
  exact (smul_eq_zero.1 h3).resolve_left h0.ne'

/-- Space is shrunk into a ball, such that the corner map carries this to a shrinking of space. -/
private theorem isLocalDiffeomorph_shrink {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun v : Space => √(r * (√(1 + (‖v‖ ^ 2) ^ 2))⁻¹) • v := by
  intro x
  have h1 (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
  have h2 (t : ℝ) : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (h1 t)
  have h3 (t : ℝ) : 0 < r * (√(1 + t ^ 2))⁻¹ := mul_pos hr (inv_pos.2 (h2 t))
  have hc : ContDiff ℝ ∞ fun t : ℝ => √(r * (√(1 + t ^ 2))⁻¹) :=
    (contDiff_const.mul (((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => (h1 t).ne').inv
      fun t => (h2 t).ne')).sqrt fun t => (h3 t).ne'
  set t := ‖x‖ ^ 2 with ht
  have h4 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h7 := Real.sqrt_pos.2 (h3 t)
  refine isLocalDiffeomorphAt_radial hc
    ((((h4.sqrt (h1 t).ne').inv (h2 t).ne').const_mul r).sqrt (h3 t).ne') h7 ?_
  have h5 := Real.sq_sqrt (h1 t).le
  have h6 := Real.sq_sqrt (h3 t).le
  have h8 := h2 t
  simp only [Pi.inv_apply, ← ht] at *
  generalize √(r * (√(1 + t ^ 2))⁻¹) = S at *
  generalize √(1 + t ^ 2) = D at *
  rw [eq_mul_inv_iff_mul_eq₀ h8.ne'] at h6
  have h9 : S + 2 * t * (r * (-(2 * t / (2 * D)) / D ^ 2) / (2 * S)) = r / (D ^ 3 * S) := by
    field_simp
    linear_combination D ^ 2 * h6 + r * h5
  rw [h9]
  positivity

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [Orbifold.OrbifoldSpace (𝓡 3) N]

/-- The local diffeomorphism `f` to the manifold over the orbifold lies over the chart `b`, by the
corner map. -/
structure IsConeLift (b : Space → N) (f : Space → Cover (𝓡 3) N) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f
  proj_apply (x : Space) : proj (f x) = b (vertexMap x)

/-- **Charts at the vertices** which lift to the orbifold. -/
theorem IsBifold.exists_isConeLift [IsManifold (𝓡 3) ∞ N] {K V : Set N} (h : IsBifold K V)
    (o : Manifold.Orientation (𝓡 3) N) {v : N} (hv : v ∈ V) {O : Set N} (hO : IsOpen O)
    (hvO : v ∈ O) :
    ∃ (b : Space → N) (f : Space → Cover (𝓡 3) N), IsConeChart K V b ∧ IsConeLift b f ∧ b 0 = v ∧
      range b ⊆ O ∧ ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o b x := by
  obtain ⟨f, b, hf0, ⟨Φ, hΦ, hfΦ⟩, hb, e⟩ :=
    h.exists_vertex (y := lift v) ((proj_lift (I := 𝓡 3) v).symm ▸ hv)
  have hb0 : b 0 = v := by
    rw [← norm_eq_zero.1 (show ‖vertexMap 0‖ = 0 by simp [norm_vertexMap]), ← e.self_of_nhds, hf0,
      proj_lift]
  -- a small ball
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem e (Φ.open_source.mem_nhds hΦ))
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (hb.isOpenEmbedding.continuous.continuousAt
    (hO.mem_nhds (hb0.symm ▸ hvO : b 0 ∈ O)))
  set r := min ε (δ ^ 2)
  have hr : 0 < r := lt_min hε (by positivity)
  set τ := fun v : Space => √(r * (√(1 + (‖v‖ ^ 2) ^ 2))⁻¹) • v
  have hτ (x : Space) : OpenPartialHomeomorph.univBall 0 r (vertexMap x) = vertexMap (τ x) := by
    rw [univBall_zero_apply hr, vertexMap_smul (by positivity), norm_vertexMap,
      Real.sq_sqrt (by positivity)]
  have hτδ (x : Space) : τ x ∈ ball 0 δ := by
    have h3 := univBall_mem_ball hr (vertexMap x)
    rw [hτ, mem_ball_zero_iff, norm_vertexMap] at h3
    exact mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hδ.le (h3.trans_le (min_le_right _ _)))
  -- the orientation
  obtain ⟨R, hR, h3⟩ := (hb.comp_univBall hr).exists_isometry o
  obtain ⟨B, hB⟩ := exists_vertexMap_comp_eq (A := R) (Subset.antisymm
    (image_subset_iff.2 fun x hx => (hR x).2 hx) fun x hx =>
      ⟨R.symm x, (hR _).1 ((R.apply_symm_apply x).symm ▸ hx), R.apply_symm_apply x⟩)
  refine ⟨_, f ∘ τ ∘ B, (hb.comp_univBall hr).comp_isometry hR, ⟨fun x => ?_, fun x => ?_⟩, ?_,
    range_subset_iff.2 fun x => h2 (ball_subset_ball (min_le_left _ _)
      (univBall_mem_ball hr (R x))), h3⟩
  · exact (B.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp
      (hg := (isLocalDiffeomorph_shrink hr (B x)).comp (hg := ⟨Φ, (h1 (hτδ (B x))).2, hfΦ⟩))
  · refine (h1 (hτδ (B x))).1.trans ?_
    rw [← hτ, hB]
    rfl
  · simp only [Function.comp_apply, map_zero, OpenPartialHomeomorph.univBall_apply_zero, hb0]

end FurtherProofs.WebHomology
