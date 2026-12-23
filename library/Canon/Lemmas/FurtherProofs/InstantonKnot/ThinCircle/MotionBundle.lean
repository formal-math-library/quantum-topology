/-
The odd bundle over maps of the projective plane which keep the phases of the coordinates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.LineOf
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Monomial

/-!
# The odd bundle over maps which keep the phases

Let the homogeneous coordinates of the points of the projective plane be multiplied by positive
numbers.  Such a map is covered by an isomorphism of the odd bundle.  In the gauge of the circles of
latitude it is the identity.

## Main result

* `FurtherProofs.InstantonKnot.exists_isCovered_latitudeBundle`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate InnerProductSpace
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit ProjectivePlane

variable {k l : latitudeCover.Index} {x : ProjectivePlane}

/-- The products of the coordinates of the unit vector in a line. -/
private theorem pairing_eq_lift (hk : x ∈ latitudeCover.source k) (a b : Fin 3) :
    pairing x (a, b) = latitudeCover.lift k x planeBasis.point a *
      conj (latitudeCover.lift k x planeBasis.point b) := by
  obtain ⟨i, hi⟩ := ProjectivePlane.exists_mem_affine x
  have hi' : x ∈ latitudeCover.source (some i) := hi
  have h0 := conj_mul_circle (latitudeCover.change (some i) k x)
  rw [ProjectiveCover.lift_point_eq_change hi' hk]
  obtain ⟨v, hv, rfl, h1, r, hr, h2⟩ := exists_norm_eq_one hi
  rw [latitudeCover_lift_some, lift_planeCover_point hv h1 hr h2]
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
  rw [pairing_mk hv h1]
  simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
  linear_combination -(v a * conj (v b)) * h0

/-- The first coordinate of the unit vector in the gauge of the circles of latitude is positive. -/
private theorem exists_lift_none_apply (hx : x ∈ latitudeCover.source none) :
    ∃ r > 0, latitudeCover.lift none x planeBasis.point 0 = (r : ℝ) := by
  obtain ⟨c, s, ρ, z, w, h, hc, hs, hcs, hρ, hz, hw, rfl⟩ := exists_mk_eq_of_mem hx
  refine ⟨ρ * c, mul_pos hρ hc, ?_⟩
  rw [latitudeCover_lift_none hc hs hcs hρ hz hw]
  simp [planeBasis]

section

variable {y : ProjectivePlane} (h : ∃ r, y = monomial (.refl _) r x)
  (hk : y ∈ latitudeCover.source k) (hl : x ∈ latitudeCover.source l)
include h hk hl

/-- The product of the unit vectors in two lines whose coordinates have the same phases. -/
private theorem exists_inner_lift_eq (i : Fin 3) : ∃ m > (0 : ℝ),
    latitudeCover.lift k y planeBasis.point i *
      ⟪latitudeCover.lift k y planeBasis.point, latitudeCover.lift l x planeBasis.point⟫_ℂ =
        m * latitudeCover.lift l x planeBasis.point i := by
  obtain ⟨r, rfl⟩ := h
  have h1 (a b : Fin 3) := (pairing_eq_lift hk a b).symm.trans (pairing_monomial a b)
  have hS := sum_exp_mul_share_pos (.refl _) r x
  simp only [Equiv.refl_apply, pairing_eq_lift hl] at h1 hS
  set S := ∑ l, Real.exp (r l) ^ 2 * share l x
  set u := latitudeCover.lift l x planeBasis.point
  set u' := latitudeCover.lift k (monomial (.refl _) r x) planeBasis.point
  have hu : ∃ a, u a ≠ 0 := by
    by_contra! h
    have h2 : ‖u‖ = 1 := ((latitudeCover.lift l x).norm_map _).trans planeBasis.norm_point
    exact one_ne_zero (h2.symm.trans (norm_eq_zero.2 (PiLp.ext h)))
  refine ⟨∑ a, Real.exp (r i) * Real.exp (r a) / S * ‖u a‖ ^ 2,
    Finset.sum_pos' (fun a _ => by positivity) (hu.imp fun a ha =>
      ⟨Finset.mem_univ a, by have := norm_pos_iff.2 ha; positivity⟩), ?_⟩
  rw [PiLp.inner_apply, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : u' i * ⟪u' a, u a⟫_ℂ = u' i * conj (u' a) * u a := by
    rw [RCLike.inner_apply]
    ring
  have h3 : conj (u a) * u a = (‖u a‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [h2, h1]
  push_cast
  linear_combination (Complex.exp (r i) * Complex.exp (r a) / S * u i) * h3

private theorem inner_lift_ne_zero :
    ⟪latitudeCover.lift k y planeBasis.point, latitudeCover.lift l x planeBasis.point⟫_ℂ ≠ 0 := by
  intro h0
  have h1 : ‖latitudeCover.lift l x planeBasis.point‖ = 1 :=
    ((latitudeCover.lift l x).norm_map _).trans planeBasis.norm_point
  refine one_ne_zero (h1.symm.trans (norm_eq_zero.2 (PiLp.ext fun i => ?_)))
  obtain ⟨m, hm, h2⟩ := exists_inner_lift_eq h hk hl i
  rw [h0, mul_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (Complex.ofReal_ne_zero.2 hm.ne')

end

/-- **Maps which keep the phases of the coordinates** are covered by isomorphisms of the odd
bundle, which are the identity in the gauge of the circles of latitude. -/
theorem exists_isCovered_latitudeBundle {f : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane}
    (hf : ∀ p, ∃ r, f p = monomial (.refl _) r p) : ∃ V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, V x (p * q) = V x p * V x q) ∧
        latitudeBundle.IsCovered latitudeBundle.toMetricBundle
          f.toHomeomorph.toOpenPartialHomeomorph V ∧
        ∀ x p, x ∈ latitudeCover.source none → f x ∈ latitudeCover.source none →
          latitudeBundle.turn (none : latitudeCover.Index) (f x) (V x p) =
            latitudeBundle.turn (none : latitudeCover.Index) x p := by
  set d : latitudeCover.Index → latitudeCover.Index → ProjectivePlane → ℂ := fun k l x =>
    ⟪latitudeCover.lift k (f x) planeBasis.point, latitudeCover.lift l x planeBasis.point⟫_ℂ
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  let F := (latitudeCover.toFrameCover hE).first
  have h1 {k l : latitudeCover.Index} {x : ProjectivePlane} (hk : f x ∈ latitudeCover.source k)
      (hl : x ∈ latitudeCover.source l) (p : ℍ[ℝ]) : latitudeBundle.turn k (f x)
        (lineTurn (direction (d (F (f x)) (F x) x)) p) =
          lineTurn (direction (d k l x)) (latitudeBundle.turn l x p) := by
    have hk' := (latitudeCover.toFrameCover hE).mem_source_first (f x)
    have hl' := (latitudeCover.toFrameCover hE).mem_source_first x
    have h2 : d (F (f x)) (F x) x = ((latitudeCover.change k (F (f x)) (f x))⁻¹ *
        latitudeCover.change l (F x) x : Circle) * d k l x := by
      simp only [d]
      rw [ProjectiveCover.lift_point_eq_change hk hk', ProjectiveCover.lift_point_eq_change hl hl',
        inner_smul_left, inner_smul_right, Circle.coe_mul, Circle.coe_inv_eq_conj]
      ring
    show lineTurn (latitudeCover.phase hE k (f x)) _ =
      lineTurn _ (lineTurn (latitudeCover.phase hE l x) p)
    rw [lineTurn_lineTurn, lineTurn_lineTurn, ProjectiveCover.phase_of_mem hk,
      ProjectiveCover.phase_of_mem hl, h2, direction_circle_mul _ (inner_lift_ne_zero (hf x) hk hl),
      mul_comm (direction _), ← mul_assoc, mul_inv_cancel_left]
  refine ⟨fun x => lineTurn (direction (d (F (f x)) (F x) x)), fun x => lineTurn_mul _, ?_, ?_⟩
  · intro k l x _ hk hl
    have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (d k l) x :=
      (contDiff_inner (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 3))).contMDiff.contMDiffAt.comp x
        (((ProjectiveCover.contMDiffAt_lift hk _).comp x f.contMDiff.contMDiffAt).prodMk_space
          (ProjectiveCover.contMDiffAt_lift hl _))
    refine contMDiffAt_clm_of_apply fun p => (contMDiffAt_lineTurn_direction h2
      (inner_lift_ne_zero (hf x) hk hl) p).congr_of_eventuallyEq ?_
    filter_upwards [(latitudeCover.isOpen_source l).mem_nhds hl,
      f.continuous.continuousAt ((latitudeCover.isOpen_source k).mem_nhds hk)] with y hy hy'
    exact (h1 hy' hy _).trans (congrArg _ ((latitudeBundle.turn l y).apply_symm_apply p))
  · intro x p hx hfx
    obtain ⟨r, hr, h2⟩ := exists_lift_none_apply hx
    obtain ⟨r', hr', h3⟩ := exists_lift_none_apply hfx
    obtain ⟨m, hm, h4⟩ := exists_inner_lift_eq (hf x) hfx hx 0
    have h5 : d none none x = (m * r / r' : ℝ) * (1 : Circle) := by
      rw [h2, h3] at h4
      push_cast
      rw [mul_one, eq_div_iff (Complex.ofReal_ne_zero.2 hr'.ne'), mul_comm]
      exact h4
    rw [h1 hfx hx, h5, direction_real_mul (by positivity)]
    ext <;> simp [lineTurn_apply]

end FurtherProofs.InstantonKnot
