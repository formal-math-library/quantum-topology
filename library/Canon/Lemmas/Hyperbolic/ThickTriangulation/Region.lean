/-
The cone over the tubes and its projection to the axes.
-/
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Covering

/-!
# The region of the tubes

The region is the cone over the insides of the wide tubes. The orthogonal projection to the plane
of the axis of the tube does not depend on the frame, and the segments towards it stay in the
tube.

## Main results

* `Hyperbolic.ThickTriangulation.tubeRegion`, `tubeBase`: the region and the projection.
* `Hyperbolic.ThickTriangulation.tubeBase_eq`, `exists_ray_point`: the frame of a ray.
-/

noncomputable section

open Complex ComplexConjugate Matrix MatrixGroups Set

namespace Hyperbolic

namespace ThickTriangulation

open SiteCells

/-- The point of a multiple of the vector of a point. -/
theorem rayPoint_smul_ofPoint {c : ℝ} (hc : 0 < c) (p : UpperHalfSpace) {x : Space}
    (hx : x ∈ future) (he : x = c • ofPoint p) : rayPoint x hx = p := by
  have hq : √(quad x) = c := by
    rw [he, quad_smul, quad_ofPoint, mul_one, Real.sqrt_sq hc.le]
  have h := smul_ofPoint_rayPoint hx
  rw [hq] at h
  exact ofPoint_injective (smul_right_injective Space hc.ne' (h.trans he))

/-- The point of the ray of a congruent vector. -/
theorem rayPoint_congruence (A : SL(2, ℂ)) {x : Space} (hx : x ∈ future) :
    rayPoint (congruence A x) (congruence_mem_future A hx) = A • rayPoint x hx :=
  rayPoint_smul_ofPoint (Real.sqrt_pos.2 hx.2) _ _ (by
    rw [← congruence_ofPoint, ← map_smul, smul_ofPoint_rayPoint])

/-- A congruence followed by its inverse. -/
theorem congruence_inv_congruence (A : SL(2, ℂ)) (x : Space) :
    congruence A⁻¹ (congruence A x) = x := by
  rw [← Module.End.mul_apply (congruence A⁻¹), ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply]

/-- The vector of a point on the ray from the axis through a point. -/
theorem exists_ray_point (p : UpperHalfSpace) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ q : UpperHalfSpace, ∃ k : ℝ, 0 < k ∧ radius q ≤ radius p ∧ (c = 0 → radius q = 0) ∧
      ((ofPoint p).1, (ofPoint p).2.1, c • (ofPoint p).2.2) = k • ofPoint q := by
  set y : Space := ((ofPoint p).1, (ofPoint p).2.1, c • (ofPoint p).2.2) with hy
  have hq : quad y = 1 + radius p ^ 2 - c ^ 2 * radius p ^ 2 := by
    simp only [quad, hy, Complex.real_smul, map_mul, normSq_eq_norm_sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, norm_ofPoint, fst_mul_snd_ofPoint]
  have h1 : 1 ≤ quad y := by
    rw [hq]
    have := mul_le_of_le_one_left (sq_nonneg (radius p)) (pow_le_one₀ hc.1 hc.2 (n := 2))
    linarith
  have hyf : y ∈ future := ⟨(ofPoint_mem_future p).1, by linarith⟩
  have hk1 : 1 ≤ √(quad y) := Real.one_le_sqrt.2 h1
  have he := smul_ofPoint_rayPoint hyf
  have hn : √(quad y) * radius (rayPoint y hyf) = c * radius p := by
    have := congrArg (fun v : Space => ‖v.2.2‖) he
    simpa [hy, norm_mul, norm_ofPoint, abs_of_nonneg hc.1,
      abs_of_nonneg (Real.sqrt_nonneg _)] using this
  refine ⟨rayPoint y hyf, √(quad y), one_pos.trans_le hk1, ?_, fun h0 => ?_, he.symm⟩
  · calc radius (rayPoint y hyf) ≤ √(quad y) * radius (rayPoint y hyf) :=
          le_mul_of_one_le_left (radius_nonneg _) hk1
      _ = c * radius p := hn
      _ ≤ radius p := mul_le_of_le_one_left (radius_nonneg p) hc.2
  · rw [h0, zero_mul, mul_eq_zero] at hn
    exact hn.resolve_left (one_pos.trans_le hk1).ne'

/-- Between a vector and its projection, in the frame. -/
theorem congruence_ray (P : SL(2, ℂ)) (x : Space) (c : ℝ) :
    congruence P (axisProj P x + c • (x - axisProj P x)) =
      ((congruence P x).1, (congruence P x).2.1, c • (congruence P x).2.2) := by
  have e : congruence P (axisProj P x) = planeProj (congruence P x) := by
    simp only [axisProj, LinearMap.comp_apply]
    have h := congruence_inv_congruence P⁻¹ (planeProj (congruence P x))
    rwa [inv_inv] at h
  rw [map_add, map_smul, map_sub, e]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [planeProj]

/-- The projection of a point of a ray is the foot of the ray. -/
theorem axisProj_ray (P : SL(2, ℂ)) (x : Space) (c : ℝ) :
    axisProj P (axisProj P x + c • (x - axisProj P x)) = axisProj P x := by
  conv_lhs => rw [axisProj, LinearMap.comp_apply, LinearMap.comp_apply, ← axisProj, congruence_ray]
  simp [axisProj, planeProj]

/-- The component away from an axis, as values at points. -/
theorem polar_sub_axisProj (P : SL(2, ℂ)) (p q : UpperHalfSpace) :
    polar (ofPoint q) (ofPoint p - axisProj P (ofPoint p)) =
      -2 * ((ofPoint (P • q)).2.2 * conj (ofPoint (P • p)).2.2).re := by
  have e : congruence P (ofPoint p - axisProj P (ofPoint p)) =
      (0, 0, (ofPoint (P • p)).2.2) := by
    have h := congruence_ray P (ofPoint p) 0
    rw [zero_smul, add_zero, congruence_ofPoint] at h
    rw [map_sub, congruence_ofPoint, h]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  rw [← polar_congruence P, congruence_ofPoint, e, polar_apply]
  simp

variable (H : Subgroup SL(2, ℂ)) (K : Scale)

/-- The cone over the insides of the wide tubes. -/
def tubeRegion : Set Space :=
  {x | ∃ hx : x ∈ future, ∃ P, IsTube H K.E P ∧ InTube H K.E P (rayPoint x hx)}

open Classical in
/-- The projection to the axis of the tube, and the identity off the tubes. -/
def tubeBase (x : Space) : Space :=
  if h : x ∈ tubeRegion H K then axisProj h.2.choose x else x

variable {H} {K}

/-- **The projection in any frame of the tube.** -/
theorem tubeBase_eq (hH : IsLift H) {x : Space} (hx : x ∈ future) {P : SL(2, ℂ)}
    (hP : IsTube H K.E P) (hp : InTube H K.E P (rayPoint x hx)) :
    tubeBase H K x = axisProj P x := by
  classical
  have hmem : x ∈ tubeRegion H K := ⟨hx, P, hP, hp⟩
  rw [tubeBase, dif_pos hmem]
  have h := K.isAxial_of_near hH hp hmem.2.choose_spec.2 ((dist_self _).le.trans zero_le_one)
  rw [← axisProj_isAxial_mul h P, inv_mul_cancel_right]

/-- The segment from the axis to a point of a tube lies in the tube. -/
theorem ray_mem_tube {x : Space} (hx : x ∈ future) {P : SL(2, ℂ)}
    (hp : InTube H K.E P (rayPoint x hx)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ hy : axisProj P x + c • (x - axisProj P x) ∈ future,
      InTube H K.E P (rayPoint _ hy) ∧ (c = 0 → radius (P • rayPoint _ hy) = 0) := by
  obtain ⟨q, k, hk, hq, hq0, he⟩ := exists_ray_point (P • rayPoint x hx) hc
  set y := axisProj P x + c • (x - axisProj P x) with hy
  have hy' : y = (√(quad x) * k) • ofPoint (P⁻¹ • q) := by
    rw [← congruence_ofPoint, ← map_smul, ← congruence_inv_congruence P y, hy, congruence_ray,
      mul_smul, ← he]
    congr 1
    conv_lhs => rw [← smul_ofPoint_rayPoint hx, map_smul, congruence_ofPoint]
    simp [Prod.smul_mk, mul_left_comm]
  have hpos : 0 < √(quad x) * k := mul_pos (Real.sqrt_pos.2 hx.2) hk
  have hf : y ∈ future := hy' ▸ smul_mem_future hpos (ofPoint_mem_future _)
  refine ⟨hf, ?_⟩
  rw [rayPoint_smul_ofPoint hpos _ hf hy', smul_inv_smul]
  refine ⟨?_, hq0⟩
  rw [InTube, smul_inv_smul]
  exact hq.trans_lt hp

/-- The points of one tube form an open set of the cone. -/
theorem isOpen_tubeCone (P : SL(2, ℂ)) :
    IsOpen {x | ∃ hx : x ∈ future, InTube H K.E P (rayPoint x hx)} := by
  have h : IsOpen {x : future | radius (P • rayPoint x.1 x.2) < tubeRadius H K.E P} :=
    isOpen_lt (continuous_radius.comp ((continuous_const_smul P).comp continuous_rayPoint))
      continuous_const
  have := isOpen_future.isOpenMap_subtype_val _ h
  convert this using 1
  ext x
  exact ⟨fun ⟨hx, h⟩ => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨y, hy⟩, h, he⟩ => he ▸ ⟨hy, h⟩⟩

/-- The region is open. -/
theorem isOpen_tubeRegion : IsOpen (tubeRegion H K) := by
  have : tubeRegion H K = ⋃ (P : SL(2, ℂ)) (_ : IsTube H K.E P),
      {x | ∃ hx : x ∈ future, InTube H K.E P (rayPoint x hx)} := by
    ext x
    simp only [tubeRegion, mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun ⟨hx, P, hP, hp⟩ => ⟨P, hP, hx, hp⟩, fun ⟨P, hP, hx, hp⟩ => ⟨hx, P, hP, hp⟩⟩
  rw [this]
  exact isOpen_biUnion fun P _ => isOpen_tubeCone P

/-- The region is invariant under positive scalings, with the same point. -/
theorem rayPoint_smul {c : ℝ} (hc : 0 < c) {x : Space} (hx : x ∈ future) :
    rayPoint (c • x) (smul_mem_future hc hx) = rayPoint x hx :=
  rayPoint_smul_ofPoint (mul_pos hc (Real.sqrt_pos.2 hx.2)) _ _ (by
    rw [mul_smul, smul_ofPoint_rayPoint])

/-- The region is a cone. -/
theorem smul_mem_tubeRegion {c : ℝ} (hc : 0 < c) {x : Space} (hx : x ∈ tubeRegion H K) :
    c • x ∈ tubeRegion H K := by
  obtain ⟨hxf, P, hP, hp⟩ := hx
  exact ⟨smul_mem_future hc hxf, P, hP, by rwa [rayPoint_smul hc hxf]⟩

/-- The region is invariant under the group. -/
theorem congruence_mem_tubeRegion {A : SL(2, ℂ)} (hA : A ∈ H) {x : Space}
    (hx : x ∈ tubeRegion H K) : congruence A x ∈ tubeRegion H K := by
  obtain ⟨hxf, P, hP, hp⟩ := hx
  refine ⟨congruence_mem_future A hxf, P * A⁻¹, ?_, ?_⟩
  · rwa [IsTube, tubeRadius_mul_mem (H.inv_mem hA)]
  · rwa [inTube_mul_mem (H.inv_mem hA), rayPoint_congruence, inv_smul_smul]

/-- The projection is equivariant. -/
theorem tubeBase_congruence (hH : IsLift H) {A : SL(2, ℂ)} (hA : A ∈ H) {x : Space}
    (hx : x ∈ tubeRegion H K) :
    tubeBase H K (congruence A x) = congruence A (tubeBase H K x) := by
  obtain ⟨hxf, P, hP, hp⟩ := hx
  rw [tubeBase_eq hH hxf hP hp, ← axisProj_mul]
  refine tubeBase_eq hH (congruence_mem_future A hxf) ?_ ?_
  · rwa [IsTube, tubeRadius_mul_mem (H.inv_mem hA)]
  · rwa [inTube_mul_mem (H.inv_mem hA), rayPoint_congruence, inv_smul_smul]

/-- The projection is continuous on the region. -/
theorem continuousOn_tubeBase (hH : IsLift H) : ContinuousOn (tubeBase H K) (tubeRegion H K) := by
  rintro x ⟨hx, P, hP, hp⟩
  refine (ContinuousAt.continuousWithinAt ?_)
  exact (axisProj P).continuous_of_finiteDimensional.continuousAt.congr
    (Filter.eventually_of_mem ((isOpen_tubeCone P).mem_nhds ⟨hx, hp⟩)
      fun y ⟨hy, hyp⟩ => (tubeBase_eq hH hy hP hyp).symm)

end ThickTriangulation

end Hyperbolic
