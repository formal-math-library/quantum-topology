/-
Planes of Euclidean 3-space by a point and a normal vector, and fields along links that are
normal to the link and parallel to a plane.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.StandardCurves

/-!
# Fields parallel to a plane

A plane of `ℝ³` is given by a point and a nonzero normal vector `n`.  Along a link no tangent
line of which is parallel to `n`, the cross products of `n` with the velocities form a field
that is normal to the link and parallel to the plane; every vector normal to the link and
parallel to the plane is a multiple of it, and every such field is isotopic, through the convex
combinations, to the constant field `n`.

## Main definitions and results

* `Knot.planeThrough p n`: the plane through `p` with normal vector `n`;
  `Knot.horizontalPlane a`: the plane `z = a`.
* `Knot.exists_direction_eq_orthogonal_span`: a two-dimensional subspace of `ℝ³` is the
  orthogonal complement of a line.
* `Knot.cross_ne_zero`, `Knot.exists_eq_smul_cross`: the cross product of two independent vectors
  spans the line of the vectors perpendicular to both.
* `Knot.FramedLink.crossFramed L n`: the link `L` framed by the cross products of `n` with its
  velocities.
* `Knot.FramedLink.isotopic_blackboard_of_inner_eq_zero`: a field normal to the link and to `n`
  is isotopic to the constant field `n`.
* `Knot.FramedLink.mapEquiv K e`: the image of a framed link under a linear equivalence.
* `Knot.radialCircle`, `Knot.skewCircle`, `Knot.verticalCircle`: the plane circle with its radial
  field, with a field of its plane that is not normal to it, and with the vertical field.
-/

open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Knot

/-! ### Planes -/

/-- The plane of `ℝ³` through the point `p` with normal vector `n`: the affine subspace through
`p` whose direction is the orthogonal complement of the line spanned by `n`. -/
def planeThrough (p n : EuclideanSpace ℝ (Fin 3)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' p (ℝ ∙ n)ᗮ

/-- The horizontal plane `z = a` of `ℝ³`: the plane through `(0, 0, a)` with normal vector
`(0, 0, 1)`. -/
def horizontalPlane (a : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  planeThrough (EuclideanSpace.single 2 a) (EuclideanSpace.single 2 1)

/-- The direction of the plane with normal vector `n` is the orthogonal complement of the line
spanned by `n`. -/
theorem direction_planeThrough (p n : EuclideanSpace ℝ (Fin 3)) :
    (planeThrough p n).direction = (ℝ ∙ n)ᗮ :=
  AffineSubspace.direction_mk' p _

/-- A vector is parallel to the plane with normal vector `n` exactly when it is perpendicular to
`n`. -/
theorem mem_direction_planeThrough {p n v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ (planeThrough p n).direction ↔ ⟪v, n⟫_ℝ = 0 := by
  rw [direction_planeThrough]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left

/-- A vector is perpendicular to the plane with normal vector `n` exactly when it is a multiple
of `n`. -/
theorem mem_orthogonal_direction_planeThrough {p n w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ (planeThrough p n).directionᗮ ↔ ∃ c : ℝ, w = c • n := by
  rw [direction_planeThrough, Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

/-- The direction of the plane with a nonzero normal vector has dimension `2`. -/
theorem finrank_direction_planeThrough (p : EuclideanSpace ℝ (Fin 3))
    {n : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0) :
    Module.finrank ℝ (planeThrough p n).direction = 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  rw [direction_planeThrough]
  exact Submodule.finrank_orthogonal_span_singleton hn

/-- A vector is parallel to the horizontal planes exactly when its third coordinate vanishes. -/
theorem mem_direction_horizontalPlane {a : ℝ} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ (horizontalPlane a).direction ↔ v 2 = 0 := by
  rw [horizontalPlane, mem_direction_planeThrough, inner_eq_three]
  simp

/-- The inner product with the vertical unit vector is the third coordinate. -/
theorem inner_right_single_two (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = v 2 := by
  rw [inner_eq_three]
  simp

/-- The direction of a horizontal plane has dimension `2`. -/
theorem finrank_direction_horizontalPlane (a : ℝ) :
    Module.finrank ℝ (horizontalPlane a).direction = 2 :=
  finrank_direction_planeThrough _ (by simp)

/-- A vector is perpendicular to the horizontal planes exactly when it is vertical. -/
theorem mem_orthogonal_direction_horizontalPlane {a : ℝ} {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ (horizontalPlane a).directionᗮ ↔
      ∃ c : ℝ, w = c • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) :=
  mem_orthogonal_direction_planeThrough

/-- A two-dimensional subspace of `ℝ³` is the orthogonal complement of a line. -/
theorem exists_direction_eq_orthogonal_span {S : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    (h : Module.finrank ℝ S = 2) :
    ∃ n : EuclideanSpace ℝ (Fin 3), n ≠ 0 ∧ S = (ℝ ∙ n)ᗮ := by
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have h1 : Module.finrank ℝ Sᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal S
    omega
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h1
  refine ⟨v, fun h0 => hv (Subtype.ext h0), ?_⟩
  have e : Sᗮ = ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)) := by
    ext w
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hw
      obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · rintro ⟨c, rfl⟩
      exact Sᗮ.smul_mem c v.2
  rw [← e, Submodule.orthogonal_orthogonal]

/-! ### Cross products -/

/-- The cross product with the zero vector vanishes. -/
theorem cross_zero_right (x : EuclideanSpace ℝ (Fin 3)) : cross x 0 = 0 := by
  ext i
  fin_cases i <;> simp [cross]

/-- If a nonzero vector is not a multiple of a second vector, neither is the second of the
first. -/
theorem ne_smul_of_ne_smul {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (h : ∀ c : ℝ, y ≠ c • x) (c : ℝ) : x ≠ c • y := by
  intro hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx (by simpa using hc)
  exact h c⁻¹ (by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul])

/-- The cross product of a nonzero vector `n` with a vector that is not a multiple of `n` does
not vanish. -/
theorem cross_ne_zero {n T : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0) (h : ∀ c : ℝ, T ≠ c • n) :
    cross n T ≠ 0 := by
  intro h0
  have key := cross_cross_self n T
  rw [h0, cross_zero_right] at key
  have hnn : ⟪n, n⟫_ℝ ≠ 0 := fun h' => hn (inner_self_eq_zero.1 h')
  apply h (⟪n, T⟫_ℝ / ⟪n, n⟫_ℝ)
  have e : ⟪n, n⟫_ℝ • T = ⟪n, T⟫_ℝ • n := (sub_eq_zero.1 key.symm).symm
  rw [div_eq_inv_mul, ← smul_smul, ← e, smul_smul, inv_mul_cancel₀ hnn, one_smul]

/-- A vector perpendicular to two independent vectors of `ℝ³` is a multiple of their cross
product. -/
theorem exists_eq_smul_cross {n T w : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0)
    (h : ∀ c : ℝ, T ≠ c • n) (hT : ⟪w, T⟫_ℝ = 0) (hw : ⟪w, n⟫_ℝ = 0) :
    ∃ c : ℝ, w = c • cross n T := by
  have hc0 : ⟪cross n T, cross n T⟫_ℝ ≠ 0 := fun h' =>
    cross_ne_zero hn h (inner_self_eq_zero.1 h')
  have key : ⟪w, cross n T⟫_ℝ ^ 2 = ⟪w, w⟫_ℝ * ⟪cross n T, cross n T⟫_ℝ := by
    rw [inner_cross_sq n T w, inner_cross_cross, real_inner_comm w T, hT, hw]
    ring
  refine ⟨⟪w, cross n T⟫_ℝ / ⟪cross n T, cross n T⟫_ℝ, ?_⟩
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm w (cross n T)]
  field_simp
  nlinarith [key]

/-! ### Fields normal to a link and parallel to a plane -/

namespace FramedLink

variable {m : ℕ}

/-- The link `L` framed by the cross products of the vector `n` with its velocities: a field
normal to the link and perpendicular to `n`.  It is defined when `n` is not zero and no tangent
line of `L` is parallel to `n`. -/
def crossFramed (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) (h : ∀ i t (c : ℝ), deriv (L i) t ≠ c • n) :
    FramedLink (EuclideanSpace ℝ (Fin 3)) m :=
  withFraming L (fun i t => cross n (deriv (L i) t))
    (fun i => contDiff_cross contDiff_const (contDiff_infty_iff_deriv.1 (L.contDiff i)).2)
    (fun i t => by
      show cross n (deriv (L i) (t + 2 * Real.pi)) = cross n (deriv (L i) t)
      rw [NormalBand.periodic_deriv (L.periodic i) t])
    (fun i t c hc => by
      have h0 : ⟪cross n (deriv (L i) t), cross n (deriv (L i) t)⟫_ℝ = 0 := by
        nth_rewrite 2 [hc]
        rw [inner_smul_right, inner_cross_right, mul_zero]
      exact cross_ne_zero hn (h i t) (inner_self_eq_zero.1 h0))

/-- The link under the framed link `crossFramed L n`. -/
@[simp] theorem crossFramed_toLink
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) (h : ∀ i t (c : ℝ), deriv (L i) t ≠ c • n) :
    (crossFramed L n hn h).toLink = L := rfl

/-- The field of `crossFramed L n` is the cross product of `n` with the velocity. -/
theorem crossFramed_framing
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) (h : ∀ i t (c : ℝ), deriv (L i) t ≠ c • n)
    (i : Fin m) (t : ℝ) :
    (crossFramed L n hn h).framing i t = cross n (deriv (L i) t) := rfl

/-- A field that is normal to the link and perpendicular to a vector `n`, no tangent line of the
link being parallel to `n`, is isotopic to the constant field `n`: no convex combination of the
two is tangent to the link. -/
theorem isotopic_blackboard_of_inner_eq_zero (K : FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ∀ i t (c : ℝ), n ≠ c • deriv (K.toLink i) t)
    (hT : ∀ i t, ⟪K.framing i t, deriv (K.toFun i) t⟫_ℝ = 0)
    (hv : ∀ i t, ⟪K.framing i t, n⟫_ℝ = 0) :
    K.IsotopicB (blackboard K.toLink n hn) := by
  refine isotopic_of_framing_segment K _ (fun _ _ => rfl) ?_
  intro u _ i t c hc
  rw [blackboard_framing] at hc
  have h1 := congrArg (fun w => ⟪K.framing i t, w⟫_ℝ) hc
  simp only [inner_add_right, inner_smul_right, hv i t, hT i t, mul_zero, add_zero] at h1
  have hvv : ⟪K.framing i t, K.framing i t⟫_ℝ ≠ 0 := fun h0 =>
    K.framing_ne_zero i t (inner_self_eq_zero.1 h0)
  have hu : 1 - u = 0 := (mul_eq_zero.1 h1).resolve_right hvv
  rw [hu, zero_smul, zero_add, show u = 1 from le_antisymm (sub_nonneg.1 hu.ge)
      (sub_nonpos.1 hu.le), one_smul] at hc
  exact hn i t c hc

/-! ### Images under linear equivalences -/

/-- The velocity of the image of the curves of a framed link under a continuous linear
equivalence is the image of the velocity. -/
theorem deriv_toLink_mapEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : FramedLink F m) (e : F ≃L[ℝ] F) (i : Fin m) (t : ℝ) :
    deriv (K.toLink.mapEquiv e i) t = e (deriv (K.toLink i) t) := by
  have h : HasDerivAt (fun s => e (K.toLink i s)) (e (deriv (K.toLink i) t)) t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((K.toLink.contDiff i).differentiable (by simp) t).hasDerivAt
  exact h.deriv

/-- The image of a framed link under a continuous linear equivalence: the curves and the vectors
of the field are carried by the equivalence. -/
def mapEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : FramedLink F m)
    (e : F ≃L[ℝ] F) : FramedLink F m where
  toLink := K.toLink.mapEquiv e
  framing i t := e (K.framing i t)
  contDiff_framing' i := e.contDiff.comp (K.contDiff_framing i)
  periodic_framing' i t := congrArg e (K.periodic_framing i t)
  not_tangent' i t c hc := by
    have hd : deriv ((K.toLink.mapEquiv e).toFun i) t = e (deriv (K.toFun i) t) :=
      K.deriv_toLink_mapEquiv e i t
    rw [hd, ← map_smul] at hc
    exact K.not_tangent i t c (e.injective hc)

/-- The curves of the image of a framed link under a continuous linear equivalence. -/
@[simp] theorem mapEquiv_toFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : FramedLink F m) (e : F ≃L[ℝ] F) (i : Fin m) (t : ℝ) :
    (K.mapEquiv e).toFun i t = e (K.toFun i t) := rfl

/-- The field of the image of a framed link under a continuous linear equivalence. -/
@[simp] theorem mapEquiv_framing {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : FramedLink F m) (e : F ≃L[ℝ] F) (i : Fin m) (t : ℝ) :
    (K.mapEquiv e).framing i t = e (K.framing i t) := rfl

/-- The velocity of the image of a framed link under a continuous linear equivalence. -/
theorem deriv_mapEquiv_toFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : FramedLink F m) (e : F ≃L[ℝ] F) (i : Fin m) (t : ℝ) :
    deriv ((K.mapEquiv e).toFun i) t = e (deriv (K.toFun i) t) :=
  K.deriv_toLink_mapEquiv e i t

end FramedLink

/-! ### Fields on the plane circle -/

/-- The position vector of the plane circle is nowhere a multiple of its velocity. -/
theorem unknotCurve_ne_smul_deriv (t c : ℝ) : unknotCurve t ≠ c • deriv unknotCurve t := by
  rw [(hasDerivAt_unknotCurve t).deriv]
  intro h
  have h0 : Real.cos t = c * -Real.sin t := by
    simpa [unknotCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have h1 : Real.sin t = c * Real.cos t := by
    simpa [unknotCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have key : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by
    have e1 : Real.cos t ^ 2 = Real.cos t * (c * -Real.sin t) := by rw [← h0]; exact pow_two _
    have e2 : Real.sin t ^ 2 = Real.sin t * (c * Real.cos t) := by rw [← h1]; exact pow_two _
    rw [e1, e2]
    ring
  rw [Real.sin_sq_add_cos_sq] at key
  exact one_ne_zero key

/-- The velocity of the plane circle. -/
theorem deriv_unknot_toFun (t : ℝ) :
    deriv (unknot.toFun 0) t = !₂[-Real.sin t, Real.cos t, 0] :=
  (hasDerivAt_unknotCurve t).deriv

/-- The plane circle has no vertical tangent line. -/
theorem deriv_unknot_toFun_ne_smul_single (t c : ℝ) :
    deriv (unknot.toFun 0) t ≠ c • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by
  rw [deriv_unknot_toFun]
  intro hc
  have h0 : -Real.sin t = 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hc
  have h1 : Real.cos t = 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hc
  have h2 := Real.sin_sq_add_cos_sq t
  rw [h1, neg_eq_zero.1 h0] at h2
  norm_num at h2

/-- The unknot with the radial field `(cos t, sin t, 0)`: the field lies in the plane of the
circle and points away from its centre. -/
def radialCircle : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  FramedLink.withFraming unknot (fun _ => unknotCurve) (fun _ => contDiff_unknotCurve)
    (fun _ => periodic_unknotCurve) (fun _ t c => unknotCurve_ne_smul_deriv t c)

/-- The unknot with the field `(cos t - sin t, sin t + cos t, 0)`, the sum of the radial field
and of the velocity: the field lies in the plane of the circle, but it is not normal to the
circle. -/
def skewCircle : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  FramedLink.withFraming unknot (fun _ t => unknotCurve t + deriv unknotCurve t)
    (fun _ => contDiff_unknotCurve.add (contDiff_infty_iff_deriv.1 contDiff_unknotCurve).2)
    (fun _ t => by
      show unknotCurve (t + 2 * Real.pi) + deriv unknotCurve (t + 2 * Real.pi) = _
      rw [periodic_unknotCurve t, NormalBand.periodic_deriv periodic_unknotCurve t])
    (fun _ t c hc => unknotCurve_ne_smul_deriv t (c - 1) (by
      have hc' : unknotCurve t + deriv unknotCurve t = c • deriv unknotCurve t := hc
      rw [sub_smul, one_smul, ← hc']
      simp))

/-- The vertical vector `(0, 0, 1)` is nowhere a multiple of the velocity of the plane circle. -/
theorem single_ne_smul_deriv_unknotCurve (t c : ℝ) :
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv unknotCurve t := by
  rw [(hasDerivAt_unknotCurve t).deriv]
  intro h
  have h2 : (1 : ℝ) = c * 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  simp at h2

/-- The unknot with the constant vertical field `(0, 0, 1)`, perpendicular to the plane of the
circle. -/
def verticalCircle : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  FramedLink.blackboard unknot (EuclideanSpace.single 2 1)
    (fun _ t c => single_ne_smul_deriv_unknotCurve t c)

end Knot

end
