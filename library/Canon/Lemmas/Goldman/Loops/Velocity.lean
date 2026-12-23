/-
Velocities of curves on an oriented surface, read in charts, and the sign of a crossing.
-/
import Canon.Diagram.Plane
import Canon.Goldman.LoopBracket
import Canon.Lemmas.Goldman.Diagram.System
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Manifold.Orientation.Euclidean

/-!
# Velocities and crossing signs on an oriented surface

A curve of a surface has at each parameter a velocity, read in the preferred chart at its point.
Two vectors at a point which are read in another chart change by the coordinate change, whose
determinant has the sign that compares the two charts by the orientation.

* `Goldman.orientSign o p`: the orientation at `p` against the standard one of the plane.
* `Goldman.crossingSign o β t v`: the sign with which a vector `v` at `β t` crosses `β` there.
* `Goldman.intersectionSign_eq_crossingSign`: the sign in Goldman's bracket is such a sign.
* `Goldman.eventually_sign_mul_sign_planeDet`: the crossing sign read in a chart near a point.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff Real
open Diagram (planeDet)

noncomputable section

namespace Goldman

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The velocity only depends on the curve near the parameter. -/
theorem pathVelocity_congr {f g : ℝ → S} {τ : ℝ} (h : f =ᶠ[𝓝 τ] g) :
    pathVelocity (𝓡 2) f τ = pathVelocity (𝓡 2) g τ := by
  unfold pathVelocity
  rw [h.mfderiv_eq]
  rfl

variable [IsManifold (𝓡 2) ∞ S]

/-- A curve read in the preferred chart at a nearby point has as derivative the coordinate change
applied to its velocity. -/
theorem hasDerivAt_chart_comp {g : ℝ → S} {τ : ℝ} {p : S}
    (hg : MDifferentiableAt 𝓘(ℝ) (𝓡 2) g τ)
    (hp : g τ ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).source) :
    HasDerivAt (fun σ => chartAt (EuclideanSpace ℝ (Fin 2)) p (g σ))
      (tangentCoordChange (𝓡 2) (g τ) p (g τ) (pathVelocity (𝓡 2) g τ)) τ := by
  have h1 := hasMFDerivAt_extChartAt (I := 𝓡 2) hp
  rw [mfderiv_chartAt_eq_tangentCoordChange hp] at h1
  have h3 : HasFDerivAt (fun σ => chartAt (EuclideanSpace ℝ (Fin 2)) p (g σ))
      ((tangentCoordChange (𝓡 2) (g τ) p (g τ)).comp
        (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡 2) g τ)) τ :=
    hasMFDerivAt_iff_hasFDerivAt.1 (h1.comp τ hg.hasMFDerivAt)
  exact h3.hasDerivAt

omit [IsManifold (𝓡 2) ∞ S] in
/-- The velocity of a closed curve at `t * exp u`, as the velocity of the curve
`σ ↦ β (t * exp σ)`. -/
theorem pathVelocity_mul_circleExp (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t : Circle) (u : ℝ) :
    pathVelocity (𝓡 2) (fun σ => β (t * Circle.exp σ)) u = circleVelocity β (t * Circle.exp u) := by
  have hg : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun σ : ℝ => β (t * Circle.exp σ)) u :=
    ((β.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt
      (by simp) : _)
  have hh : HasFDerivAt (fun σ : ℝ => u + σ) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).const_add u
  have key := hg.hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 2)
      (fun σ : ℝ => β (t * Circle.exp u * Circle.exp σ)) 0
      ((mfderiv 𝓘(ℝ) (𝓡 2) (fun σ : ℝ => β (t * Circle.exp σ)) u).comp
        (ContinuousLinearMap.id ℝ ℝ)) := by
    have e : (fun σ : ℝ => β (t * Circle.exp u * Circle.exp σ)) =
        (fun σ : ℝ => β (t * Circle.exp σ)) ∘ fun σ => u + σ := by
      funext σ
      rw [Function.comp_apply, Circle.exp_add, mul_assoc]
    rw [e]
    have key' : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun σ : ℝ => β (t * Circle.exp σ)) (u + 0)
        (mfderiv 𝓘(ℝ) (𝓡 2) (fun σ : ℝ => β (t * Circle.exp σ)) u) := by
      rw [add_zero]
      exact key
    exact key'.comp 0 hh.hasMFDerivAt
  unfold pathVelocity circleVelocity
  rw [h1.mfderiv]
  rfl

/-- Coordinate changes multiply the determinant of two vectors by their determinant. -/
theorem planeDet_map (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v w : EuclideanSpace ℝ (Fin 2)) :
    planeDet (L v) (L w) =
      LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
        planeDet v w := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : ∀ x : EuclideanSpace ℝ (Fin 2), x = x 0 • b 0 + x 1 • b 1 := by
    intro x
    ext i
    fin_cases i <;> simp [b]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hv : L v = v 0 • L (b 0) + v 1 • L (b 1) := by
    conv_lhs => rw [hb v]
    simp only [map_add, map_smul]
  have hw : L w = w 0 • L (b 0) + w 1 • L (b 1) := by
    conv_lhs => rw [hb w]
    simp only [map_add, map_smul]
  simp only [planeDet, hv, hw, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe]
  ring

/-- The orientation at a point against the standard orientation of the plane: `1` or `-1`. -/
def orientSign (o : Manifold.Orientation (𝓡 2) S) (p : S) : ℤˣ :=
  open Classical in
  if @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (o.toFun p)
      ((Manifold.Orientation.euclidean 2).toFun 0) then 1 else -1

/-- The sign of the orientation as a real number. -/
theorem orientSign_cast (o : Manifold.Orientation (𝓡 2) S) (p : S) :
    ((orientSign o p : ℤ) : ℝ) = o.sign ((Manifold.Orientation.euclidean 2).toFun 0) p := by
  unfold orientSign Manifold.Orientation.sign
  split_ifs <;> simp

/-- The signs of an orientation agree with the determinants of the coordinate changes. -/
theorem eventually_orientSign_mul_det_pos (o : Manifold.Orientation (𝓡 2) S) (p : S) :
    ∀ᶠ q in 𝓝 p, 0 < (((orientSign o p * orientSign o q : ℤˣ) : ℤ) : ℝ) *
      LinearMap.det (tangentCoordChange (𝓡 2) q p q :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  filter_upwards [o.eventually_sign_mul_det_pos ((Manifold.Orientation.euclidean 2).toFun 0) p]
    with q hq
  rw [Units.val_mul, Int.cast_mul, orientSign_cast, orientSign_cast]
  exact lt_of_lt_of_eq hq (congrArg (· * _) (mul_comm _ _))

/-- A change of coordinates near a point multiplies the sign of the determinant by the product of
the two orientation signs. -/
theorem eventually_sign_mul_sign_planeDet (o : Manifold.Orientation (𝓡 2) S) (p : S) :
    ∀ᶠ q in 𝓝 p, q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).source ∧ ∀ v w,
      (orientSign o p : ℤ) * (SignType.sign (planeDet (tangentCoordChange (𝓡 2) q p q v)
          (tangentCoordChange (𝓡 2) q p q w)) : ℤ) =
        (orientSign o q : ℤ) * (SignType.sign (planeDet v w) : ℤ) := by
  filter_upwards [eventually_orientSign_mul_det_pos o p,
    (chartAt (EuclideanSpace ℝ (Fin 2)) p).open_source.mem_nhds (mem_chart_source _ p)]
    with q hdet hq
  refine ⟨hq, fun v w => ?_⟩
  have hq' : q ∈ (extChartAt (𝓡 2) p).source := by rwa [extChartAt_source]
  have hqq : q ∈ (extChartAt (𝓡 2) q).source := mem_extChartAt_source q
  set L := tangentCoordChange (𝓡 2) q p q with hL
  set M := tangentCoordChange (𝓡 2) p q q with hM
  have hinv : ∀ x, M (L x) = x := fun x => by
    rw [hL, hM, tangentCoordChange_comp ⟨⟨hqq, hq'⟩, hqq⟩, tangentCoordChange_self hqq]
  have hmul : LinearMap.det (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
      LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
    rw [← LinearMap.det_comp,
      show (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = LinearMap.id from
        LinearMap.ext hinv, LinearMap.det_id]
  rw [planeDet_map, sign_mul]
  have hsign : (SignType.sign (LinearMap.det
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) : ℤ) =
        ((orientSign o p * orientSign o q : ℤˣ) : ℤ) := by
    rcases Int.units_eq_one_or (orientSign o p * orientSign o q) with he | he <;> rw [he] at hdet ⊢
    · rw [sign_pos (by simp only [Units.val_one, Int.cast_one, one_mul] at hdet; nlinarith)]
      simp
    · rw [sign_neg (by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hdet
        nlinarith)]
      simp
  rw [SignType.coe_mul, hsign, Units.val_mul]
  rcases Int.units_eq_one_or (orientSign o p) with hp | hp <;> simp [hp]

/-- The sign with which a vector `v` at the point `β t` crosses the closed curve `β` there: `1`
if `(v, β')` is positive for the orientation, `-1` if negative. -/
def crossingSign (o : Manifold.Orientation (𝓡 2) S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t : Circle)
    (v : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  (orientSign o (β t) : ℤ) * (SignType.sign (planeDet v (circleVelocity β t)) : ℤ)

open scoped Classical in
/-- The chosen volume form of an orientation of the plane has the sign of the determinant, times
the sign of the orientation against the standard one. -/
theorem sign_someVector_apply
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ((SignType.sign ((Module.Ray.someVector w) fun i =>
        ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) : SignType) : ℤ) =
      (if w = (Manifold.Orientation.euclidean 2).toFun 0 then 1 else -1) *
        (SignType.sign (planeDet u v) : ℤ) := by
  set b := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) with hbdef
  have hω : (Manifold.Orientation.euclidean 2).toFun 0 = b.orientation :=
    (Basis.orientation_reindex _ _).symm
  have hdet : b.det (fun i => ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) = planeDet u v := by
    rw [hbdef, Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix, planeDet]
    ring
  rcases _root_.Orientation.eq_or_eq_neg w b.orientation (by simp) with rfl | rfl
  · rw [hω, if_pos rfl, one_mul, ← hdet]
    obtain ⟨c, hc, hc'⟩ := ((ray_eq_iff _ b.det_ne_zero).1
      (Module.Ray.someVector_ray b.orientation)).exists_pos_right
      (Module.Ray.someVector_ne_zero _) b.det_ne_zero
    rw [hc', AlternatingMap.smul_apply, smul_eq_mul, sign_mul, sign_pos hc, one_mul]
  · rw [hω, if_neg fun h => Module.Ray.ne_neg_self b.orientation h.symm, ← hdet]
    have h := Module.Ray.someVector_ray (-b.orientation)
    rw [Basis.orientation, neg_rayOfNeZero] at h
    obtain ⟨c, hc, hc'⟩ := ((ray_eq_iff _ _).1 h).exists_pos_right
      (Module.Ray.someVector_ne_zero _) (neg_ne_zero.2 b.det_ne_zero)
    rw [show Module.Ray.someVector (-b.orientation) = c • -b.det from hc',
      AlternatingMap.smul_apply, AlternatingMap.neg_apply, smul_eq_mul, sign_mul, sign_pos hc,
      one_mul, Left.sign_neg, SignType.coe_neg, neg_one_mul]

/-- The intersection sign of two closed curves is the crossing sign of the velocity of the
first. -/
theorem intersectionSign_eq_crossingSign (o : Manifold.Orientation (𝓡 2) S)
    (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) {s t : Circle} (h : α s = β t) :
    intersectionSign o α β s t = crossingSign o β t (circleVelocity α s) := by
  rw [crossingSign, ← h, intersectionSign]
  refine (sign_someVector_apply (o.toFun (α s)) _ _).trans ?_
  unfold orientSign
  split_ifs <;> rfl

/-- The crossing sign is the same for positive multiples of a vector. -/
theorem crossingSign_smul (o : Manifold.Orientation (𝓡 2) S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (t : Circle)
    {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin 2)) :
    crossingSign o β t (c • v) = crossingSign o β t v := by
  have h : planeDet (c • v) (circleVelocity β t) = c * planeDet v (circleVelocity β t) := by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [crossingSign, crossingSign, h, sign_mul, sign_pos hc, one_mul]

end Goldman

end
