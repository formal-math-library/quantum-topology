import Canon.Published2.NormalGaussMap.LevelSet
import Canon.TangleGeneral.Values.Proofs.Hemispheres.GaussLabel

/-!
# The labels of an equation are its Gauss map

A family of tangles that is cut out by one equation is labelled by the unit vectors of the gradient
of the equation along the plane in which it lies. Over each parameter these labels are the Gauss map
of the tangle there, as a level set in this plane.

## Main definitions

* `Published2.Links.NormalGaussMap.sliceFunction`: the equation over a parameter, on the plane.
* `Published2.Links.NormalGaussMap.levelPoint`: a point of the tangle, in the plane.

## Main results

* `Published2.Links.NormalGaussMap.sliceFunction_eq_zero_iff`: its zeros are the points of the
  tangle.
* `Published2.Links.NormalGaussMap.gaussDirection_eq_unitNormal`: the labels are the Gauss map of
  this level set.
-/

open HigherBord HigherTangle TangleGeneral.Values TangleGeneral.Values.Equation
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

namespace Published2.Links.NormalGaussMap

variable {c m l : ℕ} {K : Fin (c + 1 + m) → ℕ} (H : Equation c m l K)

open Classical in
/-- The equation over a parameter, as a function on the plane of the last coordinates. Outside the
boxes it has the value one. -/
def sliceFunction (s : ExtSimplex l) (u : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if point (radiusEmbed c m u) s ∈ boxFamily H.I then
    H.eqn ((point (radiusEmbed c m u) s).1, s.1) else 1

/-- The zeros of the function are the points of the tangle over the parameter. -/
theorem sliceFunction_eq_zero_iff (s : ExtSimplex l) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    sliceFunction H s u = 0 ↔ IsZero H.I H.eqn (point (radiusEmbed c m u) s) := by
  have h (a : Fin c) : radiusEmbed c m u (Sum.inr (fixedAxis a)) = 0 :=
    radiusEmbed_of_lt c m u _ a.2
  by_cases hu : point (radiusEmbed c m u) s ∈ boxFamily H.I <;> simp [sliceFunction, IsZero, h, hu]

/-- At its zeros, the gradient of the function is the gradient of the equation along the plane. -/
theorem gradient_sliceFunction (s : ExtSimplex l) {u : EuclideanSpace ℝ (Fin (m + 1))}
    (hu : sliceFunction H s u = 0) :
    ∇ (sliceFunction H s) u = H.gaussVector (point (radiusEmbed c m u) s) := by
  set q := point (radiusEmbed c m u) s
  let C : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] (Fin (c + 1 + m) → ℝ) :=
    (ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj (Sum.inr i)).comp
      (radiusEmbed c m).toContinuousLinearMap
  have hd : HasFDerivAt (fun v ↦ H.eqn (C v, s.1))
      (((fderiv ℝ H.eqn (q.1, s.1)).comp (ContinuousLinearMap.inl ℝ _ _)).comp C) u :=
    (HasFDerivAt.comp (g := H.eqn) (C u) (H.contDiff_eqn.differentiable (by simp) _).hasFDerivAt
      (hasFDerivAt_prodMk_left (C u) s.1)).comp u C.hasFDerivAt
  have he : ∀ᶠ v in nhds u, sliceFunction H s v = H.eqn (C v, s.1) := by
    have ho := (isOpen_setOf_mem_boxFamily 0 H.I s).preimage (radiusEmbed c m).continuous
    filter_upwards [ho.mem_nhds ((sliceFunction_eq_zero_iff H s u).1 hu).2.2] with v hv
    exact if_pos hv
  have hg : ((fderiv ℝ H.eqn (q.1, s.1)).comp (ContinuousLinearMap.inl ℝ _ _)).comp C =
      InnerProductSpace.toDual ℝ _ (H.gaussVector q) := by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun _ ℝ).toBasis.ext fun k ↦ ?_)
    have hC : C (EuclideanSpace.single k 1) = Pi.single (sphereAxis c k) 1 := by
      ext i
      simp [C, radiusEmbed_single, radiusIndex, sphereAxis, Pi.single_apply]
    simp [hC, EuclideanSpace.inner_single_right, TangleGeneral.Values.gradient, q]
  exact (hasGradientAt_iff_hasFDerivAt.2 (hg ▸ hd.congr_of_eventuallyEq he)).gradient

/-- The gradient of the function vanishes at none of its zeros. -/
theorem gradient_sliceFunction_ne_zero (s : ExtSimplex l) (u : EuclideanSpace ℝ (Fin (m + 1)))
    (hu : sliceFunction H s u = 0) : ∇ (sliceFunction H s) u ≠ 0 := by
  rw [gradient_sliceFunction H s hu]
  exact H.gaussVector_ne_zero ((sliceFunction_eq_zero_iff H s u).1 hu)

variable {H}

/-- A point of the tangle lies in the plane of its last coordinates. -/
theorem radiusEmbed_toLp (q : TangleGeneral.Labels.points H.carrier) :
    radiusEmbed c m (WithLp.toLp 2 fun i ↦ q.1.1 (radiusIndex c m i)) = q.1.1 := by
  ext (i | i)
  · exact i.elim0
  rcases lt_or_ge (i : ℕ) c with h | h
  · exact (radiusEmbed_of_lt c m _ i h).trans (q.2.1 ⟨i, h⟩).symm
  · obtain ⟨k, rfl⟩ := exists_sphereAxis h
    exact radiusEmbed_radiusIndex c m _ k

/-- A point of the tangle, as a point of the level set in the plane. -/
def levelPoint (q : TangleGeneral.Labels.points H.carrier) : sliceFunction H q.1.2 ⁻¹' {0} :=
  ⟨WithLp.toLp 2 fun i ↦ q.1.1 (radiusIndex c m i),
    (sliceFunction_eq_zero_iff H _ _).2 (by rw [radiusEmbed_toLp]; exact q.2)⟩

/-- **The labels of a family of tangles that is cut out by one equation are its Gauss map.** Over
each parameter, the label of a point is the unit normal vector of the tangle as a level set in the
plane of the last coordinates. -/
theorem gaussDirection_eq_unitNormal (q : TangleGeneral.Labels.points H.carrier) :
    H.gaussDirection q = Published2.NormalGaussMap.unitNormal (sliceFunction H q.1.2)
      (gradient_sliceFunction_ne_zero H q.1.2) (levelPoint q) := by
  refine Subtype.ext ?_
  have h := gradient_sliceFunction H q.1.2 (levelPoint q).2
  rw [show radiusEmbed c m (levelPoint q).1 = q.1.1 from radiusEmbed_toLp q] at h
  simp only [Published2.NormalGaussMap.unitNormal, h, gaussDirection]

end Published2.Links.NormalGaussMap
