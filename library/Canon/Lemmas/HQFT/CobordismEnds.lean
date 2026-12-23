/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.OddRow
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The two ends of a cobordism as one map

A cobordism of homotopy quantum field theory carries its incoming and its outgoing end as two
maps into the total space.  Joined, they are one map from the disjoint union of the ends onto
the boundary, the inverse of a boundary identification.  This file proves that the joined map is
a smooth closed embedding with injective differential whose image is the boundary, and computes
its differential on each end.

It also records two facts on the annulus `ℝ/ℤ × [0, 1]` of `Canon.Models.Annulus`: it is
connected, and the chart signs of each of its orientations are constant.

## Main statements

* `mfderiv_sumElim_inl`, `mfderiv_sumElim_inr`: the differential of a map defined on a disjoint
  union, at a point of a summand, is the differential of its restriction.
* `HQFT.Cobordism.isClosedEmbedding_sumElim_incl`, `HQFT.Cobordism.contMDiff_sumElim_incl`,
  `HQFT.Cobordism.injective_mfderiv_sumElim_incl`, `HQFT.Cobordism.range_sumElim_incl`: the joined
  ends of a cobordism.
* `Canon.Models.Annulus.sign_manifoldOrientation_ann`: an orientation of the annulus has one
  chart sign.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

section Sum

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The differential of the restriction of a map on a disjoint union to the left summand is its
differential at the point of the left summand. -/
theorem mfderiv_comp_inl {f : M ⊕ M' → N} {a : M} (h : MDifferentiableAt I J f (Sum.inl a)) :
    mfderiv I J (f ∘ Sum.inl) a = mfderiv I J f (Sum.inl a) := by
  rw [mfderiv_comp a h (hasMFDerivAt_inl (I := I) (M' := M')).mdifferentiableAt,
    hasMFDerivAt_inl.mfderiv]
  exact ContinuousLinearMap.comp_id _

/-- The differential of the restriction of a map on a disjoint union to the right summand is
its differential at the point of the right summand. -/
theorem mfderiv_comp_inr {f : M ⊕ M' → N} {a : M'} (h : MDifferentiableAt I J f (Sum.inr a)) :
    mfderiv I J (f ∘ Sum.inr) a = mfderiv I J f (Sum.inr a) := by
  rw [mfderiv_comp a h (hasMFDerivAt_inr (I := I) (M := M)).mdifferentiableAt,
    hasMFDerivAt_inr.mfderiv]
  exact ContinuousLinearMap.comp_id _

/-- The differential of a map on a disjoint union, at a point of the left summand, is the
differential of its restriction to that summand. -/
theorem mfderiv_sumElim_inl {f : M → N} {g : M' → N} {a : M}
    (h : MDifferentiableAt I J (Sum.elim f g) (Sum.inl a)) :
    mfderiv I J (Sum.elim f g) (Sum.inl a) = mfderiv I J f a :=
  (mfderiv_comp_inl h).symm

/-- The differential of a map on a disjoint union, at a point of the right summand, is the
differential of its restriction to that summand. -/
theorem mfderiv_sumElim_inr {f : M → N} {g : M' → N} {a : M'}
    (h : MDifferentiableAt I J (Sum.elim f g) (Sum.inr a)) :
    mfderiv I J (Sum.elim f g) (Sum.inr a) = mfderiv I J g a :=
  (mfderiv_comp_inr h).symm

/-- The differential of a map on a disjoint union composed with the exchange of the summands,
at a point of the left summand, is its differential at the same point of the right summand. -/
theorem mfderiv_comp_swap_inl {f : M ⊕ M' → N} {a : M'}
    (hf : MDifferentiableAt I J f (Sum.inr a)) :
    mfderiv I J (f ∘ Sum.swap) (Sum.inl a) = mfderiv I J f (Sum.inr a) := by
  have hs : MDifferentiableAt I I (@Sum.swap M' M) (Sum.inl a) :=
    (ContMDiff.swap (n := 1) _).mdifferentiableAt one_ne_zero
  have h : MDifferentiableAt I J (f ∘ Sum.swap) (Sum.inl a) :=
    MDifferentiableAt.comp (f := @Sum.swap M' M) (Sum.inl a) hf hs
  exact (mfderiv_comp_inl h).symm.trans (mfderiv_comp_inr hf)

/-- The differential of a map on a disjoint union composed with the exchange of the summands,
at a point of the right summand, is its differential at the same point of the left summand. -/
theorem mfderiv_comp_swap_inr {f : M ⊕ M' → N} {a : M}
    (hf : MDifferentiableAt I J f (Sum.inl a)) :
    mfderiv I J (f ∘ Sum.swap) (Sum.inr a) = mfderiv I J f (Sum.inl a) := by
  have hs : MDifferentiableAt I I (@Sum.swap M' M) (Sum.inr a) :=
    (ContMDiff.swap (n := 1) _).mdifferentiableAt one_ne_zero
  have h : MDifferentiableAt I J (f ∘ Sum.swap) (Sum.inr a) :=
    MDifferentiableAt.comp (f := @Sum.swap M' M) (Sum.inr a) hf hs
  exact (mfderiv_comp_inr h).symm.trans (mfderiv_comp_inl hf)

end Sum

/-- The product of two signs is positive exactly when they are equal. -/
theorem Int.units_cast_mul_pos_iff (u v : ℤˣ) : 0 < (((u * v : ℤˣ) : ℤ) : ℝ) ↔ v = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp

/-- The product of two signs is negative exactly when they are opposite. -/
theorem Int.units_cast_mul_neg_iff (u v : ℤˣ) : (((u * v : ℤˣ) : ℤ) : ℝ) < 0 ↔ v = -u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp

namespace HQFT

/-- In dimension zero the boundary determinant is `-1`: the frame is the outward normal
alone. -/
theorem boundaryOrientationDet_zero
    (A : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin (0 + 1))) :
    boundaryOrientationDet A = -1 := by
  simp [boundaryOrientationDet]

/-- The boundary determinant of an injective linear map into the boundary hyperplane is not
zero: the outward normal and the images of the basis vectors are linearly independent. -/
theorem boundaryOrientationDet_ne_zero_of_injective {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hA : Function.Injective A) (h0 : ∀ v, A v 0 = 0) : boundaryOrientationDet A ≠ 0 := by
  intro h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hsum : ∀ (w : EuclideanSpace ℝ (Fin n)) i,
      ∑ k, A (EuclideanSpace.single k 1) i * w k = A w i := by
    intro w i
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp [map_sum, map_smul, mul_comm]
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k => v k.succ with hwdef
  have hrow : ∀ i, -(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) i) * v 0 + A w i = 0 := by
    intro i
    have := congrFun hMv i
    rw [← hsum w i]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hwdef] using this
  have hv0 : v 0 = 0 := by simpa [h0] using hrow 0
  have hAw : A w = 0 := by
    ext i
    simpa [hv0] using hrow i
  have hw : w = 0 := hA (hAw.trans (map_zero A).symm)
  apply hv
  funext j
  refine Fin.cases hv0 (fun k => ?_) j
  exact congrFun (congrArg WithLp.ofLp hw) k

end HQFT

namespace HQFT.Cobordism

universe u

variable {n : ℕ} (W : HQFT.Cobordism.{u} n)

/-- The joined ends of a cobordism are smooth. -/
theorem contMDiff_sumElim_incl :
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (Sum.elim W.incl₀ W.incl₁) :=
  ContMDiff.sumElim W.contMDiff₀ W.contMDiff₁

/-- The joined ends of a cobordism are a closed embedding: each end is one and the two ends are
disjoint. -/
theorem isClosedEmbedding_sumElim_incl : IsClosedEmbedding (Sum.elim W.incl₀ W.incl₁) :=
  (W.isClosedEmbedding₀.continuous.sumElim W.isClosedEmbedding₁.continuous).isClosedEmbedding
    (W.isClosedEmbedding₀.injective.sumElim W.isClosedEmbedding₁.injective fun a b h =>
      Set.disjoint_left.1 W.disjoint_range ⟨a, rfl⟩ ⟨b, h.symm⟩)

/-- The image of the joined ends of a cobordism is the boundary of the total space. -/
theorem range_sumElim_incl :
    range (Sum.elim W.incl₀ W.incl₁) = (𝓡∂ (n + 1)).boundary W.W := by
  rw [Sum.elim_range, W.range_union]

/-- The differential of the joined ends at a point of the incoming end is the differential of
the incoming end. -/
theorem mfderiv_sumElim_incl_inl (m : W.base₀.M) :
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.elim W.incl₀ W.incl₁) (Sum.inl m) =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.incl₀ m :=
  mfderiv_sumElim_inl ((W.contMDiff_sumElim_incl _).mdifferentiableAt (by simp))

/-- The differential of the joined ends at a point of the outgoing end is the differential of
the outgoing end. -/
theorem mfderiv_sumElim_incl_inr (m : W.base₁.M) :
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.elim W.incl₀ W.incl₁) (Sum.inr m) =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.incl₁ m :=
  mfderiv_sumElim_inr ((W.contMDiff_sumElim_incl _).mdifferentiableAt (by simp))

/-- The joined ends of a cobordism have injective differential at every point. -/
theorem injective_mfderiv_sumElim_incl (y : W.base₀.M ⊕ W.base₁.M) :
    Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.elim W.incl₀ W.incl₁) y) := by
  cases y with
  | inl m =>
    rw [W.mfderiv_sumElim_incl_inl m]
    exact Bordism.HQFTBridge.injective_mfderiv_incl₀ W m
  | inr m =>
    rw [W.mfderiv_sumElim_incl_inr m]
    exact Bordism.HQFTBridge.injective_mfderiv_incl₁ W m

end HQFT.Cobordism

namespace Bordism.HQFTBridge

open Canon.Models.Annulus

/-- On the annulus `ℝ/ℤ × [0, 1]`, the boundary determinant at a point of the circle at height
`0` is `-1`: the outward normal followed by the image of the positive tangent of the circle is a
negative frame. -/
theorem boundaryOrientationDet_oddRowAnnulus_inl (θ : Circ) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ (1 + 1))
      (Sum.elim oddRowAnnulus.incl₀ oddRowAnnulus.incl₁) (Sum.inl θ)) = -1 := by
  rw [oddRowAnnulus.mfderiv_sumElim_incl_inl θ]
  show HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt false)) θ) = -1
  rw [(incl_affine false θ).2, oddRow_boundaryOrientationDet_eq]
  simp [vec, fl]

/-- On the annulus `ℝ/ℤ × [0, 1]`, the boundary determinant at a point of the circle at height
`1` is `1`: the outward normal followed by the image of the positive tangent of the circle is a
positive frame. -/
theorem boundaryOrientationDet_oddRowAnnulus_inr (θ : Circ) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ (1 + 1))
      (Sum.elim oddRowAnnulus.incl₀ oddRowAnnulus.incl₁) (Sum.inr θ)) = 1 := by
  rw [oddRowAnnulus.mfderiv_sumElim_incl_inr θ]
  show HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt true)) θ) = 1
  rw [(incl_affine true θ).2, oddRow_boundaryOrientationDet_eq]
  simp [vec, fl]

end Bordism.HQFTBridge

namespace Canon.Models.Annulus

/-- The annulus `ℝ/ℤ × [0, 1]` is connected. -/
theorem preconnectedSpace_ann : PreconnectedSpace Ann :=
  haveI : PreconnectedSpace Circ := ⟨isPreconnected_univ_circ⟩
  inferInstance

/-- An orientation of the annulus has the same chart sign at all points: the transition maps of
its charts have determinant one, and the annulus is connected. -/
theorem sign_manifoldOrientation_ann (o : HQFT.ManifoldOrientation (𝓡∂ 2) Ann) (p q : Ann) :
    o.sign p = o.sign q := by
  have := preconnectedSpace_ann
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_) p q
  filter_upwards [o.eventually_coherent x, det_tangentCoordChange_ann x] with y hy hd
  rw [hd, mul_one] at hy
  rcases Int.units_eq_one_or (o.sign x) with hx | hx <;>
    rcases Int.units_eq_one_or (o.sign y) with hy' | hy' <;>
    rw [hx, hy'] at hy ⊢ <;> norm_num at hy

end Canon.Models.Annulus
