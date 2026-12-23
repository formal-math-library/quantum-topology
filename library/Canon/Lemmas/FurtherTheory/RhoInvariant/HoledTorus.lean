/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.PuncturedTorus
import Canon.Lemmas.TopManifold.FlatSide

/-!
# A torus cut along a small circle

A circle about a point cuts the torus into a disc and a torus with a hole.  Both are flat along the
circle, so they are surfaces that it bounds.

## Main definitions and results

* `FurtherTheory.RhoInvariant.halfAnglePlane`: the plane about the point `(1, 1)` of the torus.
* `FurtherTheory.RhoInvariant.edgeCircle`: its unit circle.
* `FurtherTheory.RhoInvariant.frontier_puncturedTorus`,
  `FurtherTheory.RhoInvariant.isFlatSideAt_puncturedTorus`: the torus with a hole.
* `FurtherTheory.RhoInvariant.frontier_disc`, `FurtherTheory.RhoInvariant.isFlatSideAt_disc`: the
  disc.
-/

open Set Metric Topology TopManifold
open FundamentalGroup (puncturedTorus puncturedTorusBoundary ofTan_mem_puncturedTorus_iff)

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- The plane about the point `(1, 1)` of the torus, by the tangents of the half angles. -/
def halfAnglePlane (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (Circle.ofTan (v 0), Circle.ofTan (v 1))

/-- The tangent of the half angle is a chart of the circle. -/
theorem isOpenEmbedding_ofTan : IsOpenEmbedding Circle.ofTan := by
  have hgt : ∀ x, -1 < ((Circle.ofTan x : Circle) : ℂ).re := fun x => by
    have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
    rw [Circle.re_ofTan, lt_div_iff₀ h]
    linarith
  let e : OpenPartialHomeomorph ℝ Circle :=
    { toFun := Circle.ofTan
      invFun := Circle.tanHalf
      source := univ
      target := {a | -1 < (a : ℂ).re}
      map_source' := fun x _ => hgt x
      map_target' := fun _ _ => trivial
      left_inv' := fun x _ => by
        have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
        rw [Circle.tanHalf, Circle.re_ofTan, Circle.im_ofTan]
        field_simp
        ring
      right_inv' := fun a ha => Circle.ofTan_tanHalf ha
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := Circle.continuous_ofTan.continuousOn
      continuousOn_invFun := Circle.continuousOn_tanHalf }
  exact e.isOpenEmbedding rfl

/-- The plane is an open part of the torus. -/
theorem isOpenEmbedding_halfAnglePlane : IsOpenEmbedding halfAnglePlane :=
  (isOpenEmbedding_ofTan.prodMap isOpenEmbedding_ofTan).comp
    ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
      (Homeomorph.piFinTwo fun _ => ℝ)).isOpenEmbedding

/-- The points of the plane outside the unit disc lie on the torus with a hole. -/
theorem halfAnglePlane_mem_iff (v : EuclideanSpace ℝ (Fin 2)) :
    halfAnglePlane v ∈ puncturedTorus ↔ v ∈ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
  rw [halfAnglePlane, ofTan_mem_puncturedTorus_iff, mem_compl_iff, mem_ball_zero_iff, not_lt,
    ← one_le_sq_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The hole is the unit disc. -/
theorem compl_puncturedTorus :
    puncturedTorusᶜ = halfAnglePlane '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext p
  constructor
  · intro hp
    have hre : -1 < (p.1 : ℂ).re ∧ -1 < (p.2 : ℂ).re := by
      have hp' : ¬ (1 + 3 * (p.1 : ℂ).re) * (1 + 3 * (p.2 : ℂ).re) ≤ 4 := hp
      have a1 := Circle.re_mem_Icc p.1
      have a2 := Circle.re_mem_Icc p.2
      constructor <;> by_contra hcon <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
    have he : halfAnglePlane !₂[Circle.tanHalf p.1, Circle.tanHalf p.2] = p :=
      Prod.ext (Circle.ofTan_tanHalf hre.1) (Circle.ofTan_tanHalf hre.2)
    refine ⟨_, ?_, he⟩
    by_contra hb
    exact hp (he ▸ (halfAnglePlane_mem_iff _).2 hb)
  · rintro ⟨v, hv, rfl⟩ hp
    exact (halfAnglePlane_mem_iff v).1 hp hv

/-- The closed disc. -/
theorem closure_compl_puncturedTorus :
    closure puncturedTorusᶜ = halfAnglePlane '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [compl_puncturedTorus]
  refine subset_antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image isOpenEmbedding_halfAnglePlane.continuous).isClosed) ?_
  rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
  exact image_closure_subset_closure_image isOpenEmbedding_halfAnglePlane.continuous

/-- The circle that cuts the torus. -/
def edgeCircle : C(Circle, Circle × Circle) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(puncturedTorus, Circle × Circle)).comp
    puncturedTorusBoundary

/-- The circle has no double points. -/
theorem edgeCircle_injective : Function.Injective edgeCircle := fun z w h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Circle.ext (Complex.ext (isOpenEmbedding_ofTan.injective h1)
    (neg_injective (isOpenEmbedding_ofTan.injective h2)))

/-- The circle is the unit circle of the plane. -/
theorem range_edgeCircle :
    range edgeCircle = halfAnglePlane '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      v 0 ^ 2 + v 1 ^ 2 = 1 := fun v => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow]
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨!₂[(z : ℂ).re, -(z : ℂ).im], (hnorm _).2 ?_, rfl⟩
    simpa using Circle.re_sq_add_im_sq z
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨⟨v 0, -v 1⟩, ?_⟩, ?_⟩
    · rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linarith [(hnorm v).1 hv]
    · show (Circle.ofTan (v 0), Circle.ofTan (- -v 1)) = _
      rw [neg_neg]
      rfl

/-- The circle bounds the torus with a hole. -/
theorem frontier_puncturedTorus : frontier puncturedTorus = range edgeCircle := by
  have ho : IsOpen puncturedTorusᶜ := by
    rw [compl_puncturedTorus]
    exact isOpenEmbedding_halfAnglePlane.isOpenMap _ isOpen_ball
  rw [← frontier_compl, ho.frontier_eq, closure_compl_puncturedTorus, compl_puncturedTorus,
    ← image_sdiff isOpenEmbedding_halfAnglePlane.injective, closedBall_sdiff_ball,
    range_edgeCircle]

/-- The torus with a hole is flat along its edge. -/
theorem isFlatSideAt_puncturedTorus (p : Circle × Circle) (hp : p ∈ frontier puncturedTorus) :
    IsFlatSideAt 1 puncturedTorus p := by
  rw [frontier_puncturedTorus, range_edgeCircle] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  refine IsFlatSideAt.of_isOpenEmbedding isOpenEmbedding_halfAnglePlane ?_
  rw [show halfAnglePlane ⁻¹' puncturedTorus = (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ from
    ext halfAnglePlane_mem_iff]
  refine isFlatSideAt_compl_ball 1 v ?_
  rwa [frontier_compl, frontier_ball _ one_ne_zero]

/-- The circle bounds the disc. -/
theorem frontier_disc : frontier (closure puncturedTorusᶜ) = range edgeCircle := by
  rw [← frontier_puncturedTorus]
  exact subset_antisymm (frontier_closure_subset.trans (frontier_compl _).subset)
    fun p hp => (isFlatSideAt_puncturedTorus p hp).closure_compl.mem_frontier

/-- The disc is flat along its edge. -/
theorem isFlatSideAt_disc (p : Circle × Circle) (hp : p ∈ frontier (closure puncturedTorusᶜ)) :
    IsFlatSideAt 1 (closure puncturedTorusᶜ) p :=
  (isFlatSideAt_puncturedTorus p (frontier_puncturedTorus ▸ frontier_disc ▸ hp)).closure_compl

end FurtherTheory.RhoInvariant

end
