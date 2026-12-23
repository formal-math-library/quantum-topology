/-
Balls about points of two components of a link, as the feet of a one-handle.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Manifold3.OrientedSurgery

/-!
# Balls about points of a link

A tube of a link gives balls in which the link is a diameter.

## Main definitions

* `FurtherNotions.KnotFloer.tubeFoot T c j`: the ball about the point with parameter `0` of the
  component `c j` of the link; its first axis runs along the link if `j` is true, and against it
  otherwise.

## Main results

* `FurtherNotions.KnotFloer.eq_of_tubeFoot_eq`: the balls are embedded and disjoint.
* `FurtherNotions.KnotFloer.tubeFoot_mem_carrier`: the link is the first axis.
* `FurtherNotions.KnotFloer.preservesAt_tubeFoot`: the orientations.
-/

open Set Metric Function Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

/-- The coordinates of a solid torus about a point of its core, as a function on three-space: the
first axis runs along the core if `j` is true, and against it otherwise. -/
def footCoord (j : Bool) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  ((bif j then 1 else -1 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
        (-(EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))))

/-- The coordinates of a point near the core. -/
theorem footCoord_apply (j : Bool) (y : EuclideanSpace ℝ (Fin 3)) :
    footCoord j y = ((bif j then 1 else -1) * y 0, ⟨y 1, -y 2⟩) := rfl

/-- The coordinates are positive if the first axis runs against the core, and negative otherwise. -/
theorem preservesAt_footCoord (j : Bool) (y : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (bif j then -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
        else Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (footCoord j) y := by
  have hdet : (Manifold3.realComplexBasis.det fun i =>
      footCoord j (EuclideanSpace.single i 1)) = bif j then -1 else 1 := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    cases j <;> simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, footCoord_apply]
  have hd := (congrArg Manifold3.realComplexBasis.det (funext fun i : Fin 3 => show
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (footCoord j) y ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) =
      footCoord j (EuclideanSpace.single i 1) by
    rw [(footCoord j).hasMFDerivAt.mfderiv, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl)).trans hdet
  cases j
  · exact Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
      Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      Manifold3.realComplexBasis (Basis.orientation_reindex _ _).symm
      Manifold3.stdOrientationRealComplex_eq (one_pos.trans_eq hd.symm)
  · exact Manifold.Orientation.preservesAt_neg_of_basis_det_neg finrank_euclideanSpace_fin
      Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      Manifold3.realComplexBasis (Basis.orientation_reindex _ _).symm
      Manifold3.stdOrientationRealComplex_eq (hd.trans_lt neg_one_lt_zero)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (c : Bool → Fin n)

/-- The ball about the point with parameter `0` of the component `c j` of a link, in the coordinates
of a tube. -/
def tubeFoot (j : Bool) (y : EuclideanSpace ℝ (Fin 3)) : M := T (c j) (footCoord j y)

/-- The coordinates of the ball extend smoothly to three-space. -/
theorem contMDiff_tubeFoot (j : Bool) : ContMDiff (𝓡 3) (𝓡 3) ∞ (tubeFoot T c j) :=
  (T.contMDiff_self (c j)).comp (footCoord j).contMDiff

variable {T c}

/-- The balls about points of distinct components are embedded and disjoint. -/
theorem eq_of_tubeFoot_eq (hc : Injective c) {j j' : Bool} {y y' : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ ball 0 1) (hy' : y' ∈ ball 0 1) (e : tubeFoot T c j y = tubeFoot T c j' y') :
    j = j' ∧ y = y' := by
  obtain ⟨h₁, h₂, k, hk⟩ := T.injective e
  obtain rfl := hc h₁
  have hn := abs_lt.1 ((PiLp.norm_apply_le y 0).trans_lt (mem_ball_zero_iff.1 hy))
  have hn' := abs_lt.1 ((PiLp.norm_apply_le y' 0).trans_lt (mem_ball_zero_iff.1 hy'))
  have hk0 : k = 0 := by
    have h : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← hk, abs_lt]
      cases j <;> constructor <;> simp <;> linarith [Real.two_le_pi]
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  refine ⟨rfl, PiLp.ext fun i => ?_⟩
  fin_cases i
  · exact mul_left_cancel₀ (by cases j <;> simp) hk
  · exact congrArg Complex.re h₂
  · exact neg_injective (congrArg Complex.im h₂)

/-- In the ball the link is the first axis. -/
theorem tubeFoot_mem_carrier {j : Bool} {y : EuclideanSpace ℝ (Fin 3)} :
    tubeFoot T c j y ∈ L.carrier ↔ y 1 = 0 ∧ y 2 = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    rw [← T.core] at ht
    have hw := (T.injective ht).2.1
    exact ⟨(congrArg Complex.re hw).symm, neg_eq_zero.1 (congrArg Complex.im hw).symm⟩
  · rintro ⟨h₁, h₂⟩
    refine mem_iUnion.2 ⟨c j, (footCoord j y).1, (T.core _ _).symm.trans (congrArg (T (c j)) ?_)⟩
    exact Prod.ext rfl (Complex.ext h₁.symm (neg_eq_zero.2 h₂).symm)

/-- The ball is in a positive parametrisation if its first axis runs against the link, and in a
negative one otherwise. -/
theorem preservesAt_tubeFoot [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (j : Bool) (y : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (bif j then -o else o) (tubeFoot T c j) y := by
  have hd := (T.contMDiff_self (c j)).mdifferentiableAt (x := footCoord j y) (by simp)
  have hd' := (footCoord j).mdifferentiableAt (x := y)
  have h := preservesAt_footCoord j y
  cases j
  · exact (hT _ _).comp h hd hd'
  · exact (hT _ _).neg.comp h hd hd'

end FurtherNotions.KnotFloer
