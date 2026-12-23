/-
The complement of the Hopf link: Seifert fibred, without hyperbolic structure of finite volume.
-/
import Canon.Lemmas.Kirby.HopfComplement
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume
import Canon.Lemmas.Manifold3.HorotorusPieces

/-!
# The complement of the Hopf link is Seifert fibred and not hyperbolic

The complement of the complex Hopf link in the 3-sphere is the product of a torus and an open
interval.  So it admits a Seifert fibration, and its fundamental group `ℤ × ℤ` is abelian, which
makes every complete hyperbolic structure on it one of infinite volume.

## Main results

* `Kirby.nonempty_seifertFibration_complement_complexHopf`: the complement of the Hopf link
  admits a Seifert fibration.
* `Kirby.volume_eq_top_of_completeStructure_complement_complexHopf`: every complete hyperbolic
  structure on the complement of the Hopf link has infinite volume.
-/

open scoped Manifold

namespace Kirby

/-- The complement of the Hopf link admits a Seifert fibration: it is the product of a torus and
an open interval, which is homeomorphic to the product of a torus and a line. -/
theorem nonempty_seifertFibration_complement_complexHopf :
    Nonempty (Manifold3.SeifertFibration ↥complexHopf.complement) := by
  have hr : (0 : ℝ) < (1 - 0) / 2 := by norm_num
  have e : Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
    ((Homeomorph.setCongr (by
      rw [OpenPartialHomeomorph.univBall_target _ hr, Real.Ioo_eq_ball])).trans
      (OpenPartialHomeomorph.univBall ((0 + 1) / 2) ((1 - 0) / 2) :
        OpenPartialHomeomorph ℝ ℝ).toHomeomorphSourceTarget.symm).trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _)).trans
        (Homeomorph.Set.univ ℝ))
  exact (Manifold3.nonempty_seifertFibration_congr
    (hopfHomeomorph.trans ((Homeomorph.refl (Circle × Circle)).prodCongr e))).2
    Manifold3.nonempty_seifertFibration_torus_prod_real

/-- Every complete hyperbolic structure on the complement of the Hopf link has infinite volume:
the fundamental group `ℤ × ℤ` of the complement is abelian and not trivial, so the group of the
structure has a nontrivial centre. -/
theorem volume_eq_top_of_completeStructure_complement_complexHopf
    (S : Hyperbolic.CompleteStructure ↥complexHopf.complement) : S.volume = ⊤ := by
  set x := S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) with hx
  set z : FundamentalGroup ↥complexHopf.complement x :=
    (hopfGroupEquiv x).symm (Multiplicative.ofAdd 1, 1) with hz
  have hz1 : z ≠ 1 := by
    intro h
    have h2 : hopfGroupEquiv x z = hopfGroupEquiv x 1 := congrArg _ h
    rw [hz, MulEquiv.apply_symm_apply, (hopfGroupEquiv x).map_one] at h2
    have h3 : Multiplicative.ofAdd (1 : ℤ) = 1 := congrArg Prod.fst h2
    exact one_ne_zero (Multiplicative.ofAdd.injective (h3.trans ofAdd_zero.symm))
  obtain ⟨w, hw, hw1, hwc⟩ := S.exists_mem_ne_one_forall_mul_comm
    (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) hz1 fun g => by
      apply (hopfGroupEquiv x).injective
      rw [map_mul, map_mul, mul_comm]
  exact S.volume_eq_top_of_central w hw hw1 hwc

end Kirby
