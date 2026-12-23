/-
The square of the morphism of an S-move has weight zero.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twists
import Canon.Lemmas.LinearAlgebra.MaslovCocycle

/-!
# The weight of the square of an S-move

The composite `t_a t_b t_a` of the two twists of the torus acts on the first cohomology as a quarter
turn, so its square acts as `-1` and keeps every subspace.  Hence two of the three Lagrangian
subspaces in the weight of the square of the S-move agree, and the weight is `0`.

* `FurtherTheory.SMoveTorus.map_sMap`: the action on the first cohomology, by the two periods.
* `FurtherTheory.SMoveTorus.weight_comp_sMorphism`: the weight of the square.
-/

open Set Function AlgebraicTopology
open scoped Manifold unitInterval
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- The index vanishes when the outer two subspaces are one isotropic subspace. -/
theorem maslovIndexB_outer {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {L : Submodule ℝ V} (M : Submodule ℝ V)
    (hL : ∀ a ∈ L, ∀ b ∈ L, B a b = 0) : B.maslovIndexB L M L = 0 := by
  have h : LinearMap.BilinForm.maslovForm B L M L = 0 := by
    ext ⟨⟨a, b⟩, hab⟩
    have hab' := hab
    simp only [LinearMap.BilinForm.maslovDomain, Submodule.mem_inf, Submodule.mem_prod,
      Submodule.mem_comap, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hab'
    simpa [LinearMap.BilinForm.maslovForm] using
      hL b (by simpa using L.sub_mem hab'.2 hab'.1.1) _ hab'.2
  have h0 : -(0 : QuadraticForm ℝ (LinearMap.BilinForm.maslovDomain L M L)) = 0 :=
    QuadraticMap.ext fun _ => neg_zero
  rw [LinearMap.BilinForm.maslovIndexB, h, ← sigPos_neg, h0, sub_self]

/-- The composite `t_a t_b t_a`. -/
def sMap : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  (seamTwist.trans longitudeTwist).trans seamTwist

/-- The twist about the longitude moves to the linear Dehn twist. -/
theorem homotopic_longitudeTwist :
    (matrixContinuousMap dehnTwistMatrix.1).Homotopic
      (longitudeTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) := by
  refine ⟨{ toFun := fun p => matrixMap dehnTwistMatrix.1 (gapShift (p.1 : ℝ) p.2)
            continuous_toFun := (matrixContinuousMap dehnTwistMatrix.1).continuous.comp
              (continuous_coordPoint (((continuous_apply 0).comp continuous_snd).add
                ((AddCircle.continuous_mk' (1 : ℝ)).comp
                  ((continuous_subtype_val.comp continuous_fst).mul
                    ((continuous_stepGap (by norm_num) (by norm_num)).comp
                      ((continuous_apply 1).comp continuous_snd)))))
                ((continuous_apply 1).comp continuous_snd))
            map_zero_left := fun q => ?_
            map_one_left := fun q => ?_ }⟩
  · show matrixMap dehnTwistMatrix.1 (coordPoint _ _) = matrixMap dehnTwistMatrix.1 q
    simp [coordPoint_eta]
  · show matrixMap dehnTwistMatrix.1 (gapShift ((1 : I) : ℝ) q) = longitudeTwist q
    rw [← gapShift_trans_matrix]
    rfl

/-- The periods of a class pulled back along the twist about the longitude. -/
theorem map_longitudeTwist (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    periodOne ℝ (singularCohomologyB.map ℝ ℝ 1
        (longitudeTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = periodOne ℝ v ∧
      periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1
        (longitudeTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) =
          periodOne ℝ v + periodTwo ℝ v := by
  rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 homotopic_longitudeTwist,
    periodOne_map_matrixContinuousMap, periodTwo_map_matrixContinuousMap]
  simp [dehnTwistMatrix]

/-- The periods of a class pulled back along the quarter turn. -/
theorem map_turn (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    periodOne ℝ (singularCohomologyB.map ℝ ℝ 1
        (turn : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = periodTwo ℝ v ∧
      periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1
        (turn : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = -periodOne ℝ v := by
  have h : (turn : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) =
      matrixContinuousMap turnMatrix.1 := rfl
  rw [h, periodOne_map_matrixContinuousMap, periodTwo_map_matrixContinuousMap]
  simp [turnMatrix]

/-- The periods of a class pulled back along the inverse quarter turn. -/
theorem map_turn_symm (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    periodOne ℝ (singularCohomologyB.map ℝ ℝ 1
        (turn.symm : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = -periodTwo ℝ v ∧
      periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1
        (turn.symm : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = periodOne ℝ v := by
  have h : singularCohomologyB.map ℝ ℝ 1 (turn : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
      (singularCohomologyB.map ℝ ℝ 1
        (turn.symm : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = v := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have : (turn.symm : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)).comp
        (turn : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun q => turn.symm_apply_apply q
    rw [this, singularCohomologyB.map_id]
    rfl
  have h' := map_turn (singularCohomologyB.map ℝ ℝ 1
    (turn.symm : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v)
  rw [h] at h'
  exact ⟨by rw [h'.2, neg_neg], h'.1.symm⟩

/-- The periods of a class pulled back along the twist about the seam. -/
theorem map_seamTwist (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    periodOne ℝ (singularCohomologyB.map ℝ ℝ 1
        (seamTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) =
          periodOne ℝ v - periodTwo ℝ v ∧
      periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1
        (seamTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = periodTwo ℝ v := by
  have h : (seamTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) =
      ((turn : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)).comp
        (longitudeTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))).comp
          (turn.symm : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) := rfl
  rw [h, singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, (map_turn_symm _).1, (map_turn_symm _).2, (map_longitudeTwist _).1,
    (map_longitudeTwist _).2, (map_turn v).1, (map_turn v).2]
  exact ⟨by ring, rfl⟩

/-- **The action on cohomology**: `t_a t_b t_a` acts as a quarter turn. -/
theorem map_sMap (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    periodOne ℝ (singularCohomologyB.map ℝ ℝ 1
        (sMap : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = -periodTwo ℝ v ∧
      periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1
        (sMap : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = periodOne ℝ v := by
  have h : (sMap : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) =
      ((seamTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)).comp
        (longitudeTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))).comp
          (seamTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) := rfl
  rw [h, singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, (map_seamTwist _).1, (map_seamTwist _).2, (map_longitudeTwist _).1,
    (map_longitudeTwist _).2, (map_seamTwist v).1, (map_seamTwist v).2]
  exact ⟨by ring, by ring⟩

/-- The square acts as `-1`. -/
theorem map_sMap_map_sMap (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 (sMap : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
      (singularCohomologyB.map ℝ ℝ 1
        (sMap : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) v) = -v :=
  eq_of_periodOne_eq_of_periodTwo_eq ℝ
    (by rw [(map_sMap _).1, (map_sMap v).2, map_neg])
    (by rw [(map_sMap _).2, (map_sMap v).1, map_neg])

/-- The square of the morphism of the S-move keeps every subspace. -/
theorem push_push_sMorphism
    (L : Submodule ℝ (singularCohomologyB ℝ oneHoled.surface.carrier ℝ 1)) :
    sMorphism.push (sMorphism.push L) = L := by
  ext v
  have h : v ∈ sMorphism.push (sMorphism.push L) ↔ -v ∈ L :=
    iff_of_eq (congrArg (· ∈ L) (map_sMap_map_sMap v))
  exact h.trans neg_mem_iff

/-- **The weight of the square of the S-move is zero.** -/
theorem weight_comp_sMorphism : (sMorphism.comp sMorphism).weight = 0 := by
  show (0 : ℤ) + 0 - oneHoled.form.maslovIndexB
    (sMorphism.push (sMorphism.push oneHoled.lagrangian)) (sMorphism.push oneHoled.lagrangian)
      oneHoled.lagrangian = 0
  rw [push_push_sMorphism, add_zero, zero_sub, neg_eq_zero]
  exact maslovIndexB_outer _ _ oneHoled.isLagrangian.choose_spec.2.1

end FurtherTheory.SMoveTorus

end
