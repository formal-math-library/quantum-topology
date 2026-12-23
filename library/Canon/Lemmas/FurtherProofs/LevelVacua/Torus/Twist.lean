/-
The twist of the closed torus along a circle, on the components of the circle.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Basic
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.SliceTurns

/-!
# The twist along the cut

The linear twist of the torus along the circle `x₀ = 0` is isotopic to a map which lies over the
twist of the sphere near a pole, so that it acts on each component of the cut as that twist.

## Main results

* `LevelVacua.torusComponent_seamTwist`: the twist on a component.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks FarTopology.PlumbedTorus
open FarTopology.RoundSphere (neg)
open ModularFunctor (LabelSet)
open Manifold (FlatTorus)
open scoped Manifold ContDiff Topology Real

namespace LevelVacua

/-- The part of a turn by which the twist of the sphere exceeds the linear twist of the torus. -/
def seamDrift (t : ℝ) : ℝ :=
  (capShear neg).angle (Real.cos (π * Int.fract t)) / (2 * π) + Int.fract t

/-- The twist of the sphere makes a full turn near the north pole. -/
theorem angle_capShear_neg {c : ℝ} (h : 9 / 10 < c) : (capShear neg).angle c = 2 * π := by
  simp only [capShear, FarTopology.PlumbedTorus.capAngle, neg]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The twist of the sphere makes no turn near the south pole. -/
theorem angle_capShear_neg_neg {c : ℝ} (h : 9 / 10 < c) : (capShear neg).angle (-c) = 0 := by
  simp only [capShear, FarTopology.PlumbedTorus.capAngle, neg]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The excess is smooth. -/
theorem contDiff_seamDrift : ContDiff ℝ ∞ seamDrift := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have h : ContDiff ℝ ∞ fun x : ℝ => x - ⌊t⌋ := contDiff_id.sub contDiff_const
  rcases (Int.floor_le t).eq_or_lt with ht | ht
  · have hcos : ∀ᶠ x in 𝓝 t, 9 / 10 < Real.cos (π * (x - ⌊t⌋)) :=
      ((Real.continuous_cos.comp (continuous_const.mul h.continuous)).tendsto t).eventually_const_lt
        (by simp only [Function.comp_apply, ht]; norm_num)
    refine (contDiff_const (c := (1 : ℝ)).add h).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hcos, Ioo_mem_nhds (sub_one_lt t) (lt_add_one t)] with x hx hxt
    rcases lt_or_ge x t with hlt | hge
    · have hx' : Int.fract x = 1 + (x - ⌊t⌋) :=
        Int.fract_eq_iff.2 ⟨by linarith [hxt.1], by linarith, ⌊t⌋ - 1, by push_cast; ring⟩
      rw [seamDrift, hx', mul_add, mul_one, add_comm π, Real.cos_add_pi,
        angle_capShear_neg_neg hx, zero_div, zero_add]
    · have hx' : Int.fract x = x - ⌊t⌋ :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith [hxt.2], ⌊t⌋, by ring⟩
      rw [seamDrift, hx', angle_capShear_neg hx, div_self (by positivity)]
  · refine ((((capShear neg).contDiff_angle.comp (Real.contDiff_cos.comp
      ((contDiff_const (c := π)).mul h))).div_const (2 * π)).add
        h).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht (Int.lt_floor_add_one t)] with x hx
    have hx' : Int.fract x = x - ⌊t⌋ :=
      Int.fract_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2], ⌊t⌋, by ring⟩
    rw [seamDrift, hx']
    rfl

/-- The excess has period one. -/
theorem seamDrift_fract (t : ℝ) : seamDrift (Int.fract t) = seamDrift t := by
  rw [seamDrift, Int.fract_fract, seamDrift]

/-- The turns as diffeomorphisms of marked surfaces. -/
def markedDrift (r : ℝ) : Morphism.MarkedDiffeo plainTorusOne plainTorusOne :=
  ⟨sliceDiffeo contDiff_seamDrift seamDrift_fract r,
    (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ _ _).2
      ⟨preserves_sliceDiffeo _ _ r, by simp, fun p hp => absurd hp (Finset.notMem_empty p)⟩⟩

/-- The linear twist followed by the turn by the excess is isotopic to the linear twist. -/
theorem isotopic_seamTwist :
    Morphism.Isotopic ((plainTorusMatrix _ _ seamTwist).trans (markedDrift 1))
      (plainTorusMatrix _ _ seamTwist : Morphism.MarkedDiffeo plainTorusOne plainTorusOne) := by
  refine Morphism.Isotopic.symm
    ⟨fun r => (plainTorusMatrix _ _ seamTwist).trans (markedDrift r), ?_, ?_, rfl⟩
  · exact (contMDiff_sliceTurn contDiff_seamDrift seamDrift_fract).comp
      (contMDiff_fst.prodMk ((FlatTorus.matrixDiffeo seamTwist).contMDiff.comp contMDiff_snd))
  · exact Subtype.ext (Diffeomorph.ext fun y => sliceTurn_eq_self (w := seamDrift) (r := 0)
      (y := FlatTorus.matrixDiffeo seamTwist y) (zero_mul _))

/-- The corrected twist of the torus lies over the twist of the sphere. -/
theorem collapse_seamTwist (y : FlatTorus 2) :
    collapse (sliceTurn seamDrift 1 (FlatTorus.matrixDiffeo seamTwist y)) =
      (capShear neg).diffeo (collapse y) := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective y
  have h0 : FlatTorus.latticeMap seamTwist.1 z 0 = z 0 := by
    simp [FlatTorus.latticeMap_apply, seamTwist]
  have h1 : FlatTorus.latticeMap seamTwist.1 z 1 = z 1 - z 0 := by
    simp [FlatTorus.latticeMap_apply, seamTwist, Fin.sum_univ_two]
    ring
  rw [FlatTorus.matrixDiffeo_proj, sliceTurn_proj seamDrift_fract, collapse_proj, collapse_proj]
  refine (sphPt_eq_of_sub_eq_intCast ?_ (-⌊z 0⌋) ?_).trans
    (rotate_sphPt (capShear neg).angle _ _).symm
  · simp [h0]
  · have := Int.floor_add_fract (z 0)
    simp [h0, h1, seamDrift]
    linarith

/-- The linear twist of the torus is glued from the twist of the sphere. -/
theorem isGluedMorphism_seamTwist :
    torusCut.glueing.IsGluedMorphism torusCut.glueing ⟨Quot.mk _ poleTurn, 0⟩
      ⟨Quot.mk _ (plainTorusMatrix _ _ seamTwist), 0⟩ :=
  ⟨rfl, poleTurn, (plainTorusMatrix _ _ seamTwist).trans (markedDrift 1), rfl,
    Quot.sound isotopic_seamTwist, Shear.apply_north _, Shear.apply_south _,
    fun y _ => collapse_seamTwist y⟩

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- The linear twist along the circle `x₀ = 0` acts on each component as the twist of the sphere
near a pole. -/
theorem torusComponent_seamTwist (μ : Λ) (x : V.obj (torus Λ)) :
    torusComponent V μ (V.map (torusHom Λ seamTwist) x) =
      V.map (fixHom poleTurn poleTurn_apply _) (torusComponent V μ x) := by
  let A : Morphism.MarkedDiffeo torusCut.target torusCut.target := plainTorusMatrix _ _ seamTwist
  have hA : ∀ y : torusCut.target.points, A.1 y = y := fun y => absurd y.2 (Finset.notMem_empty _)
  let p := pushHom torusCut.diffeo (fun _ => (LabelSet.one : Λ)) 0
  have h : torusHom Λ seamTwist ≫ p = p ≫ fixHom A hA _ :=
    Labeled.Hom.ext ((Morphism.id_comp _).trans (Morphism.comp_id _).symm)
  have hx : V.map p (V.map (torusHom Λ seamTwist) x) = V.map (fixHom A hA _) (V.map p x) :=
    (map_comp_apply V _ p x).symm.trans
      ((congrArg (fun f => V.map f x) h).trans (map_comp_apply V p _ x))
  exact (congrArg (fun w => V.glueIso torusCut.glueing _ w μ) hx).trans
    (V.glueIso_map torusCut.glueing torusCut.glueing _ _ (fixHom A hA _)
      (fun ν => fixHom poleTurn poleTurn_apply _) (fun _ => isGluedMorphism_seamTwist) _ μ)

end LevelVacua

end
