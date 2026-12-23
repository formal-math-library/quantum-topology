/-
Rotations and radial twists of the closed disc.
-/
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.HomologyCylinder.DiscExample
import Canon.Lemmas.SingularHomology.RelativeHomotopy

/-!
# Twists of the disc

The homeomorphisms `y ↦ R(a (1 - ‖y‖)) y` fix the circle pointwise and are homotopic to the
identity through maps of the pair, so they belong to the group of the disc as a surface; they are
all isotopic to the identity there.  A rotation of the whole disc preserves the class and moves
the circle.

## Main results

* `HomologyCylinder.Disc.twist_mem_homeoGroup`, `HomologyCylinder.Disc.isotopicThrough_twist`.
* `HomologyCylinder.Disc.relMap_halfTurn`: the half turn preserves the class.
-/

open CategoryTheory Set Metric AlgebraicTopology TopManifold

noncomputable section

namespace HomologyCylinder.Disc

variable (d : relativeHomology ℤ (univ : Set D2) (manifoldBoundary 2 D2) (subset_univ _) 2)
  (hd : Submodule.span ℤ {d} = ⊤)

/-- The twists belong to the group of the disc. -/
theorem twist_mem_homeoGroup (a : ℝ) :
    (twist a : (surface d hd).carrier ≃ₜ (surface d hd).carrier) ∈ (surface d hd).homeoGroup :=
  ⟨fun _ hy => twist_fixes a hy,
    congrArg (fun F => F.hom d) (map_turn (twistAngle a))⟩

/-- The twists are isotopic to the identity through the group of the disc. -/
theorem isotopicThrough_twist (a : ℝ) :
    Homeomorph.IsotopicThrough (surface d hd).homeoGroup
      (twist a : (surface d hd).carrier ≃ₜ (surface d hd).carrier) 1 := by
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => twist ((1 - (p.1 : ℝ)) * a) p.2, ?_⟩,
    fun x => ?_, fun x => ?_, fun t => ⟨_, twist_mem_homeoGroup d hd ((1 - (t : ℝ)) * a),
      fun _ => rfl⟩⟩
  · refine Continuous.subtype_mk (continuous_rotVec.comp (Continuous.prodMk ?_
      (continuous_subtype_val.comp continuous_snd))) _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).mul
        (continuous_const.sub (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
  · change twist ((1 - ((0 : unitInterval) : ℝ)) * a) x = twist a x
    rw [Set.Icc.coe_zero, sub_zero, one_mul]
  · change twist ((1 - ((1 : unitInterval) : ℝ)) * a) x = x
    rw [Set.Icc.coe_one, sub_self, zero_mul, twist_zero]
    rfl

/-- The half turn preserves the class of the disc. -/
theorem relMap_halfTurn :
    ((surface d hd).relMap (halfTurn : C(D2, D2)) (mapsTo_turn _)).hom d = d :=
  congrArg (fun F => F.hom d) (map_turn (ContinuousMap.const ℝ Real.pi))

end HomologyCylinder.Disc
