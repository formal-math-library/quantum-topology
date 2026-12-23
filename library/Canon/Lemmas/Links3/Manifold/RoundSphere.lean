import Canon.Lemmas.Manifold.HalfSpaceSphereFibre
import Canon.Manifold.ImmersedSurface

/-!
# The round sphere in the half-space, with its parallel spheres

The standard framed sphere in the half-space of `ℝ⁴` is embedded together with its tube, so its
pushoffs are disjoint embedded spheres.
-/

namespace Published3

open Function Set Manifold HalfSpace SphereModel
open scoped ContDiff

attribute [local instance] SphereModel.fact_finrank

/-- An injective map has no double points. -/
theorem hasTransverseDoublePointsOn_of_injective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (h : Injective f) :
    HasTransverseDoublePointsOn (𝓡 2) f univ := by
  refine ⟨fun p => ?_, fun x _ y _ hne e => absurd (h e) hne⟩
  refine le_trans (encard_le_one_iff_subsingleton.2 fun a ha b hb => ?_) one_le_two
  exact h (ha.2.trans hb.2.symm)

/-- The tube of the standard framed sphere is injective. -/
theorem framed_injective : Injective framed := fun p q h => by
  have h' := congrArg Subtype.val h
  rw [val_framed, val_framed] at h'
  exact injective_coord h'

/-- The round sphere in the half-space with its product framing. -/
noncomputable def roundSphere : FramedImmersedSphere (EuclideanHalfSpace 4) where
  toFun := framed
  contMDiff := contMDiff_framed
  bijective_mfderiv := bijective_mfderiv_framed
  mem_interior p := by
    rw [HalfSpace.mem_interior_iff, val_framed, coord_zero]
    exact Real.exp_pos _
  doublePoints := hasTransverseDoublePointsOn_of_injective fun _ _ h =>
    congrArg Prod.fst (framed_injective h)

/-- Every pushoff of the round sphere is injective. -/
theorem injective_pushoff_roundSphere (v : EuclideanSpace ℝ (Fin 2)) :
    Injective (roundSphere.pushoff v) := fun _ _ h => congrArg Prod.fst (framed_injective h)

/-- Two pushoffs of the round sphere with a common point are equal. -/
theorem eq_of_pushoff_roundSphere {v w : EuclideanSpace ℝ (Fin 2)}
    {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : roundSphere.pushoff v x = roundSphere.pushoff w y) : v = w :=
  congrArg Prod.snd (framed_injective h)

end Published3
