/-
Local isometries of hyperbolic space.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Lemmas.Hyperbolic.Rigidity.ModelSpace

/-!
# Local isometries of hyperbolic space

* `Published3.Hyperbolic.exists_isometryEquiv_eventually_eq`: a map of hyperbolic space that
  preserves the distance near a point agrees near that point with an isometry.
* `Published3.Hyperbolic.heightScale`: the homeomorphism `x ↦ xₙ x` of hyperbolic space of positive
  dimension, which near no point is an isometry.
-/

namespace Published3.Hyperbolic

open Topology _root_.Hyperbolic

/-- A map of hyperbolic space into itself that preserves the distance near a point agrees near
that point with an isometry of hyperbolic space. -/
theorem exists_isometryEquiv_eventually_eq {d : ℕ} {f : Space d → Space d} {x : Space d}
    {U : Set (Space d)} (hU : U ∈ 𝓝 x) (hf : ∀ y ∈ U, ∀ z ∈ U, dist (f y) (f z) = dist y z) :
    ∃ g : Space d ≃ᵢ Space d, ∀ᶠ y in 𝓝 x, f y = g y := by
  cases d with
  | zero => exact ⟨1, .of_forall fun _ => rfl⟩
  | succ n =>
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    have hm : HyperboloidCoord.IsModel (HalfSpaceModel.coord (n := n)) :=
      ⟨HalfSpaceModel.cosh_dist_coord, HalfSpaceModel.coord_surjective⟩
    obtain ⟨g, hg⟩ := hm.exists_isometryEquiv_eqOn (U := V) hV ⟨x, hxV⟩ (φ := f)
      fun a ha b hb => hf a (hVU ha) b (hVU hb)
    exact ⟨g, Filter.eventually_of_mem (hV.mem_nhds hxV) hg⟩

/-- The homeomorphism `x ↦ xₙ x` of hyperbolic space of dimension `n + 1`. -/
noncomputable def heightScale (n : ℕ) : Space (n + 1) ≃ₜ Space (n + 1) :=
  HalfSpaceModel.heightScale

/-- Every neighbourhood of a point contains a point whose distance from it is changed by the
homeomorphism `x ↦ xₙ x`. -/
theorem exists_dist_heightScale_ne {n : ℕ} {x : Space (n + 1)} {U : Set (Space (n + 1))}
    (hU : U ∈ 𝓝 x) : ∃ y ∈ U, dist (heightScale n x) (heightScale n y) ≠ dist x y :=
  HalfSpaceModel.exists_dist_heightScale_ne (n := n) x hU

end Published3.Hyperbolic
