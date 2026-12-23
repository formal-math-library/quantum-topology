/-
The instanton homology of the flat three-torus for the curves that are odd on a torus.
-/
import Canon.Lemmas.InstantonFloer.Admissible.NearbyFibres
import Canon.Lemmas.InstantonFloer.Admissible.TorusData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusValue

/-!
# Odd curves in the flat three-torus

The values of the operators on the instanton homology of the flat three-torus are known for the
curves that cross the torus where the third coordinate vanishes an odd number of times.  They are
the same for the curves that cross a parallel torus so, and may touch the torus itself.

## Main results

* `Supplements.isProductOf_turn`: the parallel tori make the three-torus a product.
* `Supplements.values_oddCurve`: the values.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Supplements

open InstantonFloer.Admissible FurtherProofs.InstantonKnot FurtherProofs.PropertyP
open InstantonFloer.Admissible.TorusModel (crossTorus)
open Manifold (FlatTorus)

variable {w : Set (FlatTorus 3)} {z : Circle}

/-- A torus that is parallel to the surface of the three-torus makes it a product as well. -/
theorem isProductOf_turn (h : IsOddSurface w (fun y => z * threeTorus.surface y) 1) :
    have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace threeTorus.Y)
    (h.marked (FlatTorus.orientation 3)).IsProductOf 1 := by
  obtain ⟨-, act, h2⟩ := isProductOf_threeTorus
  refine ⟨h, act, { h2 with surface_act := fun c y => ?_ }⟩
  exact (congrArg _ (h2.surface_act c y)).trans (mul_left_comm _ _ _)

/-- **The values on the flat three-torus** for any curve that is odd on the torus where the third
coordinate vanishes.  The operators of surfaces vanish, and that of a point has the simple
eigenvalues `2` and `-2`. -/
theorem values_oddCurve (h : IsTransverseCurve (𝓡 3) (fun y => z * crossTorus.map y) w)
    (ho : Odd (w ∩ {y | z * crossTorus.map y = 1}).ncard)
    {a : FloerData (FlatTorus.orientation 3) w} (d : OrientationData a) :
    finrank ℂ d.homology = 2 ∧ (∀ θ, IsCircleMap θ → (d.muOfMap θ : End ℂ d.homology) = 0) ∧
      (∀ x, d.muPoint (d.muPoint x) = (4 : ℂ) • x) ∧
        finrank ℂ ↥(End.maxGenEigenspace (d.muPoint : End ℂ d.homology) 2) = 1 := by
  have hT : Surface.IsOfType crossTorus.carrier 1 0 0 := isProductOf_threeTorus.1.isOfType
  obtain ⟨z, g, h1, hg⟩ := exists_isOddSurface (FlatTorus.orientation 3) (R := crossTorus)
    (isConnected_iff_connectedSpace.2 hT.connectedSpace) h ho
  obtain rfl : g = 1 := by
    rw [FibreSurface.genus, hT.eulerCharacteristic_eq_of_punctured] at hg
    push_cast at hg
    omega
  have h2 := isProductOf_turn h1
  obtain ⟨h5, h0, h6, -, h7⟩ := h2.hasValues_one d
  refine ⟨h5, fun θ => h2.mu_eq_zero d, h6, ?_⟩
  rwa [h0, topEigenspace_natCast, jointEigenspace, Nat.cast_one, mul_one, sub_self,
    inf_eq_right.2 fun x _ => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩] at h7

end Supplements
