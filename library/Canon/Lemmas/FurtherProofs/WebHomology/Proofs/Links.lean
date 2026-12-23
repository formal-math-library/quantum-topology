/-
Links in the 3-sphere are visible.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Signed
import Canon.Lemmas.FurtherProofs.WebHomology.LinkBundle
import Canon.Lemmas.FurtherProofs.WebHomology.LinkMap
import Canon.Lemmas.FurtherProofs.WebHomology.LinkSlice
import Canon.Lemmas.FurtherProofs.WebHomology.Transport
import Canon.Lemmas.FurtherProofs.WebHomology.Unique

/-!
# Links in the 3-sphere

Add a Hopf link to a link in the 3-sphere.  For some regular perturbation the critical connections on
the bundle of the two links have an odd number of orbits.  So the instanton homology of the links
modulo two is not zero.

## Main result

* `FurtherProofs.WebHomology.isVisible_link`: **links in the 3-sphere are visible**.
-/

open scoped Manifold

namespace FurtherProofs.WebHomology

open Orbifold TightWeb
open InstantonWeb (ThreeSphere)

/-- **Links in the 3-sphere are visible.** -/
theorem isVisible_link {L : Set ThreeSphere} (hw : IsWeb L ∅) :
    IsVisible (Manifold.sphereOrientation 3) L ∅ := by
  have : SimplyConnectedSpace ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨φ, ψ, hφ, hψ, hn, h1, h2⟩ := exists_isHopfMap_link hw
  obtain ⟨_, hX, -, _, hb, T, F, U, hT, hF, -, ht, hm⟩ := hφ.exists_isFlatBy hψ hn h1 h2
  refine .isVisible hw hφ (@IsVisibleAt.of_isBifold _ _ _ _ _ _ _ _ hw _ hφ _ hb _ _ hT ht hm ?_)
  obtain ⟨M, j, G, hj, hj', hjF, hG, h⟩ := hφ.exists_floerSlice hw.isClosed hψ hX h1 h2 hT hF hm
  exact ⟨M.modTwo, j, hj, hj', hjF, fun h3 => Nat.not_even_iff_odd.2 h
    (FloerSlice.even_natCard_orbit hG fun _ =>
      M.exists_eq_vecMul_of_isExact_modTwo M.differential_mul_self h3)⟩

end FurtherProofs.WebHomology
