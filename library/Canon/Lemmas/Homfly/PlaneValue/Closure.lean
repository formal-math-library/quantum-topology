/-
The value in the plane of closures of combinations of braids.
-/
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.Homfly.Satellite.ClosureSatellite

/-!
# The value in the plane of closures of combinations of braids

A linear form on the skein of space that takes every framed link to its value in the plane takes
the closure of a combination of braids to the value of its class in the skein algebra.

## Main results

* `Homfly.apply_pushMap_closureLin_eq_skeinTrace`.
-/

noncomputable section

namespace Homfly

variable {K : Type*} [Field K] (x v s : Kˣ) {z : K}

/-- **The value in the plane of the closure of a combination of braids.** -/
theorem apply_pushMap_closureLin_eq_skeinTrace (hz : IsUnit z) (hzs : z = (s : K) - (s : K)⁻¹)
    (hv : (v : K) ^ 2 ≠ 1) {X : ClosedSkein Set.univ x v z →ₗ[K] K}
    (hX : ∀ L, X (ClosedSkein.mk x v z L) = planeInvariant x v hz L)
    (hI : IsEmbeddingFamily (fun _ => Annulus.region) Set.univ fun _ : Fin 1 => id) (n : ℕ)
    (u : MonoidAlgebra K (Braid.BraidGroup n)) :
    X (ClosedSkein.pushMap hI x v z fun _ => Annulus.closureLin x v z n u) =
      skeinTrace x v s n (braidSkeinClass _ _ n u) := by
  subst hzs
  have hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior (Set.univ : Set ℂ) := fun w _ _ => by simp
  refine apply_pushMap_closureLin hF x v _ hI X
    ((skeinTrace x v s n).comp (braidSkeinClass _ _ n).toLinearMap) (fun g => ?_) u
  obtain ⟨L, hL⟩ := Quot.exists_rep (AnnulusLoop.braidClass hF g)
  rw [← hL, LinearMap.comp_apply, AlgHom.toLinearMap_apply, braidSkeinClass_single, one_smul]
  exact (hX L).trans (planeInvariant_of_mk_eq_braidClass x v s hz hv hF g hL)

end Homfly
