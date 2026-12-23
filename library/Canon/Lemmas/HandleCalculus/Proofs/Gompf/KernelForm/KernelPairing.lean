/-
The pairing on the kernel of a map between closed four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.DegreeOne
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Kernel
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Pairing

/-!
# The pairing on the kernel of a map between closed four-manifolds

Let a map of closed four-manifolds be homotopic to a homeomorphism.  Its kernel in the twisted
second homology over an open set is perfectly paired with that for the inverse twist by the
intersection numbers, if the germs of cocycles at the end come from the target.

## Main results

* `HandleCalculus.Gompf.exists_rightInverse_of_homotopic`: the map in twisted homology is onto.
* `HandleCalculus.Gompf.exists_twistedForm_eq_of_homotopic`: the pairing on the kernel is perfect.
-/

open Canon Canon.EdgeTwist Set
open HandleCalculus.Wall (ClosedFour)

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {R : Type} [CommRing R] {f : C(M.carrier, N.carrier)}
  {h : M.carrier ≃ₜ N.carrier} (hf : f.Homotopic (h : C(M.carrier, N.carrier)))
  {W : Set N.carrier} (hW : IsOpen W)
include hf hW

/-- A map that is homotopic to a homeomorphism has a right inverse in the twisted homology over an
open set. -/
theorem exists_rightInverse_of_homotopic (θ : EdgeTwist W R) {k : ℕ} (hk : k ≤ 4) :
    ∃ s : θ.Homology univ k →ₗ[R] (θ.comap (f.restrictPreimage W)).Homology univ k,
      ∀ b, pushHomology θ (f.restrictPreimage W) k (s b) = b := by
  obtain ⟨-, s, hs, -⟩ := exists_rightInverse_pushHomology θ hW (mapsTo_empty f ∅)
    (boundary_fundamentalChain_mem M R)
    (capTheory_isAcyclicOn_univ_of_homotopic h hf (boundary_fundamentalChain_mem M R) hW
      (fun x _ => isLocalGenerator_fundamentalChain M R x) θ) (disjoint_empty W)
    (show 4 - k + k = 3 + 1 by omega)
  exact ⟨s, hs⟩

/-- **The pairing on the kernel is perfect.** -/
theorem exists_twistedForm_eq_of_homotopic [IsDomain R] [IsPrincipalIdealRing R]
    {θ η : EdgeTwist W R} (hη : η = θ.inv)
    (hη' : η.comap (f.restrictPreimage W) = (θ.comap (f.restrictPreimage W)).inv)
    (hends : ∀ φ, (η.comap (f.restrictPreimage W)).coboundary 2 φ = 0 →
      ∃ ψ, η.coboundary 2 ψ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ 3 ∧
      ∃ ξ, φ - (fun σ => ψ ((f.restrictPreimage W).comp σ)) -
        (η.comap (f.restrictPreimage W)).coboundary 1 ξ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ 2)
    (g : LinearMap.ker (pushHomology η (f.restrictPreimage W) 2) →ₗ[R] R) :
    ∃ x, pushHomology θ (f.restrictPreimage W) 2 x = 0 ∧
      ∀ y, twistedForm (hW.preimage f.continuous) hη' x y.1 = g y := by
  subst hη
  obtain ⟨a, x, hx, hx0, hg⟩ := exists_pushHomology_eq_zero θ hW (mapsTo_empty f ∅)
    (boundary_fundamentalChain_mem M R) (disjoint_empty W)
    (fun η => capTheory_isAcyclicOn_univ_of_homotopic h hf (boundary_fundamentalChain_mem M R) hW
      (fun x _ => isLocalGenerator_fundamentalChain M R x) η)
    (show 1 + 1 + (1 + 1) = 3 + 1 from rfl) hends g
  exact ⟨x, hx0, fun y => (twistedForm_cap (hW.preimage f.continuous) hx y.1).trans (hg y)⟩

end HandleCalculus.Gompf
