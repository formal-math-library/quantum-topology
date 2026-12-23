import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.MovedPlacement

/-!
# Matchings along isotopies of the surface

A matching out of the set whose surface is moved by an isotopy is a matching out of the set
itself, with the same map of systems: the differences are the same and the counts do not read
the map to the manifold.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.SignedMatched.of_moved`: the moved map of the surface may be
  forgotten. -/

open Set Function Topology HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

variable {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ} {f : Flavour} {P Q : PlacedSet M}

/-- A matching from the set with the map moved by an isotopy of the surface is one from the set
itself. -/
theorem SignedMatched.of_moved
    (h : Manifold3.IsHeegaardSplitting g P.lowerBody P.upperBody) (hι : IsEmbedding P.map)
    (hS : range P.map = P.lowerBody ∩ P.upperBody)
    {Φ : ℝ × P.diagram.Surface → P.diagram.Surface} (hΦ : Continuous Φ)
    (hbij : ∀ t, Bijective fun x => Φ (t, x)) (h0 : ∀ x, Φ (0, x) = x)
    (hm : SignedMatched f { P with map := fun x => P.map (Φ (1, x)) } Q) :
    SignedMatched f P Q := by
  obtain ⟨μ, hμ, hiso⟩ := hm
  exact ⟨μ, fun hP hQ õ õ' δ hd =>
    hμ hP hQ õ õ' δ (hasTamedDifference_comp P h hι hS hΦ hbij h0 hd), hiso⟩

end FurtherProofs.DInvariant.FloerTheory

end
