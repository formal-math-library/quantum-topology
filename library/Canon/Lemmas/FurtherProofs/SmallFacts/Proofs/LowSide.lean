/-
The outside of the side below a middle surface is the closure of its interior.
-/
import Canon.Bridge.Proofs.Heegaard.NodeSides

/-!
# The outside of the side below a middle surface

The complement of the side below a middle surface of a Heegaard flow is the closure of the
complement of its closure, the side above.

## Main results

* `FurtherProofs.SmallFacts.closure_compl_closure_lowSide`: the closure.
-/

open Set

namespace FurtherProofs.SmallFacts

/-- The outside of the side below is the closure of the side above. -/
theorem closure_compl_closure_lowSide {M : Canon.ClosedOrientedManifold 3}
    {H : Canon.HeegaardFlow M} (m : H.MiddleSurface) :
    closure (closure m.lowSide)ᶜ = m.lowSideᶜ := by
  refine (closure_minimal (compl_subset_compl.2 subset_closure)
    m.isOpen_lowSide.isClosed_compl).antisymm ?_
  rw [m.closure_lowSide.2, m.compl_lowSide]
  refine union_subset ?_ subset_closure
  rintro _ ⟨⟨p, r⟩, ⟨-, (rfl : r = 0)⟩, rfl⟩
  have hc : Continuous fun u : ℝ => m.collar (p, u) :=
    m.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right p)
  have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  refine closure_mono ?_ (image_closure_subset_closure_image hc (mem_image_of_mem _ h0))
  rintro _ ⟨u, hu, rfl⟩
  exact .inr ⟨(p, u), ⟨mem_univ _, hu⟩, rfl⟩

end FurtherProofs.SmallFacts
