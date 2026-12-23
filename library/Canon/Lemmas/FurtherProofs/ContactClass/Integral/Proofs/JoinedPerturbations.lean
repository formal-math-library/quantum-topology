/-
The two ends of a small perturbation are joined over the integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedImages
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.PerturbedCounts
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.DataEdges

/-!
# Small perturbations join the families of windows

In a small perturbation for the hat complex the generators remain the same tuples of points of the
embedded surface, and every system of orientations at one end has one at the other end with the same
signed counts.  So the perturbation joins the generators with points in given sets.

## Main results

* `FurtherProofs.ContactClass.joinsWindows_of_isHatPerturbation`: small perturbations.
-/

open FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality StatementNotions

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Small perturbations** join the generators with points in given sets. -/
theorem joinsWindows_of_isHatPerturbation {X : BasedThreeManifold} {s : X.SpinClass}
    {n n' : FloerVertex X Flavour.hat s} {κ : Type*} (W : κ → Set X.carrier)
    (h : IsHatPerturbation s n.diagram n.path n'.diagram n'.path) :
    JoinsWindows (windows W n) (windows W n') := by
  obtain ⟨E, K, k, h0, h1, hk, hs, hs'⟩ := exists_isSmallDeformation n.isAdmissible h
  obtain ⟨D, J, hw, hD, hJ⟩ := n
  obtain ⟨D', J', hw', hD', hJ'⟩ := n'
  cases h0
  cases h1
  have hI := (hk.choose_spec.choose_spec.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hI
  exact joinsWindows_of_haveSameHatCounts e he hs hs' (fun o o' ho => ho.2)
    (fun o o' G ho hG => .perturbation G (.unchanged hk ho.1 G hG))
    (monotone_windows W _) (monotone_windows W _) fun J x y hxy =>
      (mem_meeting_iff_of_carries (congrFun hI.2.2.2.1) _ hxy).symm

end FurtherProofs.ContactClass

end
