/-
Handlebodies with a common boundary that contain each other.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.HandlesTakenOff

/-!
# Nested handlebodies

If every loop that dies in a handlebody dies in a second one, then the two are equal.

Route: a circle of a complete system of the first handlebody bounds in both, so it belongs to a
complete system of each. After surgery on it there are handlebodies of smaller genus, of which again
one is contained in the other.

## Main results

* `FurtherProofs.FloerNaturality.Cut.le_of_addCut_le`;
* `FurtherProofs.FloerNaturality.Body.IsCompleteSystem.eq_of_le`.
-/

open Set Function Canon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {U U' : Body F} {g : ℕ}

/-- One more handle on two handlebodies makes a difference only if there was one. -/
theorem Cut.le_of_addCut_le {K : Cut F} {V V' : Body K.base} (hV : V.Normal) (hV' : V'.Normal)
    (h : K.addCut V ≤ K.addCut V') : V ≤ V' := by
  intro x hx
  obtain ⟨e⟩ := K.nonempty_dual
  obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off e finite_empty (notMem_empty _) x
  have hp' : ∀ t, p t ∉ K.curve.range := fun t h => hp t (.inl h)
  exact ((Cut.adds_addCut hV').mem_iff p q hp' hq).1
    (h (((Cut.adds_addCut hV).mem_iff p q hp' hq).2 hx))

/-- **Nested handlebodies** are equal. -/
theorem Body.IsCompleteSystem.eq_of_le {u u' : Fin g → SimpleClosedCurve (𝓡 2) F}
    (hU : U.IsCompleteSystem u) (hU' : U'.IsCompleteSystem u') (h : U ≤ U') : U = U' := by
  induction g generalizing F with
  | zero => exact absurd hU.pos (lt_irrefl 0)
  | succ g ih =>
    obtain ⟨K, hK⟩ : ∃ K : Cut F, K.curve = u 0 :=
      ⟨⟨u 0, hU.isOfSystem.2.1 0, hU.isOfSystem.isConnected_compl 0,
        (u 0).nonempty_cutAndCap.some⟩, rfl⟩
    have h0 : U.Bounds K.curve := hK ▸ hU.isOfSystem.2.2.2.2.1 0
    obtain _ | g := g
    · obtain ⟨w, hw, hw0⟩ := hU'.exists_zero_range_eq K (h0.mono h)
      exact hU.isOfSystem.eq_of_range_eq hw.isOfSystem fun i => by
        rw [Fin.fin_one_eq_zero i, hw0, hK]
    · obtain ⟨V, v, hV, rfl⟩ := K.exists_addCut_eq hU h0
      obtain ⟨V', v', hV', rfl⟩ := K.exists_addCut_eq hU' (h0.mono h)
      exact congrArg K.addCut (ih hV hV'
        (Cut.le_of_addCut_le hV.isOfSystem.2.2.2.1 hV'.isOfSystem.2.2.2.1 h))

end FurtherProofs.FloerNaturality

end
