/-
The dual of a framed local system: the construction of the proofs and the official relation.
-/
import Canon.Lemmas.FockGoncharov.GaugeSystem

/-!
# The dual of a framed local system

The proofs construct the dual `FockGoncharov.dualSystem L` of a framed local system `L`: the
parallel transports are the inverse transposes of those of `L`, and the flags are the dual flags.
The official notion is a relation: `FockGoncharov.IsDualSystem L L'` says that `L'` is a dual of
`L`.  It determines the parallel transports of `L'` and its flags near the marked points, and these
are those of the construction.

## Main results

* `Published2.Links.DualSystem.isDualSystem_iff`: the official duals of `L` are the framed local
  systems that agree with `FockGoncharov.dualSystem L`.
-/

open Filter Topology FockGoncharov Surface

namespace Published2.Links.DualSystem

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- A framed local system is an official dual of `L` exactly when it has the parallel transports of
the dual constructed in the proofs and, near every marked point, the same flags. -/
theorem isDualSystem_iff (L L' : FramedLocalSystem K m P) :
    IsDualSystem L L' ↔
      (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y),
        transport L'.localSystem γ = transport (dualSystem L).localSystem γ) ∧
      ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), L'.flag p z = (dualSystem L).flag p z := by
  have h := (isDualSystem_dualSystem L).2
  refine and_congr Iff.rfl (forall_congr' fun p => ⟨fun h' => ?_, fun h' => ?_⟩)
  · filter_upwards [h p, h'] with z hz hz' using hz'.unique hz
  · filter_upwards [h p, h'] with z hz hz' using hz' ▸ hz

end Published2.Links.DualSystem
