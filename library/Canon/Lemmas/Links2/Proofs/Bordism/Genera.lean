import Canon.Lemmas.Links2.Proofs.Bordism.Components
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ClosedScalars
import Canon.Published2.Bordism.Genera

/-!
# The genera of a closed surface

## Main results

* `Published2.Links.Bordism.hasGenera_official_iff`
-/

namespace Published2.Links.Bordism

/-- A closed surface, taken as a bordism of the empty manifolds, has the genera `s` in the proofs
exactly when the corresponding official bordism has the genera `s`, for every multiset `s`. -/
theorem hasGenera_official_iff (W : Canon.Bordism (Canon.ClosedOrientedManifold.empty 1)
    (Canon.ClosedOrientedManifold.empty 1)) (s : Multiset ℕ) :
    Published2.Bordism.HasGenera (official W) s ↔ W.HasGenera s := by
  have hcard (g : ConnectedComponents (official W).carrier → ℕ) (k : ℕ) :
      Nat.card {c // (g ∘ componentEquiv W) c = k} = Nat.card {c // g c = k} :=
    Nat.card_congr ((componentEquiv W).subtypeEquiv fun _ => Iff.rfl)
  constructor
  · rintro ⟨g, hg, hs⟩
    exact ⟨_, (isComponentGenus_iff W g).1 hg, fun k => (hcard g k).trans (hs k).symm⟩
  · rintro ⟨g, hg, hs⟩
    have he : (g ∘ (componentEquiv W).symm) ∘ componentEquiv W = g :=
      funext fun c => congrArg g ((componentEquiv W).symm_apply_apply c)
    refine ⟨g ∘ (componentEquiv W).symm, (isComponentGenus_iff W _).2 (he.symm ▸ hg), fun k => ?_⟩
    rw [← hcard, he, hs]

end Published2.Links.Bordism
