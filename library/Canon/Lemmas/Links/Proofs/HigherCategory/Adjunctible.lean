import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjointable
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.Published.HigherCategory.Adjunctible

/-!
# Adjunctible 1-morphisms

A 1-morphism of an `(∞, 2)`-category is adjunctible if it has adjoints without end on both sides.
`CobordismLow.DimensionTwo.DualPart.IsAdjointable` asks for a set of 1-morphisms that contains the
adjoints of its members, and `Published.HigherCategory.IsAdjunctible` for a chain of adjoints
indexed by the integers. The first takes adjoints up to paths and the second up to invertible
2-morphisms. In a complete space these are the same, and then the two notions agree.

## Main results

* `Published.Links.Adjunctible.isAdjointable_iff`: the two notions agree.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

namespace Published.Links.Adjunctible

/-- If every element of a set is related on both sides to elements of the set, then every element
of the set lies on a chain of related elements that is indexed by the integers. -/
theorem exists_chain {α : Type*} {r : α → α → Prop} {S : Set α}
    (hS : ∀ a ∈ S, (∃ b ∈ S, r a b) ∧ ∃ b ∈ S, r b a) {a : α} (ha : a ∈ S) :
    ∃ g : ℤ → α, g 0 = a ∧ ∀ n, r (g n) (g (n + 1)) := by
  choose R hR hR' using fun a : S => (hS a a.2).1
  choose L hL hL' using fun a : S => (hS a a.2).2
  refine ⟨fun n => (n.rec (fun k => (fun b => ⟨R b, hR b⟩)^[k] ⟨a, ha⟩)
    (fun k => (fun b => ⟨L b, hL b⟩)^[k + 1] ⟨a, ha⟩) : S), rfl, ?_⟩
  rintro (k | _ | k)
  · exact (congrArg (fun b : S => r _ b) (Function.iterate_succ_apply' _ k _)).mpr (hR' _)
  · exact hL' _
  · exact (congrArg (fun b : S => r b _) (Function.iterate_succ_apply' _ (k + 1) _)).mpr (hL' _)

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- **Adjunctible 1-morphisms.** If the 2-morphisms of the bisimplicial space `Y` form a complete
Segal space, as in every `(∞, 2)`-category, then a 1-morphism of `Y` satisfies
`CobordismLow.DimensionTwo.DualPart.IsAdjointable` exactly when it satisfies
`Published.HigherCategory.IsAdjunctible`. -/
theorem isAdjointable_iff (hY : IsCompleteSegalSpace (Y _⦋1⦌)) (f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsAdjointable Y f ↔ HigherCategory.IsAdjunctible Y f := by
  have := hY.1.1 0
  constructor
  · intro hf
    refine exists_chain (S := {g | IsAdjointable Y g}) (fun g hg => ?_) hf
    obtain ⟨ω, hω, h, hr⟩ := hg.exists_right
    obtain ⟨ω', hω', h', hl⟩ := hg.exists_left
    exact ⟨⟨_, hr, ω, hω, exists_isIso_of_π₀_eq h.symm, HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩,
      _, hl, ω', hω', ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩, exists_isIso_of_π₀_eq h'.symm⟩
  · rintro ⟨g, rfl, hg⟩
    refine ⟨{h | ∃ n, SSet.π₀.mk h = SSet.π₀.mk (g n)}, ⟨0, rfl⟩, ?_⟩
    rintro h ⟨n, hn⟩
    have key (n : ℤ) : ∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
        SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk (g n) ∧
        SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk (g (n + 1)) := by
      obtain ⟨ω, hω, ⟨e, he, hs, ht⟩, e', he', hs', ht'⟩ := hg n
      exact ⟨ω, hω, hs ▸ ht ▸ (π₀_eq_of_isIso_arrow hY e he).symm,
        hs' ▸ ht' ▸ (π₀_eq_of_isIso_arrow hY e' he').symm⟩
    obtain ⟨ω, hω, h₁, h₂⟩ := key n
    obtain ⟨ω', hω', h₁', h₂'⟩ := key (n - 1)
    rw [sub_add_cancel] at h₂'
    exact ⟨⟨ω, hω, h₁.trans hn.symm, _, h₂⟩, ω', hω', h₂'.trans hn.symm, _, h₁'⟩

end Published.Links.Adjunctible
