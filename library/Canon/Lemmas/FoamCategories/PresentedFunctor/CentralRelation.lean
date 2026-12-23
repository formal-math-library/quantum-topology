/-
A further relation of a presented 2-category that is central.
-/
import Canon.Bicategory.Presented.Diagram

/-!
# Central relations

In a presented 2-category every object has an endomorphism of its identity, and these commute with
the letters. If they are set equal to zero, the combinations that vanish are their multiples, up to
the relations that hold already.

* `PresentedBicategory.exists_of_mem_ideal_central`: **the multiples.**
-/

universe u₁ u₂ u₃ u₄

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k] {act : L → X → X}
  {reg : G → X} {dom cod : G → List L} {R R' : X → List L → List L → Set (PreCell k L G)}
  {ζ : X → PreCell k L G} {a : X} {u v : List L} {m : PreCell k L G}

/-- The endomorphism of an object commutes with all diagrams. -/
theorem central_commute (hζ : ∀ a, ζ a ∈ cells k act reg dom cod a [] [])
    (hm : m ∈ cells k act reg dom cod a u v) :
    whisk k u [] (ζ a) * m - m * whisk k v [] (ζ a) ∈ ideal k act reg dom cod R a u v := by
  have h := exchange_mem_ideal (R := R) (hζ a) (n := m) hm
  rw [whisk_nil, List.append_nil, List.append_nil] at h
  rw [← neg_sub]
  exact neg_mem h

/-- The endomorphisms of two objects are equal on the words between them. -/
theorem whisk_central_sub_mem (hcentral : ∀ a l,
      whisk k [l] [] (ζ a) - whisk k [] [l] (ζ (act l a)) ∈ ideal k act reg dom cod R a [l] [l])
    (u v : List L) : whisk k u v (ζ (wordAct act v a)) - whisk k (u ++ v) [] (ζ a) ∈
      ideal k act reg dom cod R a (u ++ v) (u ++ v) := by
  induction v generalizing u with
  | nil => simp
  | cons l v ih =>
    have h := whisk_mem_ideal (a := a) u v (hcentral (wordAct act v a) l)
    have h' := ih (u ++ [l])
    rw [map_sub, whisk_whisk, whisk_whisk, List.nil_append, List.append_nil] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h h'
    rw [wordAct_cons, ← sub_sub_sub_cancel_left _ _ (whisk k (u ++ [l]) v (ζ (wordAct act v a)))]
    exact sub_mem (by simpa using h') h

/-- **Central relations.** If endomorphisms of the objects that commute with the letters are set
equal to zero, only their multiples vanish in addition. -/
theorem exists_of_mem_ideal_central (hζ : ∀ a, ζ a ∈ cells k act reg dom cod a [] [])
    (hR' : ∀ a u v ρ, ρ ∈ R' a u v → ρ ∈ R a u v ∨ u = [] ∧ v = [] ∧ ρ = ζ a)
    (hcentral : ∀ a l,
      whisk k [l] [] (ζ a) - whisk k [] [l] (ζ (act l a)) ∈ ideal k act reg dom cod R a [l] [l])
    (hm : m ∈ ideal k act reg dom cod R' a u v) :
    ∃ c ∈ cells k act reg dom cod a u v,
      m - whisk k u [] (ζ a) * c ∈ ideal k act reg dom cod R a u v := by
  induction hm using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add m n _ _ ih ih' =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨c', hc', h'⟩ := ih'
    refine ⟨c + c', add_mem hc hc', ?_⟩
    rw [mul_add, add_sub_add_comm]
    exact add_mem h h'
  | smul r m _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨r • c, Submodule.smul_mem _ r hc, ?_⟩
    rw [mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ r h
  | mem m hm =>
    obtain ⟨u', v', x, y, ρ, α, β, hρ, hρc, hα, hβ, rfl⟩ := hm
    rcases hρ with hρ | hρ
    · rcases hR' _ _ _ _ hρ with hρ | ⟨rfl, rfl, rfl⟩
      · refine ⟨0, zero_mem _, ?_⟩
        rw [mul_zero, sub_zero]
        exact Submodule.subset_span ⟨u', v', x, y, ρ, α, β, .inl hρ, hρc, hα, hβ, rfl⟩
      · rw [List.append_nil] at hα hβ
        refine ⟨α * β, mul_mem_cells hα hβ, ?_⟩
        have h₁ := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα
          (whisk_central_sub_mem hcentral u' v')) hβ
        have h₂ := mul_mem_ideal_of_mem_cells (central_commute (R := R) hζ hα) hβ
        have := sub_mem h₁ h₂
        convert this using 1
        noncomm_ring
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero]
      exact Submodule.subset_span ⟨u', v', x, y, ρ, α, β, .inr hρ, hρc, hα, hβ, rfl⟩

end PresentedBicategory
