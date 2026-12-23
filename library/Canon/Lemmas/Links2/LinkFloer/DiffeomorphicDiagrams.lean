/-
The components of the links of diffeomorphic diagrams.
-/
import Canon.FloerAnalysis.Moves
import Canon.Published2.LinkFloer.Diagram

/-!
# Diffeomorphic diagrams of links

A diffeomorphism of two diagrams of links that respects the basepoints of both kinds carries the
components of one link to those of the other.

## Main statements

* `Published2.LinkFloer.LinkDiagram.nonempty_component_equiv`.
-/

open Set FloerAnalysis

namespace Published2.LinkFloer.LinkDiagram

/-- Let an injective map carry the set of the points of one family to that of another one, both
without repetitions. Then it carries the one family to the other up to the numbering. -/
theorem exists_equiv_of_image_range {X Y ι κ : Type*} {f : X → Y} (hf : Function.Injective f)
    {a : ι → X} {b : κ → Y} (ha : Function.Injective a) (hb : Function.Injective b)
    (h : f '' range a = range b) : ∃ σ : ι ≃ κ, ∀ i, b (σ i) = f (a i) := by
  have h1 : ∀ i, f (a i) ∈ range b := fun i => h ▸ mem_image_of_mem f (mem_range_self i)
  choose σ hσ using h1
  refine ⟨Equiv.ofBijective σ ⟨fun i j hij => ?_, fun j => ?_⟩, hσ⟩
  · exact ha (hf ((hσ i).symm.trans ((congrArg b hij).trans (hσ j))))
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h.symm ▸ mem_range_self (f := b) j
    exact ⟨i, hb ((hσ i).trans hi)⟩

/-- The links of diffeomorphic diagrams have equally many components. -/
theorem nonempty_component_equiv {D D' : LinkDiagram} (h : PointedDiagram.AreDiffeomorphic
      D.toPointedDiagram (range D.z) D'.toPointedDiagram (range D'.z)) :
    Nonempty (D.Component ≃ D'.Component) := by
  obtain ⟨e, ⟨-, hl, hu, hw⟩, hz⟩ := h
  have he : Function.Bijective e := e.bijective
  obtain ⟨σ, hσ⟩ := exists_equiv_of_image_range he.1 D.w_injective D'.w_injective hw
  obtain ⟨τ, hτ⟩ := exists_equiv_of_image_range he.1 (a := D.z) (b := D'.z)
    (fun _ _ h => Sum.inr_injective (D.basepoint_injective h))
    (fun _ _ h => Sum.inr_injective (D'.basepoint_injective h)) hz
  have key : ∀ {n m : ℕ} {γ : Fin n → Circle → D.Surface} {γ' : Fin m → Circle → D'.Surface},
      range (fun i => range (e ∘ γ i)) = range (range ∘ γ') → ∀ {p q : D.Surface},
      p ∉ (⋃ l, range (γ l)) → (e q ∈ connectedComponentIn (⋃ l, range (γ' l))ᶜ (e p) ↔
        q ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ p) := fun {n m γ γ'} h {p q} hp => by
    have h1 : e '' (⋃ l, range (γ l))ᶜ = (⋃ l, range (γ' l))ᶜ := by
      rw [image_compl_eq he, image_iUnion, ← sUnion_range (fun l => range (γ' l)), ← sUnion_range]
      simp_rw [← range_comp]
      exact congrArg (fun s => (⋃₀ s)ᶜ) h
    have h2 := e.toHomeomorph.image_connectedComponentIn (s := (⋃ l, range (γ l))ᶜ) hp
    change e '' _ = connectedComponentIn (e '' _) (e p) at h2
    rw [← h1, ← h2, he.1.mem_set_image]
  refine ⟨Quot.congr (Equiv.sumCongr σ τ) ?_⟩
  have hj : ∀ i j, D.IsJoined i j ↔ D'.IsJoined (σ i) (τ j) := fun i j => by
    unfold IsJoined
    rw [hσ, hτ, key hl fun h => D.w_notMem i (Or.inl h), key hu fun h => D.w_notMem i (Or.inr h)]
  rintro p q
  constructor
  · rintro ⟨i, j, rfl, rfl, h⟩
    exact ⟨σ i, τ j, rfl, rfl, (hj i j).1 h⟩
  · rintro ⟨i', j', hp, hq, h⟩
    obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨j, rfl⟩ := τ.surjective j'
    exact ⟨i, j, (Equiv.sumCongr σ τ).injective hp, (Equiv.sumCongr σ τ).injective hq, (hj i j).2 h⟩

end Published2.LinkFloer.LinkDiagram
