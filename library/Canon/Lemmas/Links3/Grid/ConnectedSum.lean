/-
The components of a connected sum of grid diagrams.
-/
import Canon.Lemmas.Grid.Diagram
import Canon.Published3.Grid.ConnectedSum

/-!
# The components of a connected sum of grid diagrams

In a connected sum of two grid diagrams one component of the first link and one component of the
second are joined, so the number of components is one less than the sum of the two numbers.

## Main results

* `Published3.Grid.IsConnectedSum.card_component`: the number of components.
-/

namespace Published3

namespace Grid

open Equiv

/-- Points in one cycle of `σ` have images in one cycle of `τ` if `x` and `σ x` always have. -/
theorem sameCycle_map {α γ : Type*} [Finite α] {σ : Perm α} {τ : Perm γ} {f : α → γ}
    (hf : ∀ x, τ.SameCycle (f x) (f (σ x))) {a b : α} (h : σ.SameCycle a b) :
    τ.SameCycle (f a) (f b) := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact Perm.SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (hf _)

variable {m n p : ℕ} {G₁ : Grid.Diagram m} {G₂ : Grid.Diagram n} {G : Grid.Diagram p}

/-- In a connected sum of two grid diagrams the two components through the common square are joined,
so the number of components is one less than the sum of the numbers for the two diagrams. -/
theorem IsConnectedSum.card_component (h : IsConnectedSum G₁ G₂ G) :
    Fintype.card G.Component + 1 = Fintype.card G₁.Component + Fintype.card G₂.Component := by
  classical
  obtain ⟨hp, c₁, c₂, i, j, hc, hi, hj, hO₁, hX₁, hX₂, hO₂⟩ := h
  have hij : c₁ i = c₂ j := (hc i j).2 ⟨rfl, rfl⟩
  -- every column belongs to one of the diagrams
  have hcover : ∀ c, (∃ a, c₁ a = c) ∨ ∃ b, c₂ b = c := by
    have h1 := Finset.card_union_add_card_inter (Finset.univ.map c₁.toEmbedding)
      (Finset.univ.map c₂.toEmbedding)
    have h2 : Finset.univ.map c₁.toEmbedding ∩ Finset.univ.map c₂.toEmbedding = {c₁ i} := by
      ext c
      simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, rfl⟩, b, hb⟩
        rw [((hc a b).1 hb.symm).1]
        rfl
      · rintro rfl
        exact ⟨⟨i, rfl⟩, j, hij.symm⟩
    rw [h2, Finset.card_singleton, Finset.card_map, Finset.card_map, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, ← hp] at h1
    have h3 : Finset.univ.map c₁.toEmbedding ∪ Finset.univ.map c₂.toEmbedding = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    intro c
    have h4 := Finset.mem_univ c
    rw [← h3, Finset.mem_union, Finset.mem_map, Finset.mem_map] at h4
    exact h4.imp (fun ⟨a, _, ha⟩ => ⟨a, ha⟩) fun ⟨b, _, hb⟩ => ⟨b, hb⟩
  -- the way from column to column
  have hnext : ∀ {x y}, (G.O x : ℕ) = G.X y → G.next x = y := fun h => by
    rw [G.next_apply, Equiv.symm_apply_eq]
    exact Fin.ext h
  have hn₁ : ∀ a, G₁.X (G₁.next a) = G₁.O a := fun a => by
    rw [G₁.next_apply, Equiv.apply_symm_apply]
  have hn₂ : ∀ b, G₂.X (G₂.next b) = G₂.O b := fun b => by
    rw [G₂.next_apply, Equiv.apply_symm_apply]
  have h1 : ∀ a, G₁.next a ≠ i → G.next (c₁ a) = c₁ (G₁.next a) := fun a ha =>
    hnext (by rw [hO₁, hX₁ _ ha, hn₁])
  have h2 : ∀ a, G₁.next a = i → G.next (c₁ a) = c₂ (G₂.next j) := fun a ha => hnext (by
    have h3 := hX₂ (G₂.next j)
    rw [hn₂, hj] at h3
    rw [hO₁, ← hn₁, ha]
    omega)
  have h3 : ∀ b, b ≠ j → G.next (c₂ b) = c₂ (G₂.next b) := fun b hb => hnext (by
    have h4 := hX₂ (G₂.next b)
    have h5 := hO₂ b hb
    rw [hn₂] at h4
    omega)
  -- the cycles of the two diagrams have their images in cycles
  have hA : ∀ a, G₁.next.SameCycle i a → G.next.SameCycle (c₁ i) (c₁ a) := fun a ha => by
    obtain ⟨k, rfl⟩ := ha.exists_nat_pow_eq
    clear ha
    induction k with
    | zero => exact Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hk : G₁.next ((G₁.next ^ k) i) = i
      · rw [hk]
      · rw [← h1 _ hk]
        exact Perm.sameCycle_apply_right.2 ih
  have s₁ : ∀ a, G.next.SameCycle (c₁ a) (c₁ (G₁.next a)) := fun a => by
    by_cases ha : G₁.next a = i
    · rw [ha]
      exact (hA a ⟨-1, by rw [← ha]; simp⟩).symm
    · rw [← h1 a ha]
      exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have s₂ : ∀ b, G.next.SameCycle (c₂ b) (c₂ (G₂.next b)) := fun b => by
    rcases eq_or_ne b j with rfl | hb
    · rw [← h2 (G₁.next.symm i) (Equiv.apply_symm_apply _ _), ← hij]
      exact Perm.sameCycle_apply_right.2 (hA _ ⟨-1, rfl⟩)
    · rw [← h3 b hb]
      exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  -- the component of a column in the two diagrams
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : Fin p → G₁.Component ⊕ G₂.Component,
      (∀ a, g (c₁ a) = Sum.inl (G₁.comp a)) ∧ ∀ b, g (c₂ b) =
        if G₂.comp b = G₂.comp j then Sum.inl (G₁.comp i) else Sum.inr (G₂.comp b) := by
    refine ⟨fun c => if hc : ∃ a, c₁ a = c then Sum.inl (G₁.comp hc.choose) else
      if hc : ∃ b, c₂ b = c then (if G₂.comp hc.choose = G₂.comp j then Sum.inl (G₁.comp i)
        else Sum.inr (G₂.comp hc.choose)) else Sum.inl (G₁.comp i), fun a => ?_, fun b => ?_⟩
    · have ha : ∃ a', c₁ a' = c₁ a := ⟨a, rfl⟩
      simp only [dif_pos ha, c₁.injective ha.choose_spec]
    · have hb : ∃ b', c₂ b' = c₂ b := ⟨b, rfl⟩
      by_cases ha : ∃ a, c₁ a = c₂ b
      · obtain ⟨h4, rfl⟩ := (hc _ _).1 ha.choose_spec
        simp only [dif_pos ha, h4, if_true]
      · simp only [dif_neg ha, dif_pos hb, c₂.injective hb.choose_spec]
  have hg : ∀ c, g (G.next c) = g c := fun c => by
    rcases hcover c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : G₁.next a = i
      · rw [h2 a ha, hg₂, G₂.comp_next, if_pos rfl, hg₁, ← ha, G₁.comp_next]
      · rw [h1 a ha, hg₁, hg₁, G₁.comp_next]
    · rcases eq_or_ne b j with rfl | hb
      · rw [← hij, h1 i (G₁.next_ne i), hg₁, hg₁, G₁.comp_next]
      · rw [h3 b hb, hg₂, hg₂, G₂.comp_next]
  have hg' : ∀ c c', G.comp c = G.comp c' → g c = g c' := fun c c' hcc => by
    obtain ⟨k, rfl⟩ := (G.comp_eq_comp_iff.1 hcc).exists_nat_pow_eq
    clear hcc
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, hg, ← ih]
  -- the components of the connected sum
  let F₁ : G₁.Component → G.Component := Quotient.map c₁ fun _ _ h => sameCycle_map s₁ h
  let F₂ : G₂.Component → G.Component := Quotient.map c₂ fun _ _ h => sameCycle_map s₂ h
  have hF : Function.Bijective
      (Sum.elim F₁ fun y : {y : G₂.Component // y ≠ G₂.comp j} => F₂ y.1) := by
    constructor
    · rintro (x | ⟨x, hx⟩) (y | ⟨y, hy⟩) hxy
      · obtain ⟨a, rfl⟩ := G₁.comp_surjective x
        obtain ⟨a', rfl⟩ := G₁.comp_surjective y
        have h4 := hg' (c₁ a) (c₁ a') hxy
        rw [hg₁, hg₁] at h4
        rw [Sum.inl_injective h4]
      · obtain ⟨a, rfl⟩ := G₁.comp_surjective x
        obtain ⟨b, rfl⟩ := G₂.comp_surjective y
        have h4 := hg' (c₁ a) (c₂ b) hxy
        rw [hg₁, hg₂, if_neg hy] at h4
        exact (Sum.inl_ne_inr h4).elim
      · obtain ⟨b, rfl⟩ := G₂.comp_surjective x
        obtain ⟨a, rfl⟩ := G₁.comp_surjective y
        have h4 := hg' (c₂ b) (c₁ a) hxy
        rw [hg₁, hg₂, if_neg hx] at h4
        exact (Sum.inr_ne_inl h4).elim
      · obtain ⟨b, rfl⟩ := G₂.comp_surjective x
        obtain ⟨b', rfl⟩ := G₂.comp_surjective y
        have h4 := hg' (c₂ b) (c₂ b') hxy
        rw [hg₂, hg₂, if_neg hx, if_neg hy] at h4
        exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h4))
    · intro x
      obtain ⟨c, rfl⟩ := G.comp_surjective x
      rcases hcover c with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨Sum.inl (G₁.comp a), rfl⟩
      · by_cases hb : G₂.comp b = G₂.comp j
        · refine ⟨Sum.inl (G₁.comp i), ?_⟩
          change G.comp (c₁ i) = _
          rw [hij]
          exact (G.comp_eq_comp_iff.2 (sameCycle_map s₂ (G₂.comp_eq_comp_iff.1 hb))).symm
        · exact ⟨Sum.inr ⟨G₂.comp b, hb⟩, rfl⟩
  have h4 := Fintype.card_congr (Equiv.ofBijective _ hF)
  have h5 := Fintype.card_congr (Equiv.optionSubtypeNe (G₂.comp j))
  rw [Fintype.card_sum] at h4
  rw [Fintype.card_option] at h5
  omega

end Grid

end Published3
