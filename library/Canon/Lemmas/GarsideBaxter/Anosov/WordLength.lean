/-
Word lengths of products.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov

/-!
# Word lengths of products

## Main results

* `GarsideBaxter.Anosov.exists_wordLength_prod_le`
-/

open FockGoncharov

namespace GarsideBaxter.Anosov

variable {Γ : Type*} [Group Γ]

/-- A bound on the word lengths of the products of a finite set. -/
theorem exists_wordLength_prod_le {gens : Set Γ} (hgens : Subgroup.closure gens = ⊤)
    (Δ : Finset Γ) : ∃ L : ℕ, ∀ l : List Γ, (∀ x ∈ l, x ∈ Δ) →
      wordLength gens l.prod ≤ L * l.length := by
  have hex : ∀ x : Γ, ∃ l : List Γ, (∀ y ∈ l, y ∈ gens ∨ y⁻¹ ∈ gens) ∧ l.prod = x := fun x => by
    have hx : x ∈ (Subgroup.closure gens).toSubmonoid := by rw [hgens]; trivial
    rw [Subgroup.closure_toSubmonoid] at hx
    obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hx
    exact ⟨l, fun y hy => (hl y hy).imp_right Set.mem_inv.1, hp⟩
  choose w hw hwp using hex
  refine ⟨Δ.sup fun x => (w x).length, fun l hl => Nat.sInf_le ?_ |>.trans
    (le_of_le_of_eq (?_ : (l.flatMap w).length ≤ _) rfl)⟩
  · refine ⟨l.flatMap w, rfl, fun y hy => ?_, ?_⟩
    · obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hy
      exact hw x y hx
    · induction l with
      | nil => simp
      | cons a l ih =>
        simp [hwp, ih fun x hx => hl x (List.mem_cons_of_mem a hx)]
  · induction l with
    | nil => simp
    | cons a l ih =>
      have h1 : (w a).length ≤ Δ.sup fun x => (w x).length :=
        Finset.le_sup (f := fun x => (w x).length) (hl a List.mem_cons_self)
      have h2 := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      nlinarith

end GarsideBaxter.Anosov
