/-
The word length on the monoid of positive words.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov

/-!
# Positive words are shortest

Let `e : G → ℤ` be a homomorphism with the value `1` on every element of `S`.  Then a product of
elements of `S` is a shortest word in the elements of `S` and their inverses, and every shortest
word of such a product is positive.
-/

open FockGoncharov Multiplicative

namespace Published3.PositiveLength

variable {G : Type*} [Group G] {S : Set G} {e : G →* Multiplicative ℤ}

/-- A word has at least `e` letters, and it is positive if it has `e` letters. -/
theorem toAdd_le_length (he : ∀ s ∈ S, e s = ofAdd 1) (L : List G)
    (hL : ∀ x ∈ L, x ∈ S ∨ x⁻¹ ∈ S) : toAdd (e L.prod) ≤ L.length ∧
      (toAdd (e L.prod) = L.length → L.prod ∈ Submonoid.closure S) := by
  induction L with
  | nil => exact ⟨by simp, fun _ => one_mem _⟩
  | cons x L ih =>
    obtain ⟨h₁, h₂⟩ := ih fun y hy => hL y (List.mem_cons_of_mem x hy)
    rw [List.prod_cons, map_mul, toAdd_mul, List.length_cons, Nat.cast_succ]
    rcases hL x List.mem_cons_self with hx | hx
    · rw [he x hx, toAdd_ofAdd]
      exact ⟨by omega, fun h => mul_mem (Submonoid.subset_closure hx) (h₂ (by omega))⟩
    · have : toAdd (e x) = -1 := by
        rw [← inv_inv x, map_inv, he _ hx, toAdd_inv, toAdd_ofAdd]
      rw [this]
      exact ⟨by omega, fun h => by omega⟩

/-- A positive word has `e` letters. -/
theorem toAdd_eq_length (he : ∀ s ∈ S, e s = ofAdd 1) (L : List G) (hL : ∀ x ∈ L, x ∈ S) :
    toAdd (e L.prod) = L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.prod_cons, map_mul, toAdd_mul, ih fun y hy => hL y (List.mem_cons_of_mem x hy),
      he x (hL x List.mem_cons_self), toAdd_ofAdd, List.length_cons, Nat.cast_succ, add_comm]

/-- There is a shortest word. -/
theorem exists_shortest {L : List G} (hL : ∀ x ∈ L, x ∈ S ∨ x⁻¹ ∈ S) :
    ∃ l : List G, l.length = wordLength S L.prod ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = L.prod :=
  Nat.sInf_mem (s := {k | ∃ l : List G, l.length = k ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧
    l.prod = L.prod}) ⟨_, L, rfl, hL, rfl⟩

/-- The length of a positive element. -/
theorem wordLength_eq (he : ∀ s ∈ S, e s = ofAdd 1) {x : G} (hx : x ∈ Submonoid.closure S) :
    (wordLength S x : ℤ) = toAdd (e x) := by
  obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  obtain ⟨l, hl, hlS, hlL⟩ := exists_shortest fun x hx => Or.inl (hL x hx)
  refine le_antisymm ?_ ?_
  · rw [toAdd_eq_length he L hL]
    exact Int.ofNat_le.2 (Nat.sInf_le ⟨L, rfl, fun x hx => Or.inl (hL x hx), rfl⟩)
  · rw [← hl, ← hlL]
    exact (toAdd_le_length he l hlS).1

/-- Between positive elements the length adds up exactly when the quotient is positive. -/
theorem wordLength_add_eq_iff (he : ∀ s ∈ S, e s = ofAdd 1) {x y : G}
    (hx : x ∈ Submonoid.closure S) (hy : y ∈ Submonoid.closure S) :
    wordLength S x + wordLength S (x⁻¹ * y) = wordLength S y ↔
      x⁻¹ * y ∈ Submonoid.closure S := by
  have hadd : toAdd (e (x⁻¹ * y)) = toAdd (e y) - toAdd (e x) := by
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv]
    omega
  rw [← Int.natCast_inj, Nat.cast_add, wordLength_eq he hx, wordLength_eq he hy]
  refine ⟨fun h => ?_, fun h => by rw [wordLength_eq he h, hadd]; omega⟩
  obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  obtain ⟨L', hL', rfl⟩ := Submonoid.exists_list_of_mem_closure hy
  have hprod : ((L.map Inv.inv).reverse ++ L').prod = L.prod⁻¹ * L'.prod := by
    rw [List.prod_append, ← List.prod_inv_reverse]
  obtain ⟨l, hl, hlS, hlx⟩ := exists_shortest (S := S) (L := (L.map Inv.inv).reverse ++ L')
    fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
        exact Or.inr ((inv_inv w).symm ▸ hL w hw)
      · exact Or.inl (hL' z hz)
  rw [hprod] at hl hlx
  rw [← hlx]
  refine (toAdd_le_length he l hlS).2 ?_
  rw [hlx, hadd, hl]
  exact (eq_sub_of_add_eq' h).symm

end Published3.PositiveLength
