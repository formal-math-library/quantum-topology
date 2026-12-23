/-
The pairing along a word of the values of two cocycles, and the cup product on the relator.
-/
import Canon.Lemmas.Goldman.Symplectic.HandleDuality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.LinearCombination

/-!
# The pairing along a word

For a representation `ρ`, an invariant bilinear form `B` and a word of letters, each with a group
element and a pair of vectors, fusing the letters one after the other pairs the value of the
first cocycle on each letter with the value of the second one on the letters after it.  On a word
with product `1` of the handles `⁅aᵢ, bᵢ⁆` and punctures `cⱼ` this is twice the cup product
evaluated on the relative fundamental chain.

## Main results

* `QuasiHamiltonian.wordPairing_append`: the pairing of a concatenation.
* `QuasiHamiltonian.wordPairing_eq_two_mul`: the pairing on a word with closed first cocycle.
* `QuasiHamiltonian.wordPairing_handleLetters_append`: for handles and punctures, twice the cup
  product on the relative fundamental chain with boundary terms.
-/

open scoped commutatorElement

namespace QuasiHamiltonian

section Word

variable {k V G ι κ : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Monoid G]
  (ρ : Representation k G V) (B : LinearMap.BilinForm k V) (g : ι → G) (u w : ι → V)

/-- The value on a word of the cocycle with the values `u` on the letters. -/
def wordCocycle : List ι → V
  | [] => 0
  | i :: L => u i + ρ (g i) (wordCocycle L)

/-- The sum over the letters of the pairing of the value of `u` on a letter with the value of
`w` on the letters after it, translated to the start of the word. -/
def wordCup : List ι → k
  | [] => 0
  | i :: L => B (u i) (ρ (g i) (wordCocycle ρ g w L)) + wordCup L

/-- The alternating pairing along a word. -/
def wordPairing (L : List ι) : k :=
  wordCup ρ B g u w L - wordCup ρ B g w u L

/-- The cocycle on the empty word. -/
@[simp] theorem wordCocycle_nil : wordCocycle ρ g u [] = 0 := rfl

/-- The cocycle on a word with a first letter. -/
@[simp] theorem wordCocycle_cons (i : ι) (L : List ι) :
    wordCocycle ρ g u (i :: L) = u i + ρ (g i) (wordCocycle ρ g u L) := rfl

/-- The cup sum on the empty word. -/
@[simp] theorem wordCup_nil : wordCup ρ B g u w [] = 0 := rfl

/-- The cup sum on a word with a first letter. -/
@[simp] theorem wordCup_cons (i : ι) (L : List ι) : wordCup ρ B g u w (i :: L) =
    B (u i) (ρ (g i) (wordCocycle ρ g w L)) + wordCup ρ B g u w L := rfl

/-- The pairing of a single letter vanishes. -/
@[simp] theorem wordPairing_singleton (i : ι) : wordPairing ρ B g u w [i] = 0 := by
  simp [wordPairing]

/-- The cocycle of a concatenation. -/
theorem wordCocycle_append (L L' : List ι) : wordCocycle ρ g u (L ++ L') =
    wordCocycle ρ g u L + ρ (L.map g).prod (wordCocycle ρ g u L') := by
  induction L with
  | nil => simp
  | cons i L ih => simp [ih, add_assoc]

variable {ρ B} in
/-- The cup sum of a concatenation. -/
theorem wordCup_append (hB : ∀ (a : G) x y, B (ρ a x) (ρ a y) = B x y) (L L' : List ι) :
    wordCup ρ B g u w (L ++ L') = wordCup ρ B g u w L + wordCup ρ B g u w L' +
      B (wordCocycle ρ g u L) (ρ (L.map g).prod (wordCocycle ρ g w L')) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.cons_append, wordCup_cons, ih, wordCocycle_append, List.map_cons,
      List.prod_cons, map_mul, Module.End.mul_apply, wordCocycle_cons, map_add,
      LinearMap.add_apply, hB]
    ring

variable {ρ B} in
/-- The pairing of a concatenation. -/
theorem wordPairing_append (hB : ∀ (a : G) x y, B (ρ a x) (ρ a y) = B x y) (L L' : List ι) :
    wordPairing ρ B g u w (L ++ L') = wordPairing ρ B g u w L + wordPairing ρ B g u w L' +
      (B (wordCocycle ρ g u L) (ρ (L.map g).prod (wordCocycle ρ g w L')) -
        B (wordCocycle ρ g w L) (ρ (L.map g).prod (wordCocycle ρ g u L'))) := by
  simp only [wordPairing, wordCup_append g _ _ hB]
  ring

variable {ρ B} in
/-- The cup sum plus the cup sum with the two cocycles exchanged. -/
theorem wordCup_add_swap (hB : ∀ (a : G) x y, B (ρ a x) (ρ a y) = B x y)
    (hs : ∀ x y, B x y = B y x) (L : List ι) :
    wordCup ρ B g u w L + wordCup ρ B g w u L =
      B (wordCocycle ρ g u L) (wordCocycle ρ g w L) - (L.map fun i => B (u i) (w i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [wordCup_cons, wordCocycle_cons, map_add, LinearMap.add_apply, hB, List.map_cons,
      List.sum_cons, hs (w i) (ρ (g i) _)]
    linear_combination ih

variable {ρ B} in
/-- The pairing on a word on which the first cocycle vanishes. -/
theorem wordPairing_eq_two_mul (hB : ∀ (a : G) x y, B (ρ a x) (ρ a y) = B x y)
    (hs : ∀ x y, B x y = B y x) {L : List ι} (hu : wordCocycle ρ g u L = 0) :
    wordPairing ρ B g u w L =
      2 * wordCup ρ B g u w L + (L.map fun i => B (u i) (w i)).sum := by
  have h := wordCup_add_swap g u w hB hs L
  rw [hu, map_zero, LinearMap.zero_apply] at h
  rw [wordPairing]
  linear_combination -h

/-- Pulling the representation back along a homomorphism. -/
theorem wordCocycle_comp {Γ : Type*} [Monoid Γ] (f : Γ →* G) (h : ι → Γ) (L : List ι) :
    wordCocycle (ρ.comp f) h u L = wordCocycle ρ (f ∘ h) u L := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [ih]

/-- Pulling the representation back along a homomorphism does not change the cup sum. -/
theorem wordCup_comp {Γ : Type*} [Monoid Γ] (f : Γ →* G) (h : ι → Γ) (L : List ι) :
    wordCup (ρ.comp f) B h u w L = wordCup ρ B (f ∘ h) u w L := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [ih, wordCocycle_comp]

variable {g u w} in
/-- The cocycle depends only on the values on the letters. -/
theorem wordCocycle_eq_of_forall₂ {g' : κ → G} {u' : κ → V} {L : List ι} {L' : List κ}
    (h : List.Forall₂ (fun i j => g i = g' j ∧ u i = u' j) L L') :
    wordCocycle ρ g u L = wordCocycle ρ g' u' L' := by
  induction h with
  | nil => rfl
  | cons hij _ ih => simp [hij.1, hij.2, ih]

variable {g u w} in
/-- The cup sum depends only on the values on the letters. -/
theorem wordCup_eq_of_forall₂ {g' : κ → G} {u' w' : κ → V} {L : List ι} {L' : List κ}
    (h : List.Forall₂ (fun i j => g i = g' j ∧ u i = u' j ∧ w i = w' j) L L') :
    wordCup ρ B g u w L = wordCup ρ B g' u' w' L' := by
  induction h with
  | nil => rfl
  | @cons i j L L' hij hL ih =>
    rw [wordCup_cons, wordCup_cons, hij.1, hij.2.1, ih,
      wordCocycle_eq_of_forall₂ ρ (hL.imp fun _ _ h => ⟨h.1, h.2.2⟩)]

variable {g u w} in
/-- The pairing depends only on the values on the letters. -/
theorem wordPairing_eq_of_forall₂ {g' : κ → G} {u' w' : κ → V} {L : List ι} {L' : List κ}
    (h : List.Forall₂ (fun i j => g i = g' j ∧ u i = u' j ∧ w i = w' j) L L') :
    wordPairing ρ B g u w L = wordPairing ρ B g' u' w' L' := by
  rw [wordPairing, wordPairing, wordCup_eq_of_forall₂ ρ B h,
    wordCup_eq_of_forall₂ ρ B (h.imp fun _ _ h => ⟨h.1, h.2.2, h.2.1⟩)]

end Word

section Surface

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {Γ : Type*} [Group Γ]
  {ρ : Representation k Γ V} {B : LinearMap.BilinForm k V} {U W : Γ → V} {g r : ℕ}

/-- The letters `aᵢ, bᵢ, aᵢ⁻¹, bᵢ⁻¹` of the handles, one after the other. -/
def handleLetters {M : Type*} [Inv M] (a b : Fin g → M) : List M :=
  (List.ofFn fun i => [a i, b i, (a i)⁻¹, (b i)⁻¹]).flatten

/-- The letters of one more handle. -/
theorem handleLetters_succ {M : Type*} [Inv M] (a b : Fin (g + 1) → M) :
    handleLetters a b = handleLetters (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) ++
      [a (Fin.last g), b (Fin.last g), (a (Fin.last g))⁻¹, (b (Fin.last g))⁻¹] := by
  rw [handleLetters, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
  simp [handleLetters]

/-- A relation between the generators, preserved by inversion, relates the letters of the
handles. -/
theorem forall₂_handleLetters {M N : Type*} [Inv M] [Inv N] {R : M → N → Prop}
    (hR : ∀ x y, R x y → R x⁻¹ y⁻¹) {a b : Fin g → M} {a' b' : Fin g → N}
    (ha : ∀ i, R (a i) (a' i)) (hb : ∀ i, R (b i) (b' i)) :
    List.Forall₂ R (handleLetters a b) (handleLetters a' b') := by
  induction g with
  | zero => simp [handleLetters]
  | succ g ih =>
    rw [handleLetters_succ, handleLetters_succ]
    refine List.rel_append (ih (fun i => ha _) fun i => hb _) ?_
    simp [ha, hb, hR _ _ (ha _), hR _ _ (hb _)]

/-- The product of the letters of the handles. -/
theorem prod_handleLetters (a b : Fin g → Γ) :
    (handleLetters a b).prod = Goldman.commutatorPrefix a b g := by
  simp [handleLetters, List.prod_flatten, Goldman.commutatorPrefix_self, List.map_ofFn,
    Function.comp_def, commutatorElement_def, mul_assoc]

/-- A cocycle on a word is its value on the product. -/
theorem wordCocycle_id (hU : ∀ x y, U (x * y) = U x + ρ x (U y)) (L : List Γ) :
    wordCocycle ρ id U L = U L.prod := by
  induction L with
  | nil => simp [Goldman.cocycle_one hU]
  | cons x L ih => simp [ih, hU]

/-- The cup sum of a concatenation, for cocycles. -/
theorem wordCup_id_append (hB : ∀ (a : Γ) x y, B (ρ a x) (ρ a y) = B x y)
    (hU : ∀ x y, U (x * y) = U x + ρ x (U y)) (L L' : List Γ) :
    wordCup ρ B id U W (L ++ L') = wordCup ρ B id U W L + wordCup ρ B id U W (L.prod :: L') := by
  rw [wordCup_append id U W hB, wordCocycle_id hU, wordCup_cons, List.map_id]
  simp only [id]
  ring

/-- The cup sum over the handles, as the cup product of the prefixes with the letters. -/
theorem wordCup_handleLetters (hB : ∀ (a : Γ) x y, B (ρ a x) (ρ a y) = B x y)
    (hU : ∀ x y, U (x * y) = U x + ρ x (U y)) (hW : ∀ x y, W (x * y) = W x + ρ x (W y))
    (a b : Fin g → Γ) :
    wordCup ρ B id U W (handleLetters a b) + ∑ i, (B (U (a i)) (W (a i)) + B (U (b i)) (W (b i))) =
      Goldman.handleSum a b fun x y => B (U x) (ρ x (W y)) := by
  have h₀ : ∀ (x : Γ), B (U x) (ρ x (W x⁻¹)) = -B (U x) (W x) := fun x => by
    rw [Goldman.cocycle_inv hW, map_neg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply, map_neg]
  have h₁ : ∀ (P x y : Γ), wordCup ρ B id U W [P, x, y, x⁻¹, y⁻¹] =
      B (U P) (ρ P (W x)) + B (U (P * x)) (ρ (P * x) (W y)) +
        B (U (P * x * y)) (ρ (P * x * y) (W x⁻¹)) +
        B (U (P * x * y * x⁻¹)) (ρ (P * x * y * x⁻¹) (W y⁻¹)) := fun P x y => by
    simp only [wordCup_cons, wordCup_nil, wordCocycle_cons, wordCocycle_nil, id, map_zero,
      add_zero, hU, map_mul, Module.End.mul_apply, map_add, LinearMap.add_apply, hB]
    ring
  induction g with
  | zero => simp [handleLetters, Goldman.handleSum]
  | succ g ih =>
    have hp : ∀ i : Fin (g + 1), Goldman.commutatorPrefix a b i =
        ((List.ofFn fun j : Fin g => ⁅a j.castSucc, b j.castSucc⁆).take i).prod := fun i => by
      rw [Goldman.commutatorPrefix, List.ofFn_succ', List.concat_eq_append,
        List.take_append_of_le_length (by simp; omega)]
    have e : Goldman.commutatorPrefix a b (Fin.last g : ℕ) =
        (handleLetters (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).prod := by
      rw [prod_handleLetters, hp]
      rfl
    rw [handleLetters_succ, wordCup_id_append hB hU, h₁, ← e, Goldman.handleSum,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hi := ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
    simp only [Goldman.handleSum, Function.comp_apply] at hi
    simp only [h₀] at hi ⊢
    have hc : ∀ i : Fin g, Goldman.commutatorPrefix a b (i.castSucc : ℕ) =
        Goldman.commutatorPrefix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) i := fun i => hp _
    simp only [hc]
    linear_combination hi

/-- The sum of the pairings of the values on the letters of the handles. -/
theorem sum_map_handleLetters (hB : ∀ (a : Γ) x y, B (ρ a x) (ρ a y) = B x y)
    (hU : ∀ x y, U (x * y) = U x + ρ x (U y)) (hW : ∀ x y, W (x * y) = W x + ρ x (W y))
    (a b : Fin g → Γ) :
    ((handleLetters a b).map fun x => B (U x) (W x)).sum =
      2 * ∑ i, (B (U (a i)) (W (a i)) + B (U (b i)) (W (b i))) := by
  have h : ∀ x : Γ, B (U x⁻¹) (W x⁻¹) = B (U x) (W x) := fun x => by
    simp [Goldman.cocycle_inv hU, Goldman.cocycle_inv hW, hB]
  rw [handleLetters, List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn,
    List.sum_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [h]
  ring

/-- On a word with product `1` of handles and punctures, the pairing with the boundary terms is
twice the cup product on the relative fundamental chain. -/
theorem wordPairing_handleLetters_append (hB : ∀ (a : Γ) x y, B (ρ a x) (ρ a y) = B x y)
    (hs : ∀ x y, B x y = B y x) (hU : ∀ x y, U (x * y) = U x + ρ x (U y))
    (hW : ∀ x y, W (x * y) = W x + ρ x (W y)) (a b : Fin g → Γ) (c : Fin r → Γ)
    (h : Goldman.commutatorPrefix a b g * (List.ofFn c).prod = 1) (ξ η : Fin r → V)
    (hξ : ∀ j, U (c j) = ξ j - ρ (c j) (ξ j)) (hη : ∀ j, W (c j) = η j - ρ (c j) (η j)) :
    wordPairing ρ B id U W (handleLetters a b ++ List.ofFn c) +
        ∑ j, (B (ρ (c j) (ξ j)) (η j) - B (ρ (c j) (η j)) (ξ j)) =
      2 * (Goldman.handleSum a b (fun x y => B (U x) (ρ x (W y))) +
        wordCup ρ B id U W (Goldman.commutatorPrefix a b g :: List.ofFn c) +
        ∑ j, B (ξ j) (W (c j))) := by
  have h0 : wordCocycle ρ id U (handleLetters a b ++ List.ofFn c) = 0 := by
    rw [wordCocycle_id hU, List.prod_append, prod_handleLetters, h, Goldman.cocycle_one hU]
  have hb : ∀ j, B (U (c j)) (W (c j)) + (B (ρ (c j) (ξ j)) (η j) - B (ρ (c j) (η j)) (ξ j)) =
      2 * B (ξ j) (W (c j)) := fun j => by
    rw [hξ, hη, hs (ρ (c j) (η j))]
    simp only [map_sub, LinearMap.sub_apply, hB]
    ring
  rw [wordPairing_eq_two_mul id U W hB hs h0, wordCup_id_append hB hU, prod_handleLetters,
    List.map_append, List.sum_append, sum_map_handleLetters hB hU hW, List.map_ofFn,
    List.sum_ofFn, ← wordCup_handleLetters hB hU hW a b]
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hb j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Function.comp_def]
  linear_combination hsum

end Surface

end QuasiHamiltonian
