/-
The lowest degree of the 2-morphisms from a word `u^d v^c u^a v^r` of one colour to an identity
1-morphism of the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Lowest.Step

/-!
# The lowest degree of the 2-morphisms from a word of one colour to an identity

Let `u = (s, i)` and `v = (-s, i)` be the two letters of a colour `i` of the 2-category `U` of
Khovanov and Lauda, in either order, and let `n = s ⟨h_i, λ⟩` for a weight `λ`.  Suppose that
the 2-morphisms from the words `u^p v^p`, at every weight `μ`, to the identity 1-morphism
have the lowest degree `d_i p (1 - s ⟨h_i, μ⟩)`.  Then for `d + a = c + r` and `c ≤ d - n` the
2-morphisms from the word `u^d v^c u^a v^r` at `λ` to the identity 1-morphism have the lowest
degree `d_i ((d + a) (1 - n) - 2 j (d + a - n - j))` with `j = min a c`
(`KacMoody.U.wordLowest_sort`).

The proof moves the letters `v` of the block `v^c` to the right through the block `u^a`, one
at a time (`KacMoody.U.wordLowest_pass_block`, `KacMoody.U.wordLowest_cap_block`): by the swap
relation of `Canon.Lemmas.KacMoody.Lowest.Step` a letter `v` either passes the whole block or
is capped off with one of its letters, and of the two words so obtained exactly one carries the
lowest degree, the other one starting strictly higher.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

omit [AddCommGroup X] in
/-- Two adjacent blocks of the same letter form one block. -/
theorem append_replicate_append_replicate (A B : List (Letter I)) (l : Letter I) (m j : ℕ) :
    (A ++ List.replicate m l) ++ (List.replicate j l ++ B) =
      A ++ List.replicate (m + j) l ++ B := by
  rw [List.replicate_add]
  simp only [List.append_assoc]

include hα in
/-- The pairing of the coroot of `i` with the weight on the left of a block of `j` equal letters
of colour `i`. -/
theorem coroot_wordAct_replicate_append (i : I) (t : ℤˣ) (j : ℕ) (B : List (Letter I))
    (lam : X) :
    h i (wordAct (act α) (List.replicate j (t, i) ++ B) lam) =
      h i (wordAct (act α) B lam) + 2 * (j : ℤ) * ((t : ℤˣ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, wordAct_cons, coroot_act hα, ih, C.cartan_diag]
    push_cast
    ring

variable [Fact (IsBubbleCompatible α h Q c)]

/-- A letter `v = (-s, i)` passes a block of `j` letters `u = (s, i)`: the lowest degree of the
2-morphisms from the word `A u^m v u^j B` is that of the word `A u^(m+j) v B`, when the
2-morphisms from the word `A u^(m+j-1) B` vanish up to the degree of the lowest cap. -/
theorem U.wordLowest_pass_block (s : ℤˣ) (i : I) {a b : U k α h Q c} (g : a ⟶ b)
    (A B : List (Letter I)) {N : ℤ} (j : ℕ) :
    ∀ m : ℕ,
      U.WordLowest C hα hQ0 hQ g (A ++ List.replicate (m + j) (s, i) ++ [(-s, i)] ++ B) N →
      U.WordVanish C hα hQ0 hQ g (A ++ List.replicate (m + j - 1) (s, i) ++ B)
        (N - (C.d i : ℤ) * (1 + ((s : ℤˣ) : ℤ) * h i (wordAct (act α) B a.as)) + 1) →
      U.WordLowest C hα hQ0 hQ g
        (A ++ List.replicate m (s, i) ++ [(-s, i)] ++ List.replicate j (s, i) ++ B) N := by
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hs : ((s : ℤˣ) : ℤ) * ((s : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with h1 | h1 <;> simp [h1]
  induction j with
  | zero =>
    intro m H _
    simpa using H
  | succ j ih =>
    intro m H H'
    have e1 : A ++ List.replicate m (s, i) ++ [(-s, i)] ++ List.replicate (j + 1) (s, i) ++ B =
        (A ++ List.replicate m (s, i)) ++ [(-s, i), (s, i)] ++ (List.replicate j (s, i) ++ B) := by
      simp [List.replicate_succ]
    have e2 : (A ++ List.replicate m (s, i)) ++ [(s, i), (-s, i)] ++
        (List.replicate j (s, i) ++ B) =
        A ++ List.replicate (m + 1) (s, i) ++ [(-s, i)] ++ List.replicate j (s, i) ++ B := by
      simp [List.replicate_succ']
    have e3 : (A ++ List.replicate m (s, i)) ++ (List.replicate j (s, i) ++ B) =
        A ++ List.replicate (m + (j + 1) - 1) (s, i) ++ B := by
      rw [show m + (j + 1) - 1 = m + j by omega]
      exact append_replicate_append_replicate A B _ m j
    rw [e1]
    refine U.wordLowest_swap_pass C hα hQ0 hQ s i g _ _ ?_ ?_
    · rw [e2]
      exact ih (m + 1) (by rwa [show m + 1 + j = m + (j + 1) by omega])
        (by rwa [show m + 1 + j - 1 = m + (j + 1) - 1 by omega])
    · rw [e3]
      refine H'.mono ?_
      rw [coroot_wordAct_replicate_append C hα]
      have h1 : ((s : ℤˣ) : ℤ) * (h i (wordAct (act α) B a.as) + 2 * (j : ℤ) * ((s : ℤˣ) : ℤ)) =
          ((s : ℤˣ) : ℤ) * h i (wordAct (act α) B a.as) + 2 * (j : ℤ) := by
        linear_combination (2 * (j : ℤ)) * hs
      rw [h1]
      have h2 : (0 : ℤ) ≤ (C.d i : ℤ) * (2 * (j : ℤ)) := by positivity
      linarith

/-- A letter `v = (-s, i)` is capped off with the last letter of a block of `j + 1` letters
`u = (s, i)`: the lowest degree of the 2-morphisms from the word `A u^m v u^(j+1) B` is that
of the word `A u^(m+j) B`, shifted by the degree of the cap without dots, when the 2-morphisms
from the word `A u^(m+j+1) v B` vanish up to that degree. -/
theorem U.wordLowest_cap_block (s : ℤˣ) (i : I) {a b : U k α h Q c} (g : a ⟶ b)
    (A B : List (Letter I)) {N : ℤ} (j : ℕ) :
    ∀ m : ℕ,
      U.WordVanish C hα hQ0 hQ g (A ++ List.replicate (m + j + 1) (s, i) ++ [(-s, i)] ++ B)
        (N + 1) →
      U.WordLowest C hα hQ0 hQ g (A ++ List.replicate (m + j) (s, i) ++ B)
        (N - (C.d i : ℤ) * (1 + ((s : ℤˣ) : ℤ) * h i (wordAct (act α) B a.as))) →
      U.WordLowest C hα hQ0 hQ g
        (A ++ List.replicate m (s, i) ++ [(-s, i)] ++ List.replicate (j + 1) (s, i) ++ B) N := by
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hs : ((s : ℤˣ) : ℤ) * ((s : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with h1 | h1 <;> simp [h1]
  induction j with
  | zero =>
    intro m H H'
    have e1 : A ++ List.replicate m (s, i) ++ [(-s, i)] ++ List.replicate (0 + 1) (s, i) ++ B =
        (A ++ List.replicate m (s, i)) ++ [(-s, i), (s, i)] ++ B := by
      simp
    have e2 : (A ++ List.replicate m (s, i)) ++ [(s, i), (-s, i)] ++ B =
        A ++ List.replicate (m + 0 + 1) (s, i) ++ [(-s, i)] ++ B := by
      simp [List.replicate_succ']
    rw [e1]
    refine U.wordLowest_swap_cap C hα hQ0 hQ s i g _ _ ?_ ?_
    · rw [e2]
      exact H
    · exact H'
  | succ j ih =>
    intro m H H'
    have e1 : A ++ List.replicate m (s, i) ++ [(-s, i)] ++ List.replicate (j + 1 + 1) (s, i) ++ B =
        (A ++ List.replicate m (s, i)) ++ [(-s, i), (s, i)] ++
          (List.replicate (j + 1) (s, i) ++ B) := by
      simp [List.replicate_succ]
    have e2 : (A ++ List.replicate m (s, i)) ++ [(s, i), (-s, i)] ++
        (List.replicate (j + 1) (s, i) ++ B) =
        A ++ List.replicate (m + 1) (s, i) ++ [(-s, i)] ++ List.replicate (j + 1) (s, i) ++ B := by
      simp [List.replicate_succ']
    have e3 : (A ++ List.replicate m (s, i)) ++ (List.replicate (j + 1) (s, i) ++ B) =
        A ++ List.replicate (m + (j + 1)) (s, i) ++ B :=
      append_replicate_append_replicate A B _ m (j + 1)
    rw [e1]
    refine U.wordLowest_swap_pass C hα hQ0 hQ s i g _ _ ?_ ?_
    · rw [e2]
      exact ih (m + 1) (by rwa [show m + 1 + j + 1 = m + (j + 1) + 1 by omega])
        (by rwa [show m + 1 + j = m + (j + 1) by omega])
    · rw [e3]
      refine H'.wordVanish ?_
      rw [coroot_wordAct_replicate_append C hα]
      have h1 : ((s : ℤˣ) : ℤ) *
          (h i (wordAct (act α) B a.as) + 2 * ((j + 1 : ℕ) : ℤ) * ((s : ℤˣ) : ℤ)) =
          ((s : ℤˣ) : ℤ) * h i (wordAct (act α) B a.as) + 2 * ((j + 1 : ℕ) : ℤ) := by
        linear_combination (2 * ((j + 1 : ℕ) : ℤ)) * hs
      rw [h1]
      have h2 : (1 : ℤ) ≤ (C.d i : ℤ) * (2 * ((j + 1 : ℕ) : ℤ)) := by
        have h3 : (1 : ℤ) ≤ ((j + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos j
        nlinarith
      linarith

/-- The lowest degree of the 2-morphisms from the word `u^d v^c u^a v^r` to the identity
1-morphism, for the letters `u = (s, i)` and `v = (-s, i)` of a colour `i` and
`n = s ⟨h_i, λ⟩`: when `d + a = c + r` and `c ≤ d - n` it is
`d_i ((d + a) (1 - n) - 2 j (d + a - n - j))` with `j = min a c`, given that the 2-morphisms
from the words `u^p v^p` at a weight `μ` to the identity 1-morphism have the lowest degree
`d_i p (1 - s ⟨h_i, μ⟩)`. -/
theorem U.wordLowest_sort (s : ℤˣ) (i : I)
    (hbase : ∀ (p : ℕ) (lam : U k α h Q c), U.WordLowest C hα hQ0 hQ (𝟙 lam)
      (List.replicate p (s, i) ++ List.replicate p (-s, i))
      ((C.d i : ℤ) * ((p : ℤ) * (1 - ((s : ℤˣ) : ℤ) * h i lam.as))))
    (lam : U k α h Q c) (d c' : ℕ) :
    ∀ a r : ℕ, d + a = c' + r → (c' : ℤ) ≤ (d : ℤ) - ((s : ℤˣ) : ℤ) * h i lam.as →
      U.WordLowest C hα hQ0 hQ (𝟙 lam)
        (List.replicate d (s, i) ++ List.replicate c' (-s, i) ++ List.replicate a (s, i) ++
          List.replicate r (-s, i))
        ((C.d i : ℤ) * (((d : ℤ) + a) * (1 - ((s : ℤˣ) : ℤ) * h i lam.as) -
          2 * ((min a c' : ℕ) : ℤ) *
            ((d : ℤ) + a - ((s : ℤˣ) : ℤ) * h i lam.as - ((min a c' : ℕ) : ℤ)))) := by
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hs : ((s : ℤˣ) : ℤ) * ((s : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with h1 | h1 <;> simp [h1]
  induction c' with
  | zero =>
    intro a r hcl _
    have e1 : List.replicate d (s, i) ++ List.replicate 0 (-s, i) ++ List.replicate a (s, i) ++
        List.replicate r (-s, i) =
        List.replicate (d + a) (s, i) ++ List.replicate (d + a) (-s, i) := by
      obtain rfl : r = d + a := by omega
      simp
    rw [e1]
    have h1 := hbase (d + a) lam
    simpa using h1
  | succ c₁ ih =>
    intro a r hcl hH2
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have e1 : List.replicate d (s, i) ++ List.replicate (c₁ + 1) (-s, i) ++
          List.replicate 0 (s, i) ++ List.replicate r (-s, i) =
          List.replicate d (s, i) ++ List.replicate c₁ (-s, i) ++ List.replicate 0 (s, i) ++
            List.replicate (r + 1) (-s, i) := by
        have h1 : List.replicate (c₁ + 1) (-s, i) ++ List.replicate r (-s, i) =
            List.replicate c₁ (-s, i) ++ List.replicate (r + 1) (-s, i) := by
          rw [List.replicate_append_replicate, List.replicate_append_replicate]
          congr 1
          omega
        rw [List.replicate_zero, List.append_nil, List.append_nil, List.append_assoc,
          List.append_assoc, h1]
      rw [e1]
      have h1 := ih 0 (r + 1) (by omega) (by push_cast at hH2; linarith)
      simpa using h1
    · obtain ⟨a₁, rfl⟩ : ∃ a₁, a = a₁ + 1 := ⟨a - 1, by omega⟩
      have hr : (r : ℤ) = (d : ℤ) + a₁ - c₁ := by
        have h1 : ((d + (a₁ + 1) : ℕ) : ℤ) = ((c₁ + 1 + r : ℕ) : ℤ) := by rw [hcl]
        push_cast at h1
        linarith
      have hμ : ((s : ℤˣ) : ℤ) * h i (wordAct (act α) (List.replicate r (-s, i)) lam.as) =
          ((s : ℤˣ) : ℤ) * h i lam.as - 2 * (r : ℤ) := by
        have h1 := coroot_wordAct_replicate_append C hα i (-s) r [] lam.as
        rw [List.append_nil, wordAct_nil] at h1
        rw [h1, Units.val_neg]
        linear_combination (-2 * (r : ℤ)) * hs
      have e1 : List.replicate d (s, i) ++ List.replicate (c₁ + 1) (-s, i) ++
          List.replicate (a₁ + 1) (s, i) ++ List.replicate r (-s, i) =
          (List.replicate d (s, i) ++ List.replicate c₁ (-s, i)) ++ List.replicate 0 (s, i) ++
            [(-s, i)] ++ List.replicate (a₁ + 1) (s, i) ++ List.replicate r (-s, i) := by
        simp [List.replicate_succ']
      have epass : (List.replicate d (s, i) ++ List.replicate c₁ (-s, i)) ++
          List.replicate (a₁ + 1) (s, i) ++ [(-s, i)] ++ List.replicate r (-s, i) =
          List.replicate d (s, i) ++ List.replicate c₁ (-s, i) ++
            List.replicate (a₁ + 1) (s, i) ++ List.replicate (r + 1) (-s, i) := by
        simp [List.replicate_succ]
      have hpass := ih (a₁ + 1) (r + 1) (by omega) (by push_cast at hH2; linarith)
      have hcap := ih a₁ r (by omega) (by push_cast at hH2; linarith)
      rw [e1]
      push_cast at hH2
      rcases le_or_gt (c₁ + 1) (a₁ + 1) with hca | hca
      · rw [min_eq_right hca]
        rw [min_eq_right (show c₁ ≤ a₁ + 1 by omega)] at hpass
        rw [min_eq_right (show c₁ ≤ a₁ by omega)] at hcap
        have hca' : (c₁ : ℤ) ≤ a₁ := by exact_mod_cast (show c₁ ≤ a₁ by omega)
        refine U.wordLowest_cap_block C hα hQ0 hQ s i (𝟙 lam) _ _ a₁ 0 ?_ ?_
        · rw [show 0 + a₁ + 1 = a₁ + 1 by omega, epass]
          refine hpass.wordVanish ?_
          push_cast
          have h2 : (1 : ℤ) ≤ (d : ℤ) + (a₁ + 1) - ((s : ℤˣ) : ℤ) * h i lam.as - 2 * c₁ - 1 := by
            linarith
          nlinarith
        · rw [hμ, zero_add]
          have e : (C.d i : ℤ) * (((d : ℤ) + ((a₁ + 1 : ℕ) : ℤ)) *
              (1 - ((s : ℤˣ) : ℤ) * h i lam.as) - 2 * ((c₁ + 1 : ℕ) : ℤ) *
                ((d : ℤ) + ((a₁ + 1 : ℕ) : ℤ) - ((s : ℤˣ) : ℤ) * h i lam.as -
                  ((c₁ + 1 : ℕ) : ℤ))) -
              (C.d i : ℤ) * (1 + (((s : ℤˣ) : ℤ) * h i lam.as - 2 * (r : ℤ))) =
              (C.d i : ℤ) * (((d : ℤ) + a₁) * (1 - ((s : ℤˣ) : ℤ) * h i lam.as) -
                2 * (c₁ : ℤ) * ((d : ℤ) + a₁ - ((s : ℤˣ) : ℤ) * h i lam.as - c₁)) := by
            rw [hr]
            push_cast
            ring
          rw [e]
          exact hcap
      · rw [min_eq_left (show a₁ + 1 ≤ c₁ + 1 by omega)]
        rw [min_eq_left (show a₁ + 1 ≤ c₁ by omega)] at hpass
        rw [min_eq_left (show a₁ ≤ c₁ by omega)] at hcap
        have hca' : (a₁ : ℤ) + 1 ≤ c₁ := by exact_mod_cast (show a₁ + 1 ≤ c₁ by omega)
        refine U.wordLowest_pass_block C hα hQ0 hQ s i (𝟙 lam) _ _ (a₁ + 1) 0 ?_ ?_
        · rw [zero_add, epass]
          exact hpass
        · rw [hμ, show 0 + (a₁ + 1) - 1 = a₁ by omega]
          refine hcap.wordVanish ?_
          rw [hr]
          push_cast
          have h2 : (2 : ℤ) ≤ (C.d i : ℤ) * (2 * ((c₁ : ℤ) - a₁)) := by nlinarith
          linarith

end KacMoody
