/-
The pairings of labelled strands over the letters of a braid word and of its plat.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.PlatWrithe
import Mathlib.Tactic.Abel

/-!
# Pairings over the crossings of a braid

Let the strands of a braid word carry elements of an abelian group and let `β` pair two of them.
The pairing of the word is the signed sum of `β` over its letters, taken at the strands that cross
there.  For labels that are constant on the components of the closure and the product of numbers it
is the quadratic form of the linking matrix.  The plat of the word has the same pairing when its
descending strands carry the negative labels.

## Main definitions

* `Braid.pairing φ w F`: the signed sum of `φ` over the letters of the word `w`.

## Main results

* `ReshetikhinTuraev.pairing_mul_eq_dotProduct`: the quadratic form of the linking matrix.
* `Kontsevich.Plat.pairing_platWord`: the pairing of the plat of a word.
-/

open Braid

namespace Braid

variable {ι S : Type*} [AddCommGroup S] {n : ℕ}

/-- The signed sum over the letters of a braid word of the values of `φ` at the labels of the
strands that cross there, when the strand that starts in the slot `k` carries the label `F k`.  The
sign and the order of the two strands are those of `Braid.weightedExponent`, the case of integral
values. -/
def pairing (φ : ι → ι → S) : List (Fin (n - 1) × Bool) → (Fin n → ι) → S
  | [], _ => 0
  | a :: w, F =>
    (if a.2 then φ (F ⟨a.1.val, by omega⟩) (F ⟨a.1.val + 1, by omega⟩)
      else -φ (F ⟨a.1.val + 1, by omega⟩) (F ⟨a.1.val, by omega⟩)) +
      pairing φ w (F ∘ BraidGroup.adjSwap n a.1)

/-- The empty word has the pairing `0`. -/
theorem pairing_nil (φ : ι → ι → S) (F : Fin n → ι) : pairing φ [] F = 0 :=
  rfl

/-- The pairing of a word with one more letter in front. -/
theorem pairing_cons (φ : ι → ι → S) (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (F : Fin n → ι) : pairing φ (a :: w) F =
      (if a.2 then φ (F ⟨a.1.val, by omega⟩) (F ⟨a.1.val + 1, by omega⟩)
        else -φ (F ⟨a.1.val + 1, by omega⟩) (F ⟨a.1.val, by omega⟩)) +
        pairing φ w (F ∘ BraidGroup.adjSwap n a.1) :=
  rfl

/-- The pairing of a product of words: the labels move along the strands of the first one. -/
theorem pairing_append (φ : ι → ι → S) (u v : List (Fin (n - 1) × Bool)) (F : Fin n → ι) :
    pairing φ (u ++ v) F = pairing φ u F + pairing φ v (F ∘ ⇑(strandPerm u)⁻¹) := by
  induction u generalizing F with
  | nil =>
    rw [strandPerm_nil, inv_one]
    exact (zero_add _).symm
  | cons a u ih =>
    have h : (F ∘ ⇑(BraidGroup.adjSwap n a.1)) ∘ ⇑(strandPerm u)⁻¹ =
        F ∘ ⇑(strandPerm (a :: u))⁻¹ := by
      rw [strandPerm_cons, mul_inv_rev, BraidGroup.adjSwap, Equiv.swap_inv]
      rfl
    rw [List.cons_append, pairing_cons, pairing_cons, ih, h, add_assoc]

end Braid

namespace ReshetikhinTuraev

variable {n : ℕ}

/-- Twice the pairing by products is the sum of the crossing numbers of the ordered pairs of
strands, weighted by their labels. -/
theorem two_mul_pairing_mul (κ : Fin n → ℝ) (w : List (Fin (n - 1) × Bool))
    (p : Equiv.Perm (Fin n)) : 2 * pairing (fun x y : ℝ => x * y) w (κ ∘ p) =
      ∑ x, ∑ y, κ x * κ y * (crossingAux w p x y : ℝ) := by
  induction w generalizing p with
  | nil => simp [pairing_nil, crossingAux]
  | cons l w ih =>
    have hcomp : (κ ∘ ⇑p) ∘ ⇑(BraidGroup.adjSwap n l.1) = κ ∘ ⇑(p * BraidGroup.adjSwap n l.1) := rfl
    have hne : p ⟨l.1.val, by omega⟩ ≠ p ⟨l.1.val + 1, by omega⟩ := fun h => by
      have := p.injective h
      simp [Fin.ext_iff] at this
    have h : ∀ x y, κ x * κ y * (crossingAux (l :: w) p x y : ℝ) =
        ((if x = p ⟨l.1.val, by omega⟩ then if y = p ⟨l.1.val + 1, by omega⟩ then
            κ x * κ y * (if l.2 then 1 else -1) else 0 else 0) +
          if x = p ⟨l.1.val + 1, by omega⟩ then if y = p ⟨l.1.val, by omega⟩ then
            κ x * κ y * (if l.2 then 1 else -1) else 0 else 0) +
          κ x * κ y * (crossingAux w (p * BraidGroup.adjSwap n l.1) x y : ℝ) := by
      intro x y
      rw [crossingAux, Int.cast_add, mul_add]
      congr 1
      by_cases h1 : x = p ⟨l.1.val, by omega⟩ ∧ y = p ⟨l.1.val + 1, by omega⟩
      · obtain ⟨rfl, rfl⟩ := h1
        simp [hne]
      · by_cases h2 : x = p ⟨l.1.val + 1, by omega⟩ ∧ y = p ⟨l.1.val, by omega⟩
        · obtain ⟨rfl, rfl⟩ := h2
          simp [hne.symm]
        · rw [if_neg (by tauto)]
          simp only [← ite_and, if_neg h1, if_neg h2]
          simp
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← ih, pairing_cons, hcomp]
    simp only [Function.comp_apply]
    cases l.2 <;> simp <;> ring

/-- **The quadratic form of the linking matrix.**  For real labels that are constant on the
components of the closure, the pairing by products is `xᵀ A x` for the linking matrix `A`. -/
theorem pairing_mul_eq_dotProduct (w : List (Fin (n - 1) × Bool)) (x : Component w → ℝ) :
    pairing (fun x y : ℝ => x * y) w (x ∘ Component.mk w) =
      dotProduct x (((linkingMatrix w).map (Int.cast : ℤ → ℝ)).mulVec x) := by
  have h := two_mul_pairing_mul (x ∘ Component.mk w) w 1
  rw [Equiv.Perm.coe_one, Function.comp_id] at h
  refine mul_left_cancel₀ two_ne_zero (h.trans ?_)
  have h2 : ∀ c d, 2 * (linkingMatrix w c d : ℝ) = ∑ a, ∑ b, if Component.mk w a = c then
      if Component.mk w b = d then (crossing w a b : ℝ) else 0 else 0 := by
    intro c d
    exact_mod_cast (two_mul_linkingMatrix w c d).trans (by simp only [ite_and])
  calc ∑ a, ∑ b, (x ∘ Component.mk w) a * (x ∘ Component.mk w) b * (crossingAux w 1 a b : ℝ)
      = ∑ a, ∑ b, ∑ c, ∑ d, x c * x d * (if Component.mk w a = c then
          if Component.mk w b = d then (crossing w a b : ℝ) else 0 else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rfl
    _ = ∑ c, ∑ d, ∑ a, ∑ b, x c * x d * (if Component.mk w a = c then
          if Component.mk w b = d then (crossing w a b : ℝ) else 0 else 0) := by
        simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
          (t := (Finset.univ : Finset (Component w)))]
    _ = _ := by
        simp only [← Finset.mul_sum, ← h2, dotProduct, Matrix.mulVec, Matrix.map_apply]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

end ReshetikhinTuraev

namespace Kontsevich.Plat

open StrandChord.Plat

variable {V S : Type*} [AddCommGroup V] [AddCommGroup S] {n : ℕ}

/-- The labels of the places of a plat: the ascending strand of the pair `s` carries `ℓ s` and the
descending one `g s`. -/
def placeLabel (ℓ g : Fin n → V) (e : Fin (2 * n)) : V :=
  if isUp e then ℓ (slot e) else g (slot e)

/-- **The pairing of a plat.**  The descending strands of the plat of a word change its pairing only
by the pairings of the pairs of a descending strand and an ascending one that is not to its right,
which are counted before and after the word. -/
theorem pairing_platWord (β : V →+ V →+ S) (g : Fin n → V)
    (w : List (Fin (n - 1) × Bool)) (ℓ : Fin n → V) :
    pairing (fun x y => β x y) (platWord w.reverse).reverse (placeLabel ℓ g) +
        ∑ s, β (∑ j ∈ Finset.Iic s, (ℓ ∘ ⇑(strandPerm w)⁻¹) j) (g s) =
      pairing (fun x y => β x y) w ℓ + ∑ s, β (∑ j ∈ Finset.Iic s, ℓ j) (g s) := by
  induction w generalizing ℓ with
  | nil => simp [pairing_nil]
  | cons a w ih =>
    have e1 : (platWord (a :: w).reverse).reverse =
        (⟨2 * a.1.val + 1, by have := a.1.isLt; omega⟩, false) ::
          (⟨2 * a.1.val, by have := a.1.isLt; omega⟩, a.2) ::
          (⟨2 * a.1.val + 1, by have := a.1.isLt; omega⟩, true) ::
          (platWord w.reverse).reverse := by
      simp [platWord, platLetter]
    have e2 : ((placeLabel ℓ g ∘ BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩) ∘
        BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val, by omega⟩) ∘
          BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩ =
        placeLabel (ℓ ∘ BraidGroup.adjSwap n a.1) g := by
      funext e
      have h0 : (BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩
          (BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val, by omega⟩
            (BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩ e))) =
          strandPerm (platLetter a) e := by
        simp [platLetter, strandPerm_cons, Equiv.Perm.mul_apply]
      simp only [Function.comp_apply, h0, placeLabel]
      rcases Nat.mod_two_eq_zero_or_one e.val with he | he
      · have h1 := strandPerm_platLetter_even a (slot e) (j := e) (by rw [val_slot]; omega)
        rw [if_pos (by simp [isUp, h1]), if_pos (by simp [isUp, he])]
        exact congrArg ℓ (Fin.ext (by rw [val_slot, h1]; omega))
      · have h1 : ¬ isUp e = true := by simp [isUp, he]
        rw [strandPerm_platLetter_odd a he, if_neg h1, if_neg h1]
    have h := ih (ℓ ∘ BraidGroup.adjSwap n a.1)
    have e3 : (ℓ ∘ BraidGroup.adjSwap n a.1) ∘ ⇑(strandPerm w)⁻¹ =
        ℓ ∘ ⇑(strandPerm (a :: w))⁻¹ := by
      rw [strandPerm_cons, mul_inv_rev]
      rfl
    have e4 : ∑ s, β (∑ j ∈ Finset.Iic s, (ℓ ∘ BraidGroup.adjSwap n a.1) j) (g s) =
        ∑ s, β (∑ j ∈ Finset.Iic s, ℓ j) (g s) +
          (β (ℓ ⟨a.1 + 1, by omega⟩) (g ⟨a.1, by omega⟩) -
            β (ℓ ⟨a.1, by omega⟩) (g ⟨a.1, by omega⟩)) := by
      simp only [Function.comp_apply, sum_Iic_comp_adjSwap ℓ a.1, map_add, AddMonoidHom.add_apply,
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨a.1.val, by omega⟩ (fun s _ hs => by rw [if_neg hs]; simp)
        (fun hs => absurd (Finset.mem_univ _) hs), if_pos rfl]
      simp
    rw [e4, e3] at h
    -- the labels at the three crossings
    have hn := a.1.isLt
    have hp : ∀ m (hm : m < 2 * n) (s : Fin n), m = 2 * s → placeLabel ℓ g ⟨m, hm⟩ = ℓ s := by
      rintro m hm s rfl
      exact (if_pos (isUp_even s)).trans (by rw [show slot ⟨2 * s, hm⟩ = s from slot_even s])
    have hq : ∀ m (hm : m < 2 * n) (s : Fin n), m = 2 * s + 1 → placeLabel ℓ g ⟨m, hm⟩ = g s := by
      rintro m hm s rfl
      exact (if_neg (by simp [isUp])).trans (by rw [show slot ⟨2 * s + 1, hm⟩ = s from slot_odd s])
    rw [e1, pairing_cons, pairing_cons, pairing_cons, pairing_cons, e2]
    have s1 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩ ⟨2 * a.1.val, by omega⟩ =
        ⟨2 * a.1.val, by omega⟩ := Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    have s2 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩
        ⟨2 * a.1.val + 1, by omega⟩ = ⟨2 * a.1.val + 2, by omega⟩ :=
      Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    have s3 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val, by omega⟩
        ⟨2 * a.1.val + 1, by omega⟩ = ⟨2 * a.1.val, by omega⟩ :=
      Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    have s4 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val, by omega⟩
        ⟨2 * a.1.val + 1 + 1, by omega⟩ = ⟨2 * a.1.val + 2, by omega⟩ :=
      Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    have s5 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩
        ⟨2 * a.1.val + 2, by omega⟩ = ⟨2 * a.1.val + 1, by omega⟩ :=
      Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    simp only [Function.comp_apply, s1, s2, s3, s4, s5, hp (2 * a.1) (by omega) ⟨a.1, by omega⟩ rfl,
      hp (2 * a.1 + 2) (by omega) ⟨a.1 + 1, by omega⟩ rfl,
      hq (2 * a.1 + 1) (by omega) ⟨a.1, by omega⟩ rfl, if_true, Bool.false_eq_true, if_false]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    simp only [Function.comp_apply]
    abel

end Kontsevich.Plat
