/-
Membranes labelled `1` that two lines labelled `1` reach.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.Lifts

/-!
# Thin membranes

A membrane labelled `1` at a brick that two lines labelled `1` reach is an isotopy: it moves one
pigment of each family, which the lines tell.  So it is an isomorphism.

* `FoamCat.Sl2.webIso_thin`: **a membrane that two lines labelled `1` reach is an isomorphism.**
-/

open GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {R : Set (ℤ × ℤ)}
  {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- A number that changes round a ring of six places twice, each time by one, does not take two
values with another one between them. -/
theorem ring_signs : ∀ y : Fin 6 → Fin 3,
    (∀ k, (y k : ℕ) ≤ y (k - 1) + 1 ∧ (y (k - 1) : ℕ) ≤ y k + 1) →
      (Finset.univ.filter fun k => y (k - 1) ≠ y k).card = 2 → ∀ k l, y k = 0 → y l ≠ 2 := by
  decide +kernel

/-- A membrane labelled `1` that two lines labelled `1` reach moves one pigment of a family, which
the lines tell. -/
theorem existsUnique_thin {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hb : IsBounded 2 H')
    (hH' : H' = H + single p ε) (h2 : (Finset.univ.filter fun k : Fin 6 =>
      Odd (H (hexNeighbour p k) - H (hexNeighbour p (k - 1)))).card = 2) (b : HeightFamily H 2) :
    ∃! a : HeightFamily H' 2,
      ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0) := by
  classical
  subst hH'
  obtain ⟨G, hG, h₁, h₃⟩ := b.2.exists_ring p
  have hH : ∀ q, H q = b.1 0 q + b.1 1 q := fun q => by
    simpa [Fin.sum_univ_two] using (DFunLike.congr_fun b.2.1 q).symm
  have hD : ∀ k, (ε - (G 0 k + G 1 k)).natAbs ≤ 2 := fun k => by
    have := hb (hexSide p k)
    rw [natAbs_jump_hexSide, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (hexNeighbour_ne p k), hH, hH, hG, hG] at this
    omega
  have hQ : ∀ q : Fin 2, IsHeightFamily (H + single p ε) (raise b.1 p (Pi.single q ε)) ↔
      ∀ k, G 0 k - G 1 k ≠ if q = 0 then -ε else ε := fun q => by
    rw [isHeightFamily_raise_iff b.2 (by simp)]
    refine forall_congr' fun k => ?_
    have h₁ := h₁ k
    have hD := hD k
    unfold IsJump at h₁
    rw [Fin.forall_fin_two, hH, hH, hG, hG]
    have hs : (b.1 0 p + b.1 1 p + ε - (G 0 k + b.1 0 p + (G 1 k + b.1 1 p))) =
      ε - (G 0 k + G 1 k) := by ring
    rw [hs]
    have hsign := Int.sign_trichotomy (ε - (G 0 k + G 1 k))
    rw [Int.sign_eq_one_iff_pos, Int.sign_eq_zero_iff_zero, Int.sign_eq_neg_one_iff_neg] at hsign
    rcases hsign with h | h | h
    · rw [Int.sign_eq_one_of_pos h]
      fin_cases q <;> simp <;> omega
    · rw [h, Int.sign_zero]
      fin_cases q <;> simp <;> omega
    · rw [Int.sign_eq_neg_one_of_neg h]
      fin_cases q <;> simp <;> omega
  have hz : ∀ k, ∃ z : Fin 3, (z : ℤ) = G 0 k - G 1 k + 1 := fun k => by
    have := h₁ k
    unfold IsJump at this
    exact ⟨⟨(G 0 k - G 1 k + 1).toNat, by omega⟩, by simp; omega⟩
  choose z hz using hz
  have h2' : (Finset.univ.filter fun k => z (k - 1) ≠ z k).card = 2 := by
    refine (congrArg _ (Finset.filter_congr fun k _ => ?_)).trans h2
    have := h₃ k
    unfold IsJump at this
    have h := hz k
    have h' := hz (k - 1)
    rw [hH, hH, hG, hG, hG, hG, Int.odd_iff, Ne, Fin.ext_iff]
    omega
  have hsigns := ring_signs z (fun k => by
    have := h₃ k
    unfold IsJump at this
    have h := hz k
    have h' := hz (k - 1)
    omega) h2'
  have hiff : (∀ k, G 0 k - G 1 k ≠ -ε) ↔ ¬ ∀ k, G 0 k - G 1 k ≠ ε := by
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (h2'.symm ▸ two_pos)
    have hk := (Finset.mem_filter.1 hk).2
    constructor
    · intro h h'
      have h₁ := hz k
      have h₂ := hz (k - 1)
      have := h k
      have := h' k
      have := h (k - 1)
      have := h' (k - 1)
      omega
    · intro h l hl
      push Not at h
      obtain ⟨k, hk⟩ := h
      have h₁ := hz k
      have h₂ := hz l
      have h₃ := hsigns k l
      have h₄ := hsigns l k
      omega
  rw [Fintype.existsUnique_iff_card_one, Finset.card_filter, sum_raise_single b.2 hε fun _ => 1,
    Fin.sum_univ_two, if_congr (hQ 0) rfl rfl, if_congr (hQ 1) rfl rfl]
  simp only [if_true, one_ne_zero, if_false, hiff]
  by_cases h : ∀ k, G 0 k - G 1 k ≠ ε <;> simp [h]

/-- The lines labelled `1` that reach a brick do not depend on its height. -/
theorem thinDegree_add_single (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (ε : ℤ) :
    thinDegree (H + single p ε) p = thinDegree H p := by
  simp [thinDegree, Finsupp.single_eq_of_ne (hexNeighbour_ne p _)]

/-- The lines labelled `1` that reach a brick are where the parity of the heights round it
changes. -/
theorem card_odd_eq (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) : (Finset.univ.filter fun k : Fin 6 =>
    Odd (H (hexNeighbour p k) - H (hexNeighbour p (k - 1)))).card =
      (Finset.univ.filter fun k : Fin 6 => decide (Odd (H (hexNeighbour p k))) ≠
        decide (Odd (H (hexNeighbour p (k - 1))))).card := by
  refine congrArg _ (Finset.filter_congr fun k _ => ?_)
  rw [Ne, decide_eq_decide, Int.odd_iff, Int.odd_iff, Int.odd_iff]
  omega

/-- An even number of lines labelled `1` reaches a brick. -/
theorem card_odd_eq_two (hd : thinDegree H p = 0) : (Finset.univ.filter fun k : Fin 6 =>
    Odd (H (hexNeighbour p k) - H (hexNeighbour p (k - 1)))).card = 2 := by
  have h : ∀ P : Fin 6 → Bool, (Finset.univ.filter fun k => P k ≠ P (k - 1)).card % 2 = 0 := by
    decide
  have h := h fun k => decide (Odd (H (hexNeighbour p k)))
  rw [← card_odd_eq] at h
  unfold thinDegree at hd
  omega

/-- **A membrane that two lines labelled `1` reach** is an isomorphism. -/
theorem webIso_thin (hφ : φ (X 0) ≠ φ (X 1)) (hp : p ∈ R) (hb : IsBounded 2 H)
    (hb' : IsBounded 2 (H + single p 1)) (hd : thinDegree H p = 0) :
    WebIso φ R H (H + single p 1) := by
  have hback : H = H + single p 1 + single p (-1) := by simp [add_assoc]
  have hd' := (thinDegree_add_single H p 1).trans hd
  have F := existsUnique_thin (Or.inl rfl) hb' rfl (card_odd_eq_two hd)
  have G := existsUnique_thin (Or.inr rfl) hb hback (card_odd_eq_two hd')
  simp only [step_symm_iff] at G
  choose f hf hf' using F
  choose g hg hg' using G
  refine webIso_of_equiv hφ (Or.inr ⟨rfl, card_odd_eq_two hd⟩) ?_ ?_ ⟨f, g, fun b =>
    (hg' (f b) b (hf b)).symm, fun a => (hf' (g a) a (hg a)).symm⟩ fun b a =>
      ⟨fun h => h ▸ hf b, hf' b a⟩
  · simpa [hd] using (IsMovie.one.thin hp (Or.inl rfl) rfl).mem_movieHom (φ := φ) (H₀ := H)
  · simpa [hd'] using (IsMovie.one.thin hp (Or.inr rfl) hback).mem_movieHom (φ := φ)

end FoamCat.Sl2
