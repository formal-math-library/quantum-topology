/-
Webs whose rows are stretched.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.Strips
import Canon.Lemmas.FoamCategories.Sl2.Webs.ThinMembranes

/-!
# Stretched webs

The rows of a web can be stretched and moved up and down: the rows that are drawn go up one brick
after the other, and each of these steps is an isomorphism.

* `FoamCat.Sl2.IsStretch`: the row of a web that is drawn at each brick.
* `FoamCat.Sl2.stripIso_of_isStretch`: **stretched webs are isomorphic.**
-/

open GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H : ℤ × ℤ →₀ ℤ} {a b : ℤ}
  {τ τ' W : ℤ × ℤ → ℤ}

/-- The function `τ` names the row of a web that is drawn at each brick in the columns from `a` to
`b`, where the web is stretched and moved up or down so that neighbouring bricks stay neighbours. -/
def IsStretch (a b : ℤ) (τ : ℤ × ℤ → ℤ) : Prop := ∀ i j, a ≤ i → i ≤ b →
  (τ (i, j + 1) = τ (i, j) ∨ τ (i, j + 1) = τ (i, j) + 1) ∧
    (i < b → (τ (i + 1, j) = τ (i, j) ∨ τ (i + 1, j) = τ (i, j) - 1) ∧
      (τ (i + 1, j) = τ (i, j + 1) ∨ τ (i + 1, j) = τ (i, j + 1) - 1))

/-- The higher one of the two rows that a neighbour can show, less the row of the brick. -/
def higherRow : Fin 6 → ℤ := ![0, 0, 0, 1, 1, 1]

/-- A stretch at the neighbours of a brick. -/
theorem isStretch_iff : IsStretch a b τ ↔ ∀ q k, (a ≤ q.1 ∧ q.1 ≤ b) →
    (a ≤ (hexNeighbour q k).1 ∧ (hexNeighbour q k).1 ≤ b) →
      τ (hexNeighbour q k) = τ q + higherRow k ∨ τ (hexNeighbour q k) = τ q + higherRow k - 1 := by
  constructor
  · rintro h ⟨i, j⟩ k hq hk
    have h₀ := h i (j - 1)
    have h₁ := h i j
    have h₂ := h (i - 1) j
    simp only [sub_add_cancel] at h₀ h₂
    fin_cases k <;> simp [hexNeighbour, higherRow] at hq hk ⊢ <;> omega
  · intro h i j hi hi'
    have h₁ := h (i, j) 3
    have h₂ := h (i, j) 2
    have h₃ := h (i, j + 1) 1
    simp [hexNeighbour, higherRow] at h₁ h₂ h₃
    omega

/-- A brick is the opposite neighbour of each neighbour. -/
theorem hexNeighbour_add_three (q : ℤ × ℤ) (k : Fin 6) :
    hexNeighbour (hexNeighbour q k) (k + 3) = q := by
  obtain ⟨i, j⟩ := q
  fin_cases k <;> simp [hexNeighbour, show (3 : Fin 6) + 3 = 0 by decide,
    show (4 : Fin 6) + 3 = 1 by decide, show (5 : Fin 6) + 3 = 2 by decide,
    show (1 : Fin 6) + 3 = 4 by decide, show (2 : Fin 6) + 3 = 5 by decide]

/-- If a neighbour shows the higher row, the brick shows the lower one to it. -/
theorem higherRow_add_three : ∀ k, higherRow (k + 3) = 1 - higherRow k := by decide

/-- The heights of a web change by at most `2` between neighbours. -/
theorem isPlaneWeb_iff : IsPlaneWeb W ↔ ∀ q k, (W (hexNeighbour q k) - W q).natAbs ≤ 2 := by
  constructor
  · intro h q k
    have := h (hexSide q k)
    rcases (hexSide_hexLeg_bricks q k).1 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at this <;> omega
  · intro h s
    obtain ⟨k, hk⟩ := exists_hexSide (p := leftBrick s) (.inl rfl)
    have := h (leftBrick s) k
    have hs := (hexSide_hexLeg_bricks (leftBrick s) k).1
    rw [hk] at hs
    rcases hs with ⟨e, e'⟩ | ⟨e, e'⟩
    · rwa [e']
    · exact absurd e'.symm (leftBrick_ne_rightBrick s)

/-- A row of a stretch can go up at a brick if all neighbours show the higher row. -/
theorem IsStretch.raise (hτ : IsStretch a b τ) {q : ℤ × ℤ}
    (h : ∀ k, (a ≤ (hexNeighbour q k).1 ∧ (hexNeighbour q k).1 ≤ b) →
      τ (hexNeighbour q k) = τ q + higherRow k) :
    IsStretch a b (Function.update τ q (τ q + 1)) := by
  rw [isStretch_iff] at hτ ⊢
  intro r k hr hk
  by_cases hrq : r = q
  · subst hrq
    rw [Function.update_self, Function.update_of_ne (hexNeighbour_ne r k), h k hk]
    omega
  · by_cases hkq : hexNeighbour r k = q
    · have h := h (k + 3)
      rw [← hkq, hexNeighbour_add_three, higherRow_add_three] at h
      rw [Function.update_of_ne hrq, ← hkq, Function.update_self, h hr]
      omega
    · rw [Function.update_of_ne hrq, Function.update_of_ne hkq]
      exact hτ r k hr hk

/-- A stretched web is a web, if the columns outside the stretched ones are constant. -/
theorem IsPlaneWeb.stretch (hW : IsPlaneWeb W)
    (hc : ∀ i j j', (i < a ∨ b < i) → W (i, j) = W (i, j')) (hτ : IsStretch a b τ) :
    IsPlaneWeb fun q => W (q.1, τ q) := by
  rw [isStretch_iff] at hτ
  rw [isPlaneWeb_iff] at hW ⊢
  intro q k
  obtain ⟨t, r, ht, hr, h⟩ : ∃ t r, W (q.1, τ q) = W (q.1, t) ∧
      W ((hexNeighbour q k).1, τ (hexNeighbour q k)) = W ((hexNeighbour q k).1, r) ∧
        (r = t + higherRow k ∨ r = t + higherRow k - 1) := by
    by_cases hk : a ≤ (hexNeighbour q k).1 ∧ (hexNeighbour q k).1 ≤ b
    · by_cases hq : a ≤ q.1 ∧ q.1 ≤ b
      · exact ⟨_, _, rfl, rfl, hτ q k hq hk⟩
      · exact ⟨τ (hexNeighbour q k) - higherRow k, _, hc _ _ _ (by omega), rfl, by omega⟩
    · exact ⟨_, τ q + higherRow k, rfl, hc _ _ _ (by omega), .inl rfl⟩
  simp only [ht, hr]
  have h₀ := hW (q.1, t) 0
  have h₁ := hW (q.1, t) 1
  have h₂ := hW (q.1, t) 2
  have h₃ := hW (q.1, t) 3
  have h₄ := hW (q.1, t) 4
  have h₅ := hW (q.1, t) 5
  fin_cases k <;> rcases h with rfl | rfl <;>
    simp [hexNeighbour, higherRow] at h₀ h₁ h₂ h₃ h₄ h₅ ⊢ <;> assumption

/-- Two lines labelled `1` reach a brick between two that differ by an odd number, if the two
neighbours on each side have the same height. -/
theorem thinDegree_eq_zero_of_odd {q : ℤ × ℤ} {x y l r : ℤ}
    (h : ∀ k, H (hexNeighbour q k) = ![x, r, r, y, l, l] k) (hodd : Odd (y - x)) :
    thinDegree H q = 0 := by
  have key : ∀ x y l r : Bool, x ≠ y → (Finset.univ.filter fun k : Fin 6 =>
      ![x, r, r, y, l, l] k ≠ ![x, r, r, y, l, l] (k - 1)).card = 2 := by decide
  have hP : ∀ k, decide (Odd (H (hexNeighbour q k))) = ![decide (Odd x), decide (Odd r),
      decide (Odd r), decide (Odd y), decide (Odd l), decide (Odd l)] k := fun k => by
    rw [h]
    fin_cases k <;> rfl
  rw [thinDegree, card_odd_eq]
  simp only [hP]
  rw [key]
  · rfl
  · rw [Ne, decide_eq_decide, Int.odd_iff, Int.odd_iff]
    rw [Int.odd_iff] at hodd
    omega

/-- **A row of a stretched web goes up at one brick.** -/
theorem stripIso_raise (hφ : φ (X 0) ≠ φ (X 1)) (hW : IsPlaneWeb W)
    (hc : ∀ i j j', (i < a ∨ b < i) → W (i, j) = W (i, j')) (hτ : IsStretch a b τ) {q : ℤ × ℤ}
    (h : ∀ k, (a ≤ (hexNeighbour q k).1 ∧ (hexNeighbour q k).1 ≤ b) →
      τ (hexNeighbour q k) = τ q + higherRow k) :
    StripIso φ (fun r => W (r.1, τ r)) fun r => W (r.1, Function.update τ q (τ q + 1) r) := by
  have hV' := hW.stretch hc (hτ.raise h)
  have hoff : ∀ r ≠ q, Function.update τ q (τ q + 1) r = τ r := fun r hr => by
    rw [Function.update_of_ne hr]
  have hbox : q ∈ box (max q.1.natAbs q.2.natAbs) := by
    rw [mem_box]
    omega
  refine ⟨max q.1.natAbs q.2.natAbs, fun r hr => ?_, fun H H' c hb hH hH' => ?_⟩
  · simp only [hoff r (by rintro rfl; exact hr hbox)]
  have hb' := hV'.isBounded (fun r hr => by simp only [hoff r (by rintro rfl; exact hr hbox)])
    hb hH hH'
  beta_reduce at hH hH'
  have hnbr : ∀ k, hexNeighbour q k ∈ box (max q.1.natAbs q.2.natAbs + 1) := fun k => by
    rw [mem_box] at hbox ⊢
    fin_cases k <;> simp [hexNeighbour] at hbox ⊢ <;> omega
  have hring : ∀ k, H (hexNeighbour q k) = c + W ((hexNeighbour q k).1, τ q + higherRow k) :=
    fun k => by
      rw [hH _ (hnbr k)]
      by_cases hk : a ≤ (hexNeighbour q k).1 ∧ (hexNeighbour q k).1 ≤ b
      · rw [h k hk]
      · rw [hc _ _ (τ q + higherRow k) (by omega)]
  have hq : H' q = H q + (W (q.1, τ q + 1) - W (q.1, τ q)) := by
    rw [hH', Function.update_self]
  have hother : ∀ r ≠ q, H' r = H r := fun r hr => by
    rw [hH', hoff r hr, sub_self, add_zero]
  have hd := isPlaneWeb_iff.1 hW (q.1, τ q) 3
  simp only [hexNeighbour, Matrix.cons_val] at hd
  have hsingle : ∀ x, W (q.1, τ q + 1) - W (q.1, τ q) = x → H' = H + single q x := fun x hx => by
    ext r
    rcases eq_or_ne r q with rfl | hr
    · simp [hq, hx]
    · simp [hother r hr, hr]
  rcases Int.even_or_odd (W (q.1, τ q + 1) - W (q.1, τ q)) with he | ho
  · refine webIso_of_modEq hφ hb hb' (fun r => ?_) fun r hr => hother r ?_
    · rcases eq_or_ne r q with rfl | hr
      · rwa [hq, add_sub_cancel_left, ← even_iff_two_dvd]
      · simp [hother r hr]
    · rintro rfl
      exact hr hbox
  · have hthin : thinDegree H q = 0 := thinDegree_eq_zero_of_odd (x := c + W (q.1, τ q))
      (y := c + W (q.1, τ q + 1)) (l := c + W (q.1 - 1, τ q + 1)) (r := c + W (q.1 + 1, τ q))
        (fun k => by
          rw [hring]
          fin_cases k <;> simp [hexNeighbour, higherRow]) (by simpa using ho)
    obtain hx | hx : W (q.1, τ q + 1) - W (q.1, τ q) = 1 ∨
        W (q.1, τ q + 1) - W (q.1, τ q) = -1 := by
      rw [Int.odd_iff] at ho
      omega
    · obtain rfl := hsingle 1 hx
      exact webIso_thin hφ hbox hb hb' hthin
    · have hH := hsingle (-1) hx
      obtain rfl : H = H' + single q 1 := by simp [hH, add_assoc]
      exact (webIso_thin hφ hbox hb' hb (by rwa [thinDegree_add_single] at hthin)).symm

/-- Below another stretch, a row can go up at a brick. -/
theorem IsStretch.exists_raise (hτ : IsStretch a b τ) (hτ' : IsStretch a b τ')
    {S : Finset (ℤ × ℤ)} (hS : ∀ q ∉ S, (a ≤ q.1 ∧ q.1 ≤ b) → τ q = τ' q)
    (h : ∃ q : ℤ × ℤ, (a ≤ q.1 ∧ q.1 ≤ b) ∧ τ q < τ' q) :
    ∃ q : ℤ × ℤ, (a ≤ q.1 ∧ q.1 ≤ b) ∧ τ q < τ' q ∧
      ∀ k, (a ≤ (hexNeighbour q k).1 ∧ (hexNeighbour q k).1 ≤ b) →
        τ (hexNeighbour q k) = τ q + higherRow k := by
  rw [isStretch_iff] at hτ hτ'
  have hmem : ∀ {q : ℤ × ℤ}, (a ≤ q.1 ∧ q.1 ≤ b) → τ q < τ' q →
      q ∈ S.filter fun q => (a ≤ q.1 ∧ q.1 ≤ b) ∧ τ q < τ' q := fun {q} hq hlt => by
    refine Finset.mem_filter.2 ⟨?_, hq, hlt⟩
    by_contra hqS
    exact hlt.ne (hS q hqS hq)
  obtain ⟨q₀, hq₀, hlt₀⟩ := h
  obtain ⟨q, hq, hmin⟩ := (S.filter fun q => (a ≤ q.1 ∧ q.1 ≤ b) ∧ τ q < τ' q).exists_min_image
    (fun q => toLex (τ q, 2 * q.1 - q.2)) ⟨q₀, hmem hq₀ hlt₀⟩
  obtain ⟨-, hq, hlt⟩ := Finset.mem_filter.1 hq
  refine ⟨q, hq, hlt, fun k hk => (hτ q k hq hk).resolve_right fun h => ?_⟩
  have h' := hτ' q k hq hk
  have hle := hmin _ (hmem hk (by omega))
  rw [Prod.Lex.toLex_le_toLex] at hle
  revert h hle
  fin_cases k <;> simp [hexNeighbour, higherRow] <;> omega

/-- Stretched webs, the rows of the second one not below those of the first. -/
theorem stripIso_of_le (hφ : φ (X 0) ≠ φ (X 1)) (hW : IsPlaneWeb W)
    (hc : ∀ i j j', (i < a ∨ b < i) → W (i, j) = W (i, j')) (hτ : IsStretch a b τ)
    (hτ' : IsStretch a b τ') {S : Finset (ℤ × ℤ)}
    (hS : ∀ q ∉ S, (a ≤ q.1 ∧ q.1 ≤ b) → τ q = τ' q)
    (hle : ∀ q : ℤ × ℤ, (a ≤ q.1 ∧ q.1 ≤ b) → τ q ≤ τ' q) :
    StripIso φ (fun r => W (r.1, τ r)) fun r => W (r.1, τ' r) := by
  induction hn : ∑ q ∈ S, (τ' q - τ q).toNat using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    by_cases h : ∃ q : ℤ × ℤ, (a ≤ q.1 ∧ q.1 ≤ b) ∧ τ q < τ' q
    · obtain ⟨q, hq, hlt, hk⟩ := hτ.exists_raise hτ' hS h
      have hqS : q ∈ S := by
        by_contra hqS
        exact hlt.ne (hS q hqS hq)
      have hval : ∀ r, Function.update τ q (τ q + 1) r = τ r + if r = q then 1 else 0 := fun r => by
        rw [Function.update_apply]
        split_ifs with h
        · rw [h]
        · rw [add_zero]
      refine (stripIso_raise hφ hW hc hτ hk).trans (hW.stretch hc (hτ.raise hk))
        (ih _ ?_ (hτ.raise hk) (fun r hr hr' => ?_) (fun r hr => ?_) rfl)
      · rw [← hn]
        refine Finset.sum_lt_sum (fun r _ => ?_) ⟨q, hqS, ?_⟩
        · rw [hval]
          split_ifs <;> omega
        · rw [hval, if_pos rfl]
          omega
      · rw [hval, if_neg (by rintro rfl; exact hr hqS), add_zero, hS r hr hr']
      · rw [hval]
        split_ifs with h
        · subst h
          omega
        · simpa using hle r hr
    · have : (fun r : ℤ × ℤ => W (r.1, τ r)) = fun r => W (r.1, τ' r) := funext fun r => by
        by_cases hr : a ≤ r.1 ∧ r.1 ≤ b
        · rw [le_antisymm (hle r hr) (not_lt.1 fun h' => h ⟨r, hr, h'⟩)]
        · exact hc _ _ _ (by omega)
      rw [this]
      exact StripIso.refl _

/-- **Stretched webs are isomorphic**: webs that show the same web with different rows, if the rows
differ at finitely many bricks and the columns outside the stretched ones are constant. -/
theorem stripIso_of_isStretch (hφ : φ (X 0) ≠ φ (X 1)) (hW : IsPlaneWeb W)
    (hc : ∀ i j j', (i < a ∨ b < i) → W (i, j) = W (i, j')) (hτ : IsStretch a b τ)
    (hτ' : IsStretch a b τ') (hS : {q : ℤ × ℤ | (a ≤ q.1 ∧ q.1 ≤ b) ∧ τ q ≠ τ' q}.Finite) :
    StripIso φ (fun r => W (r.1, τ r)) fun r => W (r.1, τ' r) := by
  have hmax : IsStretch a b fun q => max (τ q) (τ' q) := by
    rw [isStretch_iff] at hτ hτ' ⊢
    intro q k hq hk
    have h := hτ q k hq hk
    have h' := hτ' q k hq hk
    omega
  have hmem : ∀ q ∉ hS.toFinset, (a ≤ q.1 ∧ q.1 ≤ b) → τ q = τ' q := fun q hq hq' => by
    by_contra hne
    exact hq (hS.mem_toFinset.2 ⟨hq', hne⟩)
  refine (stripIso_of_le hφ hW hc hτ hmax (S := hS.toFinset) (fun q hq hq' => ?_) fun q _ =>
    le_max_left _ _).trans (hW.stretch hc hmax) (StripIso.symm (hW.stretch hc hτ')
      (stripIso_of_le hφ hW hc hτ' hmax (S := hS.toFinset) (fun q hq hq' => ?_) fun q _ =>
        le_max_right _ _))
  · rw [hmem q hq hq', max_self]
  · rw [hmem q hq hq', max_self]

end FoamCat.Sl2
