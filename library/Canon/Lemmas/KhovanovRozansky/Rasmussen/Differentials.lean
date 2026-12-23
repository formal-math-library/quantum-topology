import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulIdentities
import Canon.Lemmas.KhovanovRozansky.Rasmussen.InnerRegular
import Canon.Lemmas.KhovanovRozansky.Potential

/-!
# The three differentials of Rasmussen's cube of resolutions

For a braid word `w` and values `x` of the marks in a commutative ring, the differentials `d₊`
(contraction with the second entries of the Koszul pairs), `d₋` (exterior multiplication by the
first entries) and `d_v` (the maps between the resolutions) of the cube of resolutions of the
closed braid.

## Main results

* `KhovanovRozansky.Rasmussen.sum_rowPair`: the Koszul pairs of a resolution multiply to the
  potential of a closed diagram, which is zero.
* `KhovanovRozansky.Rasmussen.dPlus_comp_dPlus`, `dMinus_comp_dMinus`, `dVert_comp_dVert`: the
  three differentials square to zero.
* `KhovanovRozansky.Rasmussen.dPlus_comp_dMinus_add`, `dVert_comp_dPlus_add`,
  `dVert_comp_dMinus_add`: they anticommute in pairs.
-/

namespace KhovanovRozansky
namespace Rasmussen

/-! ### The Koszul pairs and the potentials -/

section Potential

variable {A : Type*} [CommRing A]

/-- The Koszul pair of an arc from `y` to `x` multiplies to `xⁿ⁺¹ - yⁿ⁺¹`. -/
theorem arcRow_fst_mul_snd (n : ℕ) (x y : A) :
    (arcRow n x y).1 * (arcRow n x y).2 = x ^ (n + 1) - y ^ (n + 1) :=
  arcPoly_mul_sub n x y

/-- The two Koszul pairs of a crossing, in either resolution, multiply to the potential
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` of the crossing. -/
theorem firstRow_add_secondRow (n : ℕ) (e : Bool) (x₁ x₂ x₃ x₄ : A) :
    (firstRow n x₁ x₂ x₃ x₄).1 * (firstRow n x₁ x₂ x₃ x₄).2 +
        (secondRow n e x₁ x₂ x₃ x₄).1 * (secondRow n e x₁ x₂ x₃ x₄).2 =
      x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1) := by
  have h := wideEdge_potential n x₁ x₂ x₃ x₄
  cases e
  · simp only [firstRow, secondRow, Bool.false_eq_true, if_false]
    linear_combination h
  · simp only [firstRow, secondRow, if_true]
    linear_combination h

end Potential

/-! ### The potential of a closed braid vanishes: `d₊² = 0`, `d₋² = 0`, `d₊ d₋ + d₋ d₊ = 0` -/

section PotentialSum

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) {A : Type*} [CommRing A]
  (x : Mark w → A)

/-- Two families indexed by a finite type have the same sum as soon as they agree away from two
different indices and their values at these two indices have the same sum. -/
theorem sum_eq_sum_of_pair {α : Type*} [Fintype α] [DecidableEq α] {f g : α → A} {l r : α}
    (hlr : l ≠ r) (h : ∀ s, s ≠ l → s ≠ r → f s = g s) (h2 : f l + f r = g l + g r) :
    ∑ s, f s = ∑ s, g s := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ l),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ l),
    ← Finset.add_sum_erase (Finset.univ.erase l) f
      (Finset.mem_erase.2 ⟨hlr.symm, Finset.mem_univ r⟩),
    ← Finset.add_sum_erase (Finset.univ.erase l) g
      (Finset.mem_erase.2 ⟨hlr.symm, Finset.mem_univ r⟩), ← add_assoc, ← add_assoc, h2]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hs
  exact h s hs.2.1 hs.1

/-- At level `0` the Koszul pair is that of the closing arc, which runs from the mark at the
last level to the mark at level `0`. -/
theorem rowPair_zero (ε : Fin w.length → Bool) (s : Fin m) :
    rowPair n w x ε (toLex (0, s)) =
      arcRow n (x (toLex (0, s))) (x (toLex (Fin.last w.length, s))) :=
  rfl

/-- Below the `j`-th letter the Koszul pair is the first pair of the crossing at its left
position, the second pair at its right position, and the pair of an arc elsewhere. -/
theorem rowPair_succ (ε : Fin w.length → Bool) (j : Fin w.length) (s : Fin m) :
    rowPair n w x ε (toLex (j.succ, s)) =
      if s = leftPos (w.get j).1 then
        firstRow n (x (below w j (leftPos (w.get j).1))) (x (below w j (rightPos (w.get j).1)))
          (x (above w j (rightPos (w.get j).1))) (x (above w j (leftPos (w.get j).1)))
      else if s = rightPos (w.get j).1 then
        secondRow n (ε j) (x (below w j (leftPos (w.get j).1)))
          (x (below w j (rightPos (w.get j).1))) (x (above w j (rightPos (w.get j).1)))
          (x (above w j (leftPos (w.get j).1)))
      else arcRow n (x (below w j s)) (x (above w j s)) :=
  rfl

/-- The Koszul pairs of the pieces that end just below the `j`-th letter multiply to the sum
over the positions of the potential at the mark below minus the potential at the mark above. -/
theorem sum_rowPair_succ (ε : Fin w.length → Bool) (j : Fin w.length) :
    ∑ s : Fin m, (rowPair n w x ε (toLex (j.succ, s))).1 *
        (rowPair n w x ε (toLex (j.succ, s))).2 =
      ∑ s : Fin m, x (toLex (j.succ, s)) ^ (n + 1) -
        ∑ s : Fin m, x (toLex (j.castSucc, s)) ^ (n + 1) := by
  rw [← Finset.sum_sub_distrib]
  refine sum_eq_sum_of_pair (leftPos_ne_rightPos (w.get j).1) (fun s hl hr => ?_) ?_
  · rw [rowPair_succ, if_neg hl, if_neg hr]
    exact arcRow_fst_mul_snd n _ _
  · rw [rowPair_succ, rowPair_succ, if_pos rfl, if_neg (leftPos_ne_rightPos (w.get j).1).symm,
      if_pos rfl, firstRow_add_secondRow]
    simp only [below, above]
    ring

/-- **The potential of a closed braid vanishes**: in every resolution, the products of the two
entries of the Koszul pairs of all the pieces of the closed braid add up to zero, because every
mark is the end of one piece and the beginning of one piece. -/
theorem sum_rowPair (ε : Fin w.length → Bool) :
    ∑ r : Mark w, (rowPair n w x ε r).1 * (rowPair n w x ε r).2 = 0 := by
  have h1 : ∑ r : Mark w, (rowPair n w x ε r).1 * (rowPair n w x ε r).2 =
      ∑ k : Fin (w.length + 1), ∑ s : Fin m,
        (rowPair n w x ε (toLex (k, s))).1 * (rowPair n w x ε (toLex (k, s))).2 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ofLex _ _ fun r => rfl
  have h0 : ∑ s : Fin m, (rowPair n w x ε (toLex (0, s))).1 *
      (rowPair n w x ε (toLex (0, s))).2 =
      ∑ s : Fin m, x (toLex (0, s)) ^ (n + 1) -
        ∑ s : Fin m, x (toLex (Fin.last w.length, s)) ^ (n + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => arcRow_fst_mul_snd n _ _
  have e1 := Fin.sum_univ_succ fun k : Fin (w.length + 1) =>
    ∑ s : Fin m, x (toLex (k, s)) ^ (n + 1)
  have e2 := Fin.sum_univ_castSucc fun k : Fin (w.length + 1) =>
    ∑ s : Fin m, x (toLex (k, s)) ^ (n + 1)
  rw [h1, Fin.sum_univ_succ, h0, Finset.sum_congr rfl fun j _ => sum_rowPair_succ n w x ε j,
    Finset.sum_sub_distrib]
  linear_combination e2 - e1

/-- The differential `d₊` of the cube of resolutions squares to zero. -/
theorem dPlus_comp_dPlus : dPlus n w x ∘ₗ dPlus n w x = 0 :=
  LinearMap.ext fun z => funext fun ε =>
    LinearMap.congr_fun (contract_comp_contract fun r => (rowPair n w x ε r).2) (z ε)

/-- The differential `d₋` of the cube of resolutions squares to zero. -/
theorem dMinus_comp_dMinus : dMinus n w x ∘ₗ dMinus n w x = 0 :=
  LinearMap.ext fun z => funext fun ε =>
    LinearMap.congr_fun (wedge_comp_wedge fun r => (rowPair n w x ε r).1) (z ε)

/-- The differentials `d₊` and `d₋` of the cube of resolutions anticommute: in every resolution
their anticommutator is the multiplication by the potential of the closed braid, which
vanishes. -/
theorem dPlus_comp_dMinus_add :
    dPlus n w x ∘ₗ dMinus n w x + dMinus n w x ∘ₗ dPlus n w x = 0 :=
  LinearMap.ext fun z => funext fun ε => by
    have h := LinearMap.congr_fun (contract_comp_wedge_add (fun r => (rowPair n w x ε r).1)
      fun r => (rowPair n w x ε r).2) (z ε)
    rw [sum_rowPair, zero_smul] at h
    exact h

end PotentialSum

/-! ### The maps between resolutions: `d_v² = 0` and `d_v` anticommutes with `d₊` and `d₋` -/

section Vertical

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) {A : Type*} [CommRing A]
  (x : Mark w → A)

/-- The number of wide edges of the resolution `ε` at the crossings before `j`. -/
def wideBefore (ε : Fin w.length → Bool) (j : Fin w.length) : ℕ :=
  (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card

/-- The factor of the map between the two resolutions of the crossing `j` at the set `I`. -/
def vertFactor (j : Fin w.length) (I : Finset (Mark w)) : A :=
  if decide (secondMark w j ∈ I) = (w.get j).2 then chiFactor w x j else 1

/-- The coefficients of the vertical differential. -/
theorem dVert_apply (z : CubeSpace w A) (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    dVert w x z ε I = ∑ j : Fin w.length,
      if ε j = !(w.get j).2 then
        (-1) ^ (I.card + wideBefore w ε j) * vertFactor w x j I *
          z (Function.update ε j (w.get j).2) I
      else 0 := by
  simp only [dVert, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ε j = !(w.get j).2
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

/-- A double sum of terms that vanish on the diagonal and are antisymmetric off it is zero. -/
theorem sum_sum_eq_zero_of_antisymm {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ι → A)
    (h₀ : ∀ j, T j j = 0) (h : ∀ j k, j ≠ k → T j k + T k j = 0) :
    ∑ j, ∑ k, T j k = 0 := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ) (f := T)]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun p _ => Prod.swap_swap p)
  · rintro ⟨j, k⟩ -
    by_cases hjk : j = k
    · subst hjk
      simp [h₀]
    · exact h j k hjk
  · rintro ⟨j, k⟩ - hne hfix
    apply hne
    have hjk : k = j := congrArg Prod.fst hfix
    subst hjk
    exact h₀ k

variable {w} in
/-- Changing a resolution at a later crossing does not change the number of wide edges before
`j`. -/
theorem wideBefore_update_of_lt {ε : Fin w.length → Bool} {j k : Fin w.length} (hjk : j < k)
    (b : Bool) : wideBefore w (Function.update ε k b) j = wideBefore w ε j := by
  unfold wideBefore
  congr 1
  refine Finset.filter_congr fun l _ => ?_
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, by rwa [Function.update_of_ne (hl.trans hjk).ne] at h⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, by rwa [Function.update_of_ne (hl.trans hjk).ne]⟩

variable {w} in
/-- Changing the resolution of an earlier crossing `j` changes the parity of the number of wide
edges before `k`. -/
theorem neg_one_pow_wideBefore_update {ε : Fin w.length → Bool} {j k : Fin w.length}
    (hjk : j < k) (b : Bool) (hj : ε j = !b) :
    (-1 : A) ^ wideBefore w (Function.update ε j b) k = -(-1) ^ wideBefore w ε k := by
  unfold wideBefore
  cases b with
  | true =>
    have hset : (Finset.univ.filter fun l : Fin w.length =>
        l < k ∧ Function.update ε j true l = true) =
        insert j (Finset.univ.filter fun l : Fin w.length => l < k ∧ ε l = true) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hl : l = j
      · subst hl
        simp [hjk]
      · simp [hl]
    have hnot : j ∉ Finset.univ.filter fun l : Fin w.length => l < k ∧ ε l = true := by
      simp [hj]
    rw [hset, Finset.card_insert_of_notMem hnot, pow_succ]
    ring
  | false =>
    have hset : (Finset.univ.filter fun l : Fin w.length => l < k ∧ ε l = true) =
        insert j (Finset.univ.filter fun l : Fin w.length =>
          l < k ∧ Function.update ε j false l = true) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hl : l = j
      · subst hl
        simp [hjk, hj]
      · simp [hl]
    have hnot : j ∉ Finset.univ.filter fun l : Fin w.length =>
        l < k ∧ Function.update ε j false l = true := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnot, pow_succ]
    ring

/-- The square of the vertical differential vanishes: the two orders of changing two crossings
have opposite signs. -/
theorem dVert_comp_dVert : dVert w x ∘ₗ dVert w x = 0 := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  rw [LinearMap.comp_apply, dVert_apply]
  simp only [dVert_apply, LinearMap.zero_apply, Pi.zero_apply]
  have key : ∀ j : Fin w.length,
      (if ε j = !(w.get j).2 then
        (-1) ^ (I.card + wideBefore w ε j) * vertFactor w x j I *
          ∑ k : Fin w.length,
            if Function.update ε j (w.get j).2 k = !(w.get k).2 then
              (-1) ^ (I.card + wideBefore w (Function.update ε j (w.get j).2) k) *
                vertFactor w x k I *
                z (Function.update (Function.update ε j (w.get j).2) k (w.get k).2) I
            else 0
      else 0) =
      ∑ k : Fin w.length,
        if ε j = !(w.get j).2 ∧ Function.update ε j (w.get j).2 k = !(w.get k).2 then
          (-1) ^ (I.card + wideBefore w ε j) * vertFactor w x j I *
            ((-1) ^ (I.card + wideBefore w (Function.update ε j (w.get j).2) k) *
              vertFactor w x k I *
              z (Function.update (Function.update ε j (w.get j).2) k (w.get k).2) I)
        else 0 := by
    intro j
    by_cases hj : ε j = !(w.get j).2
    · rw [if_pos hj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : Function.update ε j (w.get j).2 k = !(w.get k).2
      · rw [if_pos hk, if_pos ⟨hj, hk⟩]
      · rw [if_neg hk, if_neg fun h => hk h.2, mul_zero]
    · rw [if_neg hj]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      rw [if_neg fun h => hj h.1]
  rw [Finset.sum_congr rfl fun j _ => key j]
  refine sum_sum_eq_zero_of_antisymm _ (fun j => ?_) ?_
  · rw [if_neg]
    rintro ⟨-, h⟩
    rw [Function.update_self] at h
    simp at h
  · have hlt : ∀ j k : Fin w.length, j < k →
        (if ε j = !(w.get j).2 ∧ Function.update ε j (w.get j).2 k = !(w.get k).2 then
          (-1) ^ (I.card + wideBefore w ε j) * vertFactor w x j I *
            ((-1) ^ (I.card + wideBefore w (Function.update ε j (w.get j).2) k) *
              vertFactor w x k I *
              z (Function.update (Function.update ε j (w.get j).2) k (w.get k).2) I)
        else 0) +
        (if ε k = !(w.get k).2 ∧ Function.update ε k (w.get k).2 j = !(w.get j).2 then
          (-1) ^ (I.card + wideBefore w ε k) * vertFactor w x k I *
            ((-1) ^ (I.card + wideBefore w (Function.update ε k (w.get k).2) j) *
              vertFactor w x j I *
              z (Function.update (Function.update ε k (w.get k).2) j (w.get j).2) I)
        else 0) = 0 := by
      intro j k hjk
      rw [Function.update_of_ne hjk.ne', Function.update_of_ne hjk.ne,
        Function.update_comm hjk.ne]
      by_cases h : ε j = !(w.get j).2 ∧ ε k = !(w.get k).2
      · rw [if_pos h, if_pos h.symm, wideBefore_update_of_lt hjk, pow_add, pow_add,
          neg_one_pow_wideBefore_update hjk _ h.1]
        ring
      · rw [if_neg h, if_neg fun h' => h h'.symm, add_zero]
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hlt j k h
    · rw [add_comm]
      exact hlt k j h

/-- The coefficients of the differential `d₊`. -/
theorem dPlus_coeff (z : CubeSpace w A) (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    dPlus n w x z ε I =
      ∑ r ∈ Iᶜ, koszulSign r I * (rowPair n w x ε r).2 * z ε (insert r I) := by
  simp only [dPlus, contract, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The coefficients of the differential `d₋`. -/
theorem dMinus_coeff (z : CubeSpace w A) (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    dMinus n w x z ε I =
      ∑ r ∈ I, koszulSign r I * (rowPair n w x ε r).1 * z ε (I.erase r) := by
  simp only [dMinus, wedge, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The Koszul pair at a mark below the crossing `j`. -/
theorem rowPair_below (ε : Fin w.length → Bool) (j : Fin w.length) (s : Fin m) :
    rowPair n w x ε (below w j s) =
      if s = leftPos (w.get j).1 then
        firstRow n (x (below w j (leftPos (w.get j).1))) (x (below w j (rightPos (w.get j).1)))
          (x (above w j (rightPos (w.get j).1))) (x (above w j (leftPos (w.get j).1)))
      else if s = rightPos (w.get j).1 then
        secondRow n (ε j) (x (below w j (leftPos (w.get j).1)))
          (x (below w j (rightPos (w.get j).1))) (x (above w j (rightPos (w.get j).1)))
          (x (above w j (leftPos (w.get j).1)))
      else arcRow n (x (below w j s)) (x (above w j s)) :=
  rfl

/-- The Koszul pair at a mark other than the second mark of the crossing `j` does not depend on
the resolution of `j`. -/
theorem rowPair_update_of_ne (ε : Fin w.length → Bool) (j : Fin w.length) (b : Bool)
    {r : Mark w} (hr : r ≠ secondMark w j) :
    rowPair n w x (Function.update ε j b) r = rowPair n w x ε r := by
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective r
  induction l using Fin.cases with
  | zero => rfl
  | succ j' =>
    change rowPair n w x (Function.update ε j b) (below w j' s) = rowPair n w x ε (below w j' s)
    rw [rowPair_below, rowPair_below]
    by_cases hjj : j' = j
    · subst hjj
      have hs : s ≠ rightPos (w.get j').1 := by
        rintro rfl
        exact hr rfl
      rw [if_neg hs, if_neg hs]
    · rw [Function.update_of_ne hjj]

/-- The Koszul pair at the second mark of the crossing `j` is the second pair of the crossing,
in the resolution of `j`. -/
theorem rowPair_secondMark (ε : Fin w.length → Bool) (j : Fin w.length) :
    rowPair n w x ε (secondMark w j) =
      secondRow n (ε j) (x (below w j (leftPos (w.get j).1)))
        (x (below w j (rightPos (w.get j).1))) (x (above w j (rightPos (w.get j).1)))
        (x (above w j (leftPos (w.get j).1))) := by
  have hne : rightPos (w.get j).1 ≠ leftPos (w.get j).1 := by
    intro h
    have := congrArg Fin.val h
    simp [rightPos, leftPos] at this
  change rowPair n w x ε (below w j (rightPos (w.get j).1)) = _
  rw [rowPair_below, if_neg hne, if_pos rfl]

variable {w} in
/-- The second Koszul pairs of the two resolutions of a crossing differ by the factor of the
vertical map, on the second entries: for a mark `r` outside `I`. -/
theorem vertFactor_mul_rowPair_snd {ε : Fin w.length → Bool} {j : Fin w.length}
    (hj : ε j = !(w.get j).2) {I : Finset (Mark w)} {r : Mark w} (hr : r ∉ I) :
    vertFactor w x j I * (rowPair n w x (Function.update ε j (w.get j).2) r).2 =
      (rowPair n w x ε r).2 * vertFactor w x j (insert r I) := by
  by_cases hrs : r = secondMark w j
  · subst hrs
    rw [rowPair_secondMark, rowPair_secondMark, Function.update_self, hj]
    have h1 : decide (secondMark w j ∈ I) = false := decide_eq_false hr
    have h2 : decide (secondMark w j ∈ insert (secondMark w j) I) = true :=
      decide_eq_true (Finset.mem_insert_self _ _)
    unfold vertFactor
    rw [h1, h2]
    have hc : chiFactor w x j = x (above w j (leftPos (w.get j).1)) -
        x (below w j (rightPos (w.get j).1)) := rfl
    rw [hc]
    generalize (w.get j).2 = b
    cases b <;> simp [secondRow]
    exact mul_comm _ _
  · rw [rowPair_update_of_ne n w x ε j _ hrs]
    have h : decide (secondMark w j ∈ insert r I) = decide (secondMark w j ∈ I) := by
      congr 1
      simp [Finset.mem_insert, Ne.symm hrs]
    unfold vertFactor
    rw [h, mul_comm]

variable {w} in
/-- The second Koszul pairs of the two resolutions of a crossing differ by the factor of the
vertical map, on the first entries: for a mark `r` in `I`. -/
theorem vertFactor_mul_rowPair_fst {ε : Fin w.length → Bool} {j : Fin w.length}
    (hj : ε j = !(w.get j).2) {I : Finset (Mark w)} {r : Mark w} (hr : r ∈ I) :
    vertFactor w x j I * (rowPair n w x (Function.update ε j (w.get j).2) r).1 =
      (rowPair n w x ε r).1 * vertFactor w x j (I.erase r) := by
  by_cases hrs : r = secondMark w j
  · subst hrs
    rw [rowPair_secondMark, rowPair_secondMark, Function.update_self, hj]
    have h1 : decide (secondMark w j ∈ I) = true := decide_eq_true hr
    have h2 : decide (secondMark w j ∈ I.erase (secondMark w j)) = false :=
      decide_eq_false (Finset.notMem_erase _ _)
    unfold vertFactor
    rw [h1, h2]
    have hc : chiFactor w x j = x (above w j (leftPos (w.get j).1)) -
        x (below w j (rightPos (w.get j).1)) := rfl
    rw [hc]
    generalize (w.get j).2 = b
    cases b <;> simp [secondRow]
    exact mul_comm _ _
  · rw [rowPair_update_of_ne n w x ε j _ hrs]
    have h : decide (secondMark w j ∈ I.erase r) = decide (secondMark w j ∈ I) := by
      congr 1
      simp [Finset.mem_erase, Ne.symm hrs]
    unfold vertFactor
    rw [h, mul_comm]

/-- The vertical differential anticommutes with `d₊`. -/
theorem dVert_comp_dPlus_add :
    dVert w x ∘ₗ dPlus n w x + dPlus n w x ∘ₗ dVert w x = 0 := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  change dVert w x (dPlus n w x z) ε I + dPlus n w x (dVert w x z) ε I = 0
  rw [dVert_apply, dPlus_coeff]
  simp only [dPlus_coeff, dVert_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : ε j = !(w.get j).2
  · simp only [if_pos hj]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrI : r ∉ I := Finset.mem_compl.mp hr
    have hK := vertFactor_mul_rowPair_snd n x hj hrI
    rw [Finset.card_insert_of_notMem hrI]
    linear_combination ((-1) ^ (I.card + wideBefore w ε j) * koszulSign r I *
      z (Function.update ε j (w.get j).2) (insert r I)) * hK
  · simp only [if_neg hj, mul_zero, Finset.sum_const_zero, add_zero]

/-- The vertical differential anticommutes with `d₋`. -/
theorem dVert_comp_dMinus_add :
    dVert w x ∘ₗ dMinus n w x + dMinus n w x ∘ₗ dVert w x = 0 := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  change dVert w x (dMinus n w x z) ε I + dMinus n w x (dVert w x z) ε I = 0
  rw [dVert_apply, dMinus_coeff]
  simp only [dMinus_coeff, dVert_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : ε j = !(w.get j).2
  · simp only [if_pos hj]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hK := vertFactor_mul_rowPair_fst n x hj hr
    have hcard : I.card = (I.erase r).card + 1 := (Finset.card_erase_add_one hr).symm
    rw [hcard]
    linear_combination ((-1) ^ ((I.erase r).card + 1 + wideBefore w ε j) * koszulSign r I *
      z (Function.update ε j (w.get j).2) (I.erase r)) * hK
  · simp only [if_neg hj, mul_zero, Finset.sum_const_zero, add_zero]

end Vertical

end Rasmussen
end KhovanovRozansky
