/-
Dots and crossings of black strands read from the other end.
-/
import Canon.Lemmas.FurtherNotions.WebsterBox.Passage
import Canon.Lemmas.KLR.FlipVertical

/-!
# Strands read from the other end

The places `0, …, n` of some black strands are read from the right to the left, and each crossing
gets a sign. The relations of dots and crossings stay the same, so what is true of a strand that
passes a box to the right is true of one that passes it to the left.

## Main definitions

* `FurtherNotions.Webster.mirror`: the operators read from the other end.
* `FurtherNotions.Webster.passLeft`: a strand that passes a box to the left.

## Main results

* `FurtherNotions.Webster.isKLR_mirror`: the relations.
-/

namespace FurtherNotions.Webster

open KLRAlgebra FloerLinks.Webster MvPolynomial

variable {I k N : Type*} [CommRing k] [AddCommGroup N] [Module k N]

/-- The places up to `n` in the other order. -/
def flipTo (n b : ℕ) : ℕ := if b ≤ n then n - b else b

/-- The order is changed back. -/
theorem flipTo_flipTo (n b : ℕ) : flipTo n (flipTo n b) = b := by
  unfold flipTo
  split_ifs <;> omega

/-- Two neighbours are neighbours in the other order. -/
theorem flipTo_swap {n a : ℕ} (ha : a < n) (b : ℕ) :
    flipTo n (Equiv.swap (n - 1 - a) (n - 1 - a + 1) b) = Equiv.swap a (a + 1) (flipTo n b) := by
  rw [(Function.LeftInverse.injective (flipTo_flipTo n)).map_swap, flipTo, flipTo,
    if_pos (by omega), if_pos (by omega), Equiv.swap_comm, show n - (n - 1 - a) = a + 1 by omega,
    show n - (n - 1 - a + 1) = a by omega]

/-- The operators of the strands in the places `0, …, n`, read from the other end. -/
noncomputable def mirror (O : StrandOps I k N) (n : ℕ) : StrandOps I k N where
  state L := O.state (L ∘ flipTo n)
  ev := O.ev.comp (rename (flipTo n))
  T a := -O.T (n - 1 - a)

variable {Q : I → I → MvPolynomial (Fin 2) k} {O : StrandOps I k N} {n : ℕ}

/-- The value of a dot. -/
theorem mirror_ev_X (O : StrandOps I k N) {n b : ℕ} (hb : b ≤ n) :
    (mirror O n).ev (X b) = O.ev (X (n - b)) := by
  show O.ev (rename (flipTo n) (X b)) = _
  rw [rename_X, flipTo, if_pos hb]

/-- **The relations stay the same.** -/
theorem isKLR_mirror (hQ : ∀ i j, Q j i = rename (Equiv.swap 0 1) (Q i j)) (h : O.IsKLR Q 0 n) :
    (mirror O n).IsKLR Q 0 n := by
  have hT : ∀ a, (mirror O n).T a = -O.T (n - 1 - a) := fun _ => rfl
  have hX : ∀ {b}, b ≤ n → (mirror O n).ev (X b) = O.ev (X (n - b)) := fun hb => mirror_ev_X O hb
  have hL : ∀ (L : ℕ → I) {b}, b ≤ n → (L ∘ flipTo n) b = L (n - b) := fun L b hb => by
    rw [Function.comp_apply, flipTo, if_pos hb]
  refine
    { ev_mem := fun f L v hv => h.ev_mem _ _ v hv
      T_mem := fun a _ ha L v hv => ?_
      T_comm := fun a b _ hab hb => ?_
      T_dot := fun a b _ ha h1 h2 => ?_
      dot_T_eq := fun a _ ha L hL' v hv => ?_
      dot_T_ne := fun a _ ha L hL' v hv => ?_
      T_sq_eq := fun a _ ha L hL' v hv => ?_
      T_sq_ne := fun a _ ha L hL' v hv => ?_
      braid := fun a _ ha L hL' v hv => ?_
      braid_corr := fun a _ ha L h1 h2 v hv => ?_ }
  · have h3 := h.T_mem (n - 1 - a) (Nat.zero_le _) (by omega) _ v hv
    rw [show (L ∘ flipTo n) ∘ Equiv.swap (n - 1 - a) (n - 1 - a + 1) =
      (L ∘ Equiv.swap a (a + 1)) ∘ flipTo n from
        funext fun b => congrArg L (flipTo_swap ha b)] at h3
    exact Submodule.neg_mem _ h3
  · exact ((h.T_comm (n - 1 - b) (n - 1 - a) (Nat.zero_le _) (by omega)
      (by omega)).symm.neg_left).neg_right
  · show Commute (-O.T _) (O.ev (rename (flipTo n) (X b)))
    rw [rename_X]
    refine (h.T_dot _ _ (Nat.zero_le _) (by omega) ?_ ?_).neg_left <;>
    · unfold flipTo
      split_ifs <;> omega
  · have h3 := h.dot_T_eq (n - 1 - a) (Nat.zero_le _) (by omega) (L ∘ flipTo n)
      (by rw [hL L (by omega), hL L (by omega), show n - (n - 1 - a) = a + 1 by omega,
        show n - (n - 1 - a + 1) = a by omega, hL']) v hv
    rw [hT, hX (by omega), hX (by omega), show n - a = n - 1 - a + 1 by omega,
      show n - (a + 1) = n - 1 - a by omega]
    simp only [LinearMap.neg_apply, map_neg, h3.1, h3.2]
    exact ⟨by abel, by abel⟩
  · have h3 := h.dot_T_ne (n - 1 - a) (Nat.zero_le _) (by omega) (L ∘ flipTo n)
      (by rw [hL L (by omega), hL L (by omega), show n - (n - 1 - a) = a + 1 by omega,
        show n - (n - 1 - a + 1) = a by omega]; exact hL'.symm) v hv
    rw [hT, hX (by omega), hX (by omega), show n - a = n - 1 - a + 1 by omega,
      show n - (a + 1) = n - 1 - a by omega]
    simp only [LinearMap.neg_apply, map_neg, h3.1, h3.2]
    exact ⟨trivial, trivial⟩
  · rw [hT]
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    exact h.T_sq_eq (n - 1 - a) (Nat.zero_le _) (by omega) (L ∘ flipTo n)
      (by rw [hL L (by omega), hL L (by omega), show n - (n - 1 - a) = a + 1 by omega,
        show n - (n - 1 - a + 1) = a by omega, hL']) v hv
  · rw [hT]
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    have h3 := h.T_sq_ne (n - 1 - a) (Nat.zero_le _) (by omega) (L ∘ flipTo n)
      (by rw [hL L (by omega), hL L (by omega), show n - (n - 1 - a) = a + 1 by omega,
        show n - (n - 1 - a + 1) = a by omega]; exact hL'.symm) v hv
    rw [hL L (by omega), hL L (by omega), show n - (n - 1 - a) = a + 1 by omega,
      show n - (n - 1 - a + 1) = a by omega, hQ,
      FloerLinks.Webster.evalTwo_rename_swap] at h3
    rw [h3, map_evalTwo, map_evalTwo, map_one, map_one, hX (by omega), hX (by omega),
      show n - a = n - 1 - a + 1 by omega, show n - (a + 1) = n - 1 - a by omega]
  · rw [hT, hT]
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    have h3 := h.braid (n - 1 - (a + 1)) (Nat.zero_le _) (by omega) (L ∘ flipTo n)
      (by
        rw [hL L (by omega), hL L (by omega), hL L (by omega),
          show n - (n - 1 - (a + 1)) = a + 2 by omega,
          show n - (n - 1 - (a + 1) + 1) = a + 1 by omega,
          show n - (n - 1 - (a + 1) + 2) = a by omega]
        exact fun h => hL' ⟨h.1.symm, fun e => h.2 (h.1.trans e)⟩) v hv
    rw [show n - 1 - (a + 1) + 1 = n - 1 - a by omega] at h3
    rw [h3]
  · rw [hT, hT]
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    have h3 := h.braid_corr (n - 1 - (a + 1)) (Nat.zero_le _) (by omega) (L ∘ flipTo n)
      (by
        rw [hL L (by omega), hL L (by omega),
          show n - (n - 1 - (a + 1)) = a + 2 by omega,
          show n - (n - 1 - (a + 1) + 2) = a by omega, h1])
      (by
        rw [hL L (by omega), hL L (by omega),
          show n - (n - 1 - (a + 1)) = a + 2 by omega,
          show n - (n - 1 - (a + 1) + 1) = a + 1 by omega, ← h1]
        exact h2) v hv
    rw [hL L (by omega), hL L (by omega), show n - (n - 1 - (a + 1)) = a + 2 by omega,
      show n - (n - 1 - (a + 1) + 1) = a + 1 by omega, ← h1,
      show n - 1 - (a + 1) + 1 = n - 1 - a by omega, divDiff_comm _ _ _ (Commute.all _ _)] at h3
    rw [h3, map_divDiff, map_divDiff, map_one, map_one, hX (by omega), hX (by omega), hX (by omega),
      show n - a = n - 1 - (a + 1) + 2 by omega, show n - (a + 1) = n - 1 - a by omega,
      show n - (a + 2) = n - 1 - (a + 1) by omega]
    abel

section PassLeft

variable (O n) (p : ℕ)

/-- The strand in the place `n` moves to the place `0` and gets `p` dots there. -/
noncomputable def passLeft : Module.End k N := O.ev (X 0 ^ p) * nilCycUp O.T n

/-- A strand that moves to the right moves to the left. -/
theorem nilCyc_mirror {c m : ℕ} (hm : c + m ≤ n) :
    nilCyc (fun r => (mirror O n).T (c + r)) m =
      (-1 : k) ^ m • nilCycUp (fun r => O.T (n - (c + m) + r)) m := by
  induction m with
  | zero => simp [nilCycUp]
  | succ m ih =>
    have e : (fun r => O.T (n - (c + m) + r)) = fun r => O.T (n - (c + (m + 1)) + (1 + r)) :=
      funext fun r => congrArg O.T (by omega)
    rw [nilCyc_succ, ih (by omega), e, nilCycUp_succ', pow_succ, mul_smul, neg_one_smul,
      mul_smul_comm, ← neg_mul]
    exact congrArg (fun b => (-1 : k) ^ m • (-O.T b * _)) (by omega)

/-- A passage is one in the other direction, up to a sign. -/
theorem pass_mirror : pass (mirror O n) n p = (-1 : k) ^ n • passLeft O n p := by
  have h := nilCyc_mirror O n (c := 0) (m := n) (by omega)
  simp only [zero_add, Nat.sub_self] at h
  rw [pass, h, map_pow, mirror_ev_X O le_rfl, passLeft, map_pow]
  simp

end PassLeft

variable {p : ℕ} {L : ℕ → I} {v : N} (hQ : ∀ i j, Q j i = rename (Equiv.swap 0 1) (Q i j))
  (h : O.IsKLR Q 0 n) (hv : v ∈ O.state L)
  (hl : ∀ c, 1 ≤ c → c ≤ n → L (n - c) = L n → Leaves (mirror O n) n p c v)
include hQ h hv hl

/-- Dots of the strands of the box move through a passage to the left. -/
theorem ev_passLeft {b : ℕ} (hb : b < n) :
    O.ev (X (b + 1)) (passLeft O n p v) = passLeft O n p (O.ev (X b) v) := by
  have h1 := ev_pass (O := mirror O n) (p := p) (isKLR_mirror hQ h) (L := L ∘ flipTo n) (v := v)
    (by
      show v ∈ O.state ((L ∘ flipTo n) ∘ flipTo n)
      rwa [show (L ∘ flipTo n) ∘ flipTo n = L from funext fun b => congrArg L (flipTo_flipTo n b)])
    (fun c h1 h2 h3 => hl c h1 h2 (by simpa [flipTo, h2] using h3)) (X (n - (b + 1)))
  rw [pass_mirror, rename_X, mirror_ev_X O (by omega), dragLabels, if_pos (by omega), id,
    mirror_ev_X O (by omega), show n - (n - (b + 1)) = b + 1 by omega,
    show n - (n - (b + 1) + 1) = b by omega, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul] at h1
  exact (isUnit_one.neg.pow n).smul_left_cancel.1 h1

/-- Crossings of strands of the box move through a passage to the left. -/
theorem T_passLeft {a : ℕ} (ha : a + 2 ≤ n) :
    O.T (a + 1) (passLeft O n p v) = passLeft O n p (O.T a v) := by
  have h1 := T_pass (O := mirror O n) (p := p) (isKLR_mirror hQ h) (L := L ∘ flipTo n) (v := v)
    (by
      show v ∈ O.state ((L ∘ flipTo n) ∘ flipTo n)
      rwa [show (L ∘ flipTo n) ∘ flipTo n = L from funext fun b => congrArg L (flipTo_flipTo n b)])
    (a := n - (a + 2)) (by omega) (fun h1 => hl _ (by omega) (by omega) (by
      simpa [flipTo, show n - (a + 2) + 2 ≤ n by omega] using h1))
  have hT : ∀ b, (mirror O n).T b = -O.T (n - 1 - b) := fun _ => rfl
  rw [pass_mirror, hT, hT, show n - 1 - (n - (a + 2)) = a + 1 by omega,
    show n - 1 - (n - (a + 2) + 1) = a by omega, LinearMap.neg_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_neg, smul_neg, neg_inj] at h1
  exact (isUnit_one.neg.pow n).smul_left_cancel.1 h1

end FurtherNotions.Webster
