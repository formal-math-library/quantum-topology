/-
Programs pass crossings of bundles.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Semantics

/-!
# Programs pass crossings of bundles

Crossings of bundles are composites of crossings in both variables and are undone by the opposite
crossings, and every program slides past them.

## Main results

* `HandleCalculus.FreeBP.LayeredLaws.runProg_bundle_add_left`, `runProg_bundle_add_right`: composites.
* `HandleCalculus.FreeBP.LayeredLaws.runProg_bundle_inv`: inverses.
* `HandleCalculus.FreeBP.LayeredLaws.bundle_natural`: naturality.
-/

namespace HandleCalculus.FreeBP

namespace LayeredOps

variable (O : LayeredOps)

theorem runProg_passProg_succ (o : Bool) (n l : ℕ) (s : O.St) :
    O.run (passProg o (n + 1)) l s = O.cross o (l + n) (O.run (passProg o n) l s) := by
  rw [passProg, O.runProg_append]
  rfl

theorem runProg_bundle_succ (o : Bool) (a b l : ℕ) (s : O.St) :
    O.run (bundleProg o (a + 1) b) l s =
      O.run (bundleProg o a b) l (O.run (passProg o b) (l + a) s) := by
  rw [bundleProg, O.runProg_append, O.runProg_shift]

theorem runProg_bundle_zero_left (o : Bool) (b l : ℕ) (s : O.St) :
    O.run (bundleProg o 0 b) l s = s := rfl

theorem runProg_bundle_zero_right (o : Bool) : ∀ (a l : ℕ) (s : O.St),
    O.run (bundleProg o a 0) l s = s
  | 0, _, _ => rfl
  | a + 1, l, s => by
    rw [runProg_bundle_succ, runProg_bundle_zero_right o a]
    rfl

theorem runProg_bundle_one_left (o : Bool) (b l : ℕ) (s : O.St) :
    O.run (bundleProg o 1 b) l s = O.run (passProg o b) l s := by
  rw [runProg_bundle_succ, runProg_bundle_zero_left, Nat.add_zero]

theorem runProg_bundle_one_one (o : Bool) (l : ℕ) (s : O.St) :
    O.run (bundleProg o 1 1) l s = O.cross o l s := by
  rw [runProg_bundle_one_left, runProg_passProg_succ, Nat.add_zero]
  rfl

theorem runProg_bundle_two_one (o : Bool) (l : ℕ) (s : O.St) :
    O.run (bundleProg o 2 1) l s = O.cross o l (O.cross o (l + 1) s) := by
  rw [runProg_bundle_succ, runProg_bundle_one_one, runProg_passProg_succ, Nat.add_zero]
  rfl

theorem runProg_passProg_add (o : Bool) (m : ℕ) : ∀ (n l : ℕ) (s : O.St),
    O.run (passProg o (m + n)) l s = O.run (passProg o n) (l + m) (O.run (passProg o m) l s)
  | 0, _, _ => rfl
  | n + 1, l, s => by
    rw [← Nat.add_assoc, runProg_passProg_succ, runProg_passProg_succ, runProg_passProg_add o m n,
      Nat.add_assoc]

/-- The bundle on the left is a composite. -/
theorem runProg_bundle_add_left (o : Bool) (a b : ℕ) : ∀ (a' l : ℕ) (s : O.St),
    O.run (bundleProg o (a + a') b) l s =
      O.run (bundleProg o a b) l (O.run (bundleProg o a' b) (l + a) s)
  | 0, _, _ => rfl
  | a' + 1, l, s => by
    rw [← Nat.add_assoc, runProg_bundle_succ, runProg_bundle_succ, runProg_bundle_add_left o a b a',
      Nat.add_assoc]

end LayeredOps

namespace LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

theorem size_cross (o : Bool) {i : ℕ} {s : O.St} (h : i + 2 ≤ O.size s) :
    O.size (O.cross o i s) = O.size s :=
  (L.size_act (.cross o) i s h).trans (by simp only [Gen.arity, Gen.coarity]; omega)

theorem size_bundle (o : Bool) {a b l : ℕ} {s : O.St} (h : l + a + b ≤ O.size s) :
    O.size (O.run (bundleProg o a b) l s) = O.size s := by
  rw [L.size_run' (fits_bundleProg o a b) (by omega)]
  omega

theorem size_pass (o : Bool) {b l : ℕ} {s : O.St} (h : l + 1 + b ≤ O.size s) :
    O.size (O.run (passProg o b) l s) = O.size s := by
  rw [L.size_run' (fits_passProg o b) (by omega)]
  omega

/-- The bundle on the right is a composite. -/
theorem runProg_bundle_add_right (o : Bool) (b c : ℕ) : ∀ (a l : ℕ) (s : O.St),
    l + a + b + c ≤ O.size s →
    O.run (bundleProg o a (b + c)) l s =
      O.run (bundleProg o a c) (l + b) (O.run (bundleProg o a b) l s)
  | 0, _, _, _ => rfl
  | a + 1, l, s, h => by
    have e := L.runProg_comm (fits_bundleProg o a b) (fits_passProg o c) l 0
      (O.run (passProg o b) (l + a) s) (by rw [L.size_pass o (by omega)]; omega)
    rw [O.runProg_bundle_succ, O.runProg_bundle_succ, O.runProg_bundle_succ, O.runProg_passProg_add,
      runProg_bundle_add_right o b c a l _ (by
        rw [L.size_pass o (by rw [L.size_pass o (by omega)]; omega), L.size_pass o (by omega)]
        omega)]
    refine congrArg (O.run (bundleProg o a c) (l + b)) ?_
    simp only [Nat.add_zero] at e
    rw [show l + b + a = l + (b + a) by omega, show l + a + b = l + (a + b) by omega, e]

/-- The opposite crossing of bundles is the inverse. -/
theorem runProg_bundle_inv (o : Bool) (b : ℕ) : ∀ (a l : ℕ) (s : O.St), l + a + b ≤ O.size s →
    O.run (bundleProg (!o) b a) l (O.run (bundleProg o a b) l s) = s := by
  have hpass : ∀ (b m : ℕ) (s : O.St), m + 1 + b ≤ O.size s →
      O.run (bundleProg (!o) b 1) m (O.run (passProg o b) m s) = s := by
    intro b
    induction b with
    | zero => exact fun _ _ _ => rfl
    | succ b ih =>
      intro m s h
      rw [O.runProg_bundle_succ, O.runProg_passProg_succ, O.runProg_passProg_succ, Nat.add_zero]
      change O.run _ m (O.cross (!o) (m + b) (O.cross o (m + b) _)) = s
      rw [L.cross_inv o (m + b) _ (by rw [L.size_pass o (by omega)]; omega)]
      exact ih m s (by omega)
  intro a
  induction a with
  | zero => exact fun l s _ => O.runProg_bundle_zero_right _ b l s
  | succ a ih =>
    intro l s h
    have hs := L.size_pass o (b := b) (l := l + a) (s := s) (by omega)
    rw [L.runProg_bundle_add_right (!o) a 1 b l _ (by rw [L.size_bundle o (by omega)]; omega),
      O.runProg_bundle_succ, ih l _ (by omega)]
    exact hpass b (l + a) s (by omega)

theorem cross_braid (o o' : Bool) (i : ℕ) (s : O.St) (h : i + 3 ≤ O.size s) :
    O.cross o i (O.cross o (i + 1) (O.cross o' i s)) =
      O.cross o' (i + 1) (O.cross o i (O.cross o (i + 1) s)) := by
  have hc : ∀ (o : Bool) (j : ℕ) (t : O.St), O.size t = O.size s → j + 2 ≤ O.size s →
      O.size (O.cross o j t) = O.size s := fun o j t ht hj =>
    (L.size_cross o (by omega)).trans ht
  have flip : ∀ (o o' : Bool), (∀ t : O.St, O.size t = O.size s →
      O.cross o i (O.cross o (i + 1) (O.cross o' i t)) =
        O.cross o' (i + 1) (O.cross o i (O.cross o (i + 1) t))) →
      ∀ t : O.St, O.size t = O.size s →
      O.cross o i (O.cross o (i + 1) (O.cross (!o') i t)) =
        O.cross (!o') (i + 1) (O.cross o i (O.cross o (i + 1) t)) := by
    intro o o' H t ht
    have e := H (O.cross (!o') i t) (hc _ _ t ht (by omega))
    have hi := L.cross_inv (!o') i t (by omega)
    rw [Bool.not_not] at hi
    rw [hi] at e
    rw [e, L.cross_inv o' (i + 1) _ (by
      rw [hc _ _ _ (hc _ _ _ (hc _ _ t ht (by omega)) (by omega)) (by omega)]
      omega)]
  have ht : ∀ t : O.St, O.size t = O.size s →
      O.cross true i (O.cross true (i + 1) (O.cross true i t)) =
        O.cross true (i + 1) (O.cross true i (O.cross true (i + 1) t)) :=
    fun t ht => L.braid i t (by omega)
  have hf : ∀ t : O.St, O.size t = O.size s →
      O.cross false i (O.cross false (i + 1) (O.cross true i t)) =
        O.cross true (i + 1) (O.cross false i (O.cross false (i + 1) t)) := by
    intro t ht'
    have hu : O.size (O.cross false i (O.cross false (i + 1) t)) = O.size s :=
      hc _ _ _ (hc _ _ t ht' (by omega)) (by omega)
    have e₁ := L.cross_inv false i (O.cross false (i + 1) t)
      (by rw [hc _ _ t ht' (by omega)]; omega)
    have e₂ := L.cross_inv false (i + 1) t (by omega)
    simp only [Bool.not_false] at e₁ e₂
    have e := ht _ hu
    generalize hv : O.cross false i (O.cross false (i + 1) t) = u at hu e e₁ ⊢
    have et : t = O.cross true (i + 1) (O.cross true i u) := by rw [e₁, e₂]
    rw [et, e]
    have e₃ := L.cross_inv true (i + 1) (O.cross true i (O.cross true (i + 1) u))
      (by rw [hc _ _ _ (hc _ _ u hu (by omega)) (by omega)]; omega)
    have e₄ := L.cross_inv true i (O.cross true (i + 1) u)
      (by rw [hc _ _ u hu (by omega)]; omega)
    simp only [Bool.not_true] at e₃ e₄
    rw [e₃, e₄]
  cases o <;> cases o'
  · exact flip false true hf s rfl
  · exact hf s rfl
  · exact flip true true ht s rfl
  · exact ht s rfl

theorem erase_lam_succ (o : Bool) (i : ℕ) (s : O.St) (h : i < O.size s) :
    O.erase (i + 1) (O.lam (i + 1) s) = O.erase i (O.lam i s) := by
  have hs := L.size_lam (i := i) (s := s) (by omega)
  have hm := L.mate_cross o (i + 1) (O.lam i s) i (by omega) (by omega)
  rw [L.mate_lam_left (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
    Equiv.swap_apply_left] at hm
  rw [← L.lam_slide o i s h,
    L.erase_cross_left o i _ ⟨by omega, by rw [hm, L.size_cross o (by omega)]; omega⟩ (by omega),
    L.erase_cross_right o i (i + 1) _ (L.mate_lam_left (by omega)) (by omega) (by omega)]

/-- Doubling the inner chord of a band passes a crossing with one strand. -/
theorem dbl_bundle_inner (o : Bool) (k l : ℕ) (u : O.St) (hsz : l + k + (2 + k) + 1 ≤ O.size u)
    (hm : O.mate u (l + k) = l + k + 1) :
    O.dbl (l + k + 1) (O.run (bundleProg o (k + (2 + k)) 1) l u) =
      O.run (bundleProg o (k + (4 + k)) 1) l (O.dbl (l + k) u) := by
  have hu : O.IsLeftEnd u (l + k) := ⟨by omega, by omega⟩
  have hv := L.size_bundle o (a := k) (b := 1) (l := l + k + 2) (s := u) (by omega)
  have hvm := L.mate_run_outside (fits_bundleProg o k 1) (l + k + 2) (l + k) u (by omega)
    (by omega) (by omega) (by omega)
  rw [hm, if_pos (by omega), if_pos (by omega)] at hvm
  have e₁ := L.dbl_run (fits_bundleProg o k 1) (l + k + 2) (l + k) u (by omega) hu (by omega)
    (by omega)
  rw [hm, if_pos (by omega),
    show dblGap (l + k) (l + k + 1) (l + k + 2) = l + k + 4 by
      simp only [dblGap]; split_ifs <;> omega] at e₁
  rw [O.runProg_bundle_add_left, O.runProg_bundle_add_left o 2, O.runProg_bundle_two_one]
  generalize O.run (bundleProg o k 1) (l + k + 2) u = v at hv hvm e₁ ⊢
  have hw₁ := L.mate_cross o (l + k + 1) v (l + k) (by omega) (by omega)
  rw [hvm, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_left] at hw₁
  have hs₁ := L.size_cross o (i := l + k + 1) (s := v) (by omega)
  have hw₂ := L.mate_cross o (l + k) (O.cross o (l + k + 1) v) (l + k) (by omega) (by omega)
  rw [hw₁, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hw₂
  have hs₂ := L.size_cross o (i := l + k) (s := O.cross o (l + k + 1) v) (by omega)
  have e₂ := L.dbl_run (fits_bundleProg o k 1) l (l + k + 1)
    (O.cross o (l + k) (O.cross o (l + k + 1) v)) (by omega) ⟨by omega, by omega⟩ (by omega)
    (by omega)
  rw [hw₂, if_neg (by omega), show l + k + 1 + (1 + k) - (k + 1) = l + k + 1 by omega,
    show dblGap (l + k + 1) (l + k + 1 + 1) l = l by
      simp only [dblGap]; split_ifs <;> omega] at e₂
  rw [e₂, L.dbl_cross_left o (l + k) _ ⟨by omega, by omega⟩ (by omega),
    L.dbl_cross_right o (l + k) (l + k + 1) v hvm (by omega) (by omega), e₁]
  rw [O.runProg_bundle_add_left, O.runProg_bundle_add_left o 4, show (4 : ℕ) = 2 + 2 from rfl,
    O.runProg_bundle_add_left o 2 1 2, O.runProg_bundle_two_one, O.runProg_bundle_two_one]

/-- A band slides past one strand. -/
theorem band_slide (o : Bool) : ∀ (k l : ℕ) (s : O.St), l < O.size s →
    O.run (bundleProg o (2 * k) 1) l (O.band k l s) = O.band k (l + 1) s := by
  intro k
  induction k with
  | zero => exact fun l s h => (L.erase_lam_succ o l s h).symm
  | succ k ih =>
    intro l s h
    cases k with
    | zero =>
      rw [Nat.zero_add, Nat.mul_one, O.runProg_bundle_two_one]
      exact L.lam_slide o l s h
    | succ k =>
      have hu := L.size_band (k := k + 1) (l := l) (s := s) (by omega)
      rw [O.band_succ_succ, O.band_succ_succ, ← ih l s h,
        show 2 * (k + 1) = k + (2 + k) by omega, show 2 * (k + 1 + 1) = k + (4 + k) by omega,
        show l + 1 + k = l + k + 1 by omega,
        L.dbl_bundle_inner o k l _ (by omega) (L.mate_band_inner (by omega))]

/-- A piece slides past one strand. -/
theorem piece_slide (o : Bool) (P : Piece) (l : ℕ) (s : O.St)
    (h : l + P.arity + 1 ≤ O.size s) :
    O.run (bundleProg o P.coarity 1) l (O.piece P l s) =
      O.piece P (l + 1) (O.run (bundleProg o P.arity 1) l s) := by
  cases P with
  | band k =>
    simp only [Piece.arity] at h
    exact L.band_slide o k l s (by omega)
  | gen g =>
    simp only [Piece.arity] at h
    cases g <;>
      simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity, O.runProg_bundle_two_one,
        O.runProg_bundle_zero_left, LayeredOps.piece] at h ⊢
    · exact L.cross_braid o _ l s (by omega)
    · exact L.cup_slide o l s (by omega)
    · exact L.lam_slide o l s (by omega)
    · exact (L.cap_slide o l s (by omega)).symm

/-- A program slides past one strand. -/
theorem bundle_run_one (o : Bool) {a b : ℕ} {T : Prog} (hT : Prog.Fits a T b) :
    ∀ (l : ℕ) (s : O.St), l + a + 1 ≤ O.size s →
      O.run (bundleProg o b 1) l (O.run T l s) =
        O.run T (l + 1) (O.run (bundleProg o a 1) l s) := by
  induction hT with
  | nil a => exact fun _ _ _ => rfl
  | @cons a b i P T h hT ih =>
    intro l s hl
    have hsz := L.size_piece P (i := l + i) (s := s) (by omega)
    obtain ⟨r, rfl⟩ : ∃ r, a = i + (P.arity + r) := ⟨a - i - P.arity, by omega⟩
    rw [O.runProg_cons, O.runProg_cons, ih l _ (by omega),
      show i + (P.arity + r) + P.coarity - P.arity = i + (P.coarity + r) by omega,
      O.runProg_bundle_add_left, O.runProg_bundle_add_left o P.coarity, O.runProg_bundle_add_left,
      O.runProg_bundle_add_left o P.arity]
    have hr := L.size_bundle o (a := r) (b := 1) (l := l + i + P.arity) (s := s) (by omega)
    have e₁ := L.piece_run (fits_bundleProg o r 1) P (l + i) (l + i + P.arity) s (Nat.le_refl _)
      (by omega)
    rw [show l + i + P.arity + P.coarity - P.arity = l + i + P.coarity by omega] at e₁
    rw [e₁, L.piece_slide o P (l + i) _ (by omega)]
    have hP := L.size_bundle o (a := P.arity) (b := 1) (l := l + i)
      (s := O.run (bundleProg o r 1) (l + i + P.arity) s) (by omega)
    have e₂ := L.runProg_comm (fits_bundleProg o i 1) (Prog.Fits.single (i := 0) (P := P)
      (a := P.arity) (by omega)) l 0
      (O.run (bundleProg o P.arity 1) (l + i) (O.run (bundleProg o r 1) (l + i + P.arity) s))
      (by omega)
    simp only [Nat.add_zero, O.runProg_cons, O.runProg_nil] at e₂
    rw [show l + (1 + i) = l + 1 + i by omega, ← Nat.add_assoc l i 1] at e₂
    rw [← e₂]

/-- A program slides past a bundle on its right. -/
theorem bundle_run (o : Bool) {a b : ℕ} {T : Prog} (hT : Prog.Fits a T b) :
    ∀ (n l : ℕ) (s : O.St), l + a + n ≤ O.size s →
      O.run (bundleProg o b n) l (O.run T l s) =
        O.run T (l + n) (O.run (bundleProg o a n) l s) := by
  intro n
  induction n with
  | zero =>
    intro l s _
    rw [O.runProg_bundle_zero_right, O.runProg_bundle_zero_right, Nat.add_zero]
  | succ n ih =>
    intro l s h
    have hsz := L.size_run' hT (l := l) (s := s) (by omega)
    rw [L.runProg_bundle_add_right o n 1 b l _ (by omega), ih l s (by omega),
      L.bundle_run_one o hT (l + n) _ (by rw [L.size_bundle o (by omega)]; omega),
      L.runProg_bundle_add_right o n 1 a l s (by omega), Nat.add_assoc]

/-- A program slides past a bundle on its left. -/
theorem bundle_run_left (o : Bool) {a b : ℕ} {T : Prog} (hT : Prog.Fits a T b)
    (n l : ℕ) (s : O.St) (h : l + n + a ≤ O.size s) :
    O.run (bundleProg o n b) l (O.run T (l + n) s) =
      O.run T l (O.run (bundleProg o n a) l s) := by
  have hs := L.size_bundle o (a := n) (b := a) (l := l) (s := s) (by omega)
  have e := L.bundle_run (!o) hT n l (O.run (bundleProg o n a) l s) (by omega)
  rw [L.runProg_bundle_inv o a n l s (by omega)] at e
  have hT' := L.size_run' hT (l := l) (s := O.run (bundleProg o n a) l s) (by omega)
  have e' := L.runProg_bundle_inv (!o) n b l (O.run T l (O.run (bundleProg o n a) l s)) (by omega)
  rw [Bool.not_not, e] at e'
  exact e'

/-- Programs side by side slide past the crossing of their rows. -/
theorem bundle_natural (o : Bool) {a b c d : ℕ} {T U : Prog} (hT : Prog.Fits a T b)
    (hU : Prog.Fits c U d) (l : ℕ) (s : O.St) (h : l + a + c ≤ O.size s) :
    O.run (bundleProg o b d) l (O.run U (l + b) (O.run T l s)) =
      O.run T (l + d) (O.run U l (O.run (bundleProg o a c) l s)) := by
  have e := L.runProg_comm hT hU l 0 s (by omega)
  simp only [Nat.add_zero] at e
  have hU' := L.size_run' hU (l := l + a) (s := s) (by omega)
  rw [e, L.bundle_run o hT d l _ (by omega), L.bundle_run_left o hU a l s (by omega)]

end LayeredLaws

end HandleCalculus.FreeBP
