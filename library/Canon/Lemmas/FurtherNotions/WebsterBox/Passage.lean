/-
A black strand that passes the strands of a box.
-/
import Canon.Lemmas.FloerLinks.Webster.CapCoherencePass

/-!
# A strand that passes a box

A black strand passes the strands of a box from left to right and gets dots at the end. If every
strand of the box that leaves it in the same way gives zero, dots and crossings of the other strands
move through this passage without corrections, and two strands that pass the box one after the
other may cross before or after it.

## Main definitions

* `FurtherNotions.Webster.Leaves`: a strand that leaves to the right gives zero.
* `FurtherNotions.Webster.pass`: the passage of a strand.

## Main results

* `FurtherNotions.Webster.ev_pass`, `FurtherNotions.Webster.T_pass`: dots and crossings move through a
  passage.
* `FurtherNotions.Webster.T_pass_pass`: so does a crossing of two strands that pass.
-/

namespace FurtherNotions.Webster

open KLRAlgebra FloerLinks.Webster MvPolynomial

variable {I k N : Type*} [CommRing k] [AddCommGroup N] [Module k N]

section Defs

variable (O : StrandOps I k N) (n p : ℕ)

/-- The strand in the place `c`, with any dots on the strands, gives zero if it moves to the place
`n` and gets `p` dots there. -/
def Leaves (c : ℕ) (v : N) : Prop :=
  ∀ f, O.ev (X n ^ p) (nilCyc (fun r => O.T (c + r)) (n - c) (O.ev f v)) = 0

/-- The strand in the place `0` moves to the place `n` and gets `p` dots there. -/
noncomputable def pass : Module.End k N := O.ev (X n ^ p) * nilCyc O.T n

end Defs

variable {Q : I → I → MvPolynomial (Fin 2) k} {O : StrandOps I k N} {n p : ℕ}

/-- What does not touch the places from `c` on keeps the condition on the strand there. -/
theorem Leaves.map (h : O.IsKLR Q 0 n) {c : ℕ} (hc : c ≤ n) {v : N} (hv : Leaves O n p c v)
    {G : Module.End k N} (hX : ∀ b, c ≤ b → Commute G (O.ev (X b)))
    (hT : ∀ b, c ≤ b → b < n → Commute G (O.T b)) : Leaves O n p c (G v) := by
  have hG : Commute G (O.ev (X n ^ p) * nilCyc (fun r => O.T (c + r)) (n - c)) := by
    refine Commute.mul_right ?_ ?_
    · rw [map_pow]
      exact (hX n hc).pow_right p
    · exact (nilCyc_mul_comm _ fun a ha => ((hT (c + a) (by omega) (by omega)).eq).symm).symm
  intro f
  induction f using MvPolynomial.induction_on generalizing v with
  | C r =>
    have h1 := hv (C r)
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply] at h1 ⊢
    rw [← map_smul]
    have h2 := LinearMap.congr_fun hG.eq (r • v)
    simp only [Module.End.mul_apply] at h2
    rw [← h2, h1, map_zero]
  | add f g hf hg => rw [map_add, LinearMap.add_apply, map_add, map_add, hf hv, hg hv, add_zero]
  | mul_X f b hf =>
    rcases Nat.lt_or_ge b c with hb | hb
    · have hB : Commute (O.ev (X b)) (O.ev (X n ^ p) * nilCyc (fun r => O.T (c + r)) (n - c)) := by
        refine Commute.mul_right ?_ ?_
        · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
        · exact (nilCyc_mul_comm _ fun a ha => (h.T_dot (c + a) b (Nat.zero_le _) (by omega)
            (by omega) (by omega)).eq).symm
      rw [mul_comm, map_mul, Module.End.mul_apply]
      have h2 := LinearMap.congr_fun hB.eq (O.ev f (G v))
      simp only [Module.End.mul_apply] at h2
      rw [← h2, hf hv, map_zero]
    · rw [map_mul, Module.End.mul_apply, ← Module.End.mul_apply _ G, ← (hX b hb).eq,
        Module.End.mul_apply]
      refine hf fun g => ?_
      rw [← Module.End.mul_apply (O.ev g), ← map_mul]
      exact hv _

/-- The labels after the strand in the place `0` moves to the place `q`. -/
theorem nilCyc_mem (h : O.IsKLR Q 0 n) {q : ℕ} (hq : q ≤ n) {L : ℕ → I} {v : N}
    (hv : v ∈ O.state L) : nilCyc O.T q v ∈ O.state (dragLabels L q) := by
  induction q with
  | zero => simpa using hv
  | succ q ih =>
    rw [nilCyc_succ, Module.End.mul_apply, ← dragLabels_succ]
    exact h.T_mem q (Nat.zero_le _) (by omega) _ _ (ih (by omega))

/-- Dots and crossings beyond the place `q` commute with a strand that moves there. -/
theorem commute_nilCyc (h : O.IsKLR Q 0 n) {q b : ℕ} (hq : q ≤ n) (hb : q < b) :
    Commute (nilCyc O.T q) (O.ev (X b)) ∧ (b < n → Commute (nilCyc O.T q) (O.T b)) :=
  ⟨nilCyc_mul_comm _ fun a _ => (h.T_dot a b (Nat.zero_le _) (by omega) (by omega) (by omega)).eq,
    fun hbn => nilCyc_mul_comm _ fun a _ => (h.T_comm a b (Nat.zero_le _) (by omega) hbn).eq⟩

/-- Moving a strand from the place `c` to `n`, one step first. -/
theorem nilCyc_sub (T : ℕ → Module.End k N) {c : ℕ} (hc : c < n) (v : N) :
    nilCyc (fun r => T (c + r)) (n - c) v =
      nilCyc (fun r => T (c + 1 + r)) (n - (c + 1)) (T c v) := by
  rw [show n - c = 1 + (n - (c + 1)) by omega, nilCyc_add, Module.End.mul_apply, nilCyc_succ,
    nilCyc_zero, mul_one]
  simp only [← add_assoc, add_zero]

/-- **Dots move through a passage.** -/
theorem ev_pass (h : O.IsKLR Q 0 n) {L : ℕ → I} {v : N} (hv : v ∈ O.state L)
    (hl : ∀ c, 1 ≤ c → c ≤ n → L c = L 0 → Leaves O n p c v) (f : MvPolynomial ℕ k) :
    O.ev f (pass O n p v) = pass O n p (O.ev (rename (dragLabels id n) f) v) := by
  have key : ∀ a ≤ n, ∀ f : MvPolynomial ℕ k,
      O.ev (X n ^ p) (nilCyc (fun r => O.T (a + r)) (n - a) (O.ev f (nilCyc O.T a v))) =
        pass O n p (O.ev (rename (dragLabels id a) f) v) := fun a => by
    induction a with
    | zero => simp [pass, rename_id]
    | succ a ih =>
      intro ha f
      have hu := nilCyc_mem h (Nat.le_of_succ_le ha) hv
      have hr : rename (dragLabels id a) (rename (Equiv.swap a (a + 1)) f) =
          rename (dragLabels id (a + 1)) f := by
        rw [rename_rename, dragLabels_succ]
      have h0 : dragLabels L a a = L 0 := by simp [dragLabels]
      have h1 : dragLabels L a (a + 1) = L (a + 1) := by simp [dragLabels]
      rw [nilCyc_succ, Module.End.mul_apply, ← hr, ← ih (by omega),
        nilCyc_sub O.T (c := a) (by omega)]
      by_cases hL : L (a + 1) = L 0
      · rw [h.ev_T_of_eq (Nat.zero_le _) (by omega) (h0.trans (hL.symm.trans h1.symm)) f hu,
          map_add, map_add, (hl (a + 1) (by omega) ha hL).map h ha
            (fun b hb => (commute_nilCyc h (q := a) (by omega) hb).1)
            (fun b hb => (commute_nilCyc h (q := a) (by omega) hb).2), add_zero]
      · rw [h.ev_T_of_ne (Nat.zero_le _) (by omega)
          (fun e => hL (h1.symm.trans (e.symm.trans h0))) f hu]
  have h2 := key n le_rfl f
  rwa [Nat.sub_self, nilCyc_zero, Module.End.one_apply, ← Module.End.mul_apply, ← map_mul, mul_comm,
    map_mul, Module.End.mul_apply] at h2

/-- **Crossings of strands of the box move through a passage.** -/
theorem T_pass (h : O.IsKLR Q 0 n) {L : ℕ → I} {v : N} (hv : v ∈ O.state L) {a : ℕ}
    (ha : a + 2 ≤ n) (hl : L (a + 2) = L 0 → Leaves O n p (a + 2) v) :
    O.T a (pass O n p v) = pass O n p (O.T (a + 1) v) := by
  have hu := nilCyc_mem h (by omega : a ≤ n) hv
  have h0 : dragLabels L a a = L 0 := by simp [dragLabels]
  have h2 : dragLabels L a (a + 2) = L (a + 2) := by
    rw [dragLabels, if_neg (by omega), if_neg (by omega)]
  obtain ⟨F, hF⟩ : ∃ F, F = O.ev (X n ^ p) * nilCyc (fun r => O.T (a + 2 + r)) (n - (a + 2)) :=
    ⟨_, rfl⟩
  have hc : ∀ w, O.T a (F w) = F (O.T a w) := LinearMap.congr_fun (show Commute (O.T a) F from by
    rw [hF, map_pow]
    exact ((h.T_dot a n (Nat.zero_le _) (by omega) (by omega) (by omega)).pow_right p).mul_right
      (nilCyc_mul_comm _ fun b hb =>
        (h.T_comm a (a + 2 + b) (Nat.zero_le _) (by omega) (by omega)).eq.symm).symm).eq
  have hs : ∀ w, pass O n p w = F (O.T (a + 1) (O.T a (nilCyc O.T a w))) := fun w => by
    have h3 := nilCyc_sub O.T (c := a) (n := n) (by omega) (nilCyc O.T a w)
    rw [nilCyc_sub O.T (c := a + 1) (by omega), ← Module.End.mul_apply _ (nilCyc O.T a),
      ← nilCyc_add, Nat.add_sub_cancel' (by omega)] at h3
    rw [pass, Module.End.mul_apply, h3, hF, Module.End.mul_apply]
  have hT := LinearMap.congr_fun ((commute_nilCyc h (q := a) (by omega) a.lt_succ_self).2
    (by omega)).eq v
  rw [Module.End.mul_apply, Module.End.mul_apply] at hT
  rw [hs, hs, hc, hT]
  by_cases hb : dragLabels L a a = dragLabels L a (a + 2) ∧
      dragLabels L a a ≠ dragLabels L a (a + 1)
  · have h4 := (hl (h2.symm.trans (hb.1.symm.trans h0))).map h ha
      (fun b hb => (commute_nilCyc h (q := a) (by omega) (by omega)).1)
      (fun b hb => (commute_nilCyc h (q := a) (by omega) (by omega)).2)
      (divDiff (Q (dragLabels L a a) (dragLabels L a (a + 1))) 1 (X a) (X (a + 1)) (X (a + 2)))
    rw [← Module.End.mul_apply (O.ev (X n ^ p)), ← hF] at h4
    rw [h.braid_corr a (Nat.zero_le _) (by omega) _ hb.1 hb.2 _ hu, map_add, h4, add_zero]
  · rw [h.braid a (Nat.zero_le _) (by omega) _ hb _ hu]

/-- A strand next to the one that passes may first move over some strands of the box. -/
theorem pass_nilCyc (h : O.IsKLR Q 0 n) {L : ℕ → I} {v : N} (hv : v ∈ O.state L)
    (hl : ∀ c, 2 ≤ c → c ≤ n → L c = L 0 → Leaves O n p c v) {r : ℕ} (hr : r < n) :
    pass O n p (nilCyc (fun a => O.T (1 + a)) r v) = nilCyc O.T r (pass O n p v) ∧
      ∃ L', nilCyc (fun a => O.T (1 + a)) r v ∈ O.state L' ∧ L' 0 = L 0 ∧ L' (r + 1) = L 1 ∧
        ∀ b, r + 1 < b → L' b = L b := by
  induction r with
  | zero => exact ⟨by simp, L, by simpa using hv, rfl, rfl, fun _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨h1, L', hu, h2, h3, h4⟩ := ih (by omega)
    have hG : ∀ b, r + 2 ≤ b → Commute (nilCyc (fun a => O.T (1 + a)) r) (O.ev (X b)) :=
      fun b hb => nilCyc_mul_comm _ fun a _ =>
        (h.T_dot (1 + a) b (Nat.zero_le _) (by omega) (by omega) (by omega)).eq
    have hG' : ∀ b, r + 2 ≤ b → b < n → Commute (nilCyc (fun a => O.T (1 + a)) r) (O.T b) :=
      fun b hb hbn => nilCyc_mul_comm _ fun a _ =>
        (h.T_comm (1 + a) b (Nat.zero_le _) (by omega) hbn).eq
    rw [nilCyc_succ, nilCyc_succ, Module.End.mul_apply, Module.End.mul_apply, ← h1, add_comm 1 r,
      T_pass h hu (by omega) fun e => (hl (r + 2) (by omega) (by omega)
        ((h4 _ (by omega)).symm.trans (e.trans h2))).map h (by omega) hG hG']
    refine ⟨rfl, _, h.T_mem (r + 1) (Nat.zero_le _) hr L' _ hu, ?_, ?_, fun b hb => ?_⟩
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), h2]
    · rw [Function.comp_apply, Equiv.swap_apply_right, h3]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        h4 b (by omega)]

/-- **Two strands that pass one after the other may cross before or after it.** -/
theorem T_pass_pass (h : O.IsKLR Q 0 (n + 1)) {L : ℕ → I} {v : N} (hv : v ∈ O.state L) {p q : ℕ}
    (hpq : L 0 = L 1 → p = q)
    (hl : ∀ c, 2 ≤ c → c ≤ n + 1 → L c = L 0 → Leaves O (n + 1) p c v) :
    O.T n (pass O n p (O.ev (X (n + 1) ^ q) (nilCyc (fun a => O.T (1 + a)) n v))) =
      pass O n q (O.ev (X (n + 1) ^ p) (nilCyc (fun a => O.T (1 + a)) n (O.T 0 v))) := by
  obtain ⟨h1, L', hw, h2, h3, -⟩ := pass_nilCyc h hv hl n.lt_succ_self
  have h4 : nilCyc (fun a => O.T (1 + a)) n (O.T 0 v) = nilCyc O.T (n + 1) v := by
    simpa using (nilCyc_sub O.T (c := 0) (n := n + 1) (by omega) v).symm
  have hcq : ∀ w, nilCyc O.T n (O.ev (X (n + 1) ^ q) w) = O.ev (X (n + 1) ^ q) (nilCyc O.T n w) :=
    fun w => by
      rw [map_pow]
      exact LinearMap.congr_fun
        ((commute_nilCyc h (q := n) (b := n + 1) (by omega) (by omega)).1.pow_right q).eq w
  have hu := nilCyc_mem h (q := n) (by omega) hw
  have h5 : dragLabels L' n n = L 0 := by simp [dragLabels, h2]
  have h6 : dragLabels L' n (n + 1) = L 1 := by simp [dragLabels, h3]
  have h7 : O.T n (O.ev (X n ^ p * X (n + 1) ^ q)
        (nilCyc O.T n (nilCyc (fun a => O.T (1 + a)) n v))) =
      O.ev (X n ^ q * X (n + 1) ^ p)
        (O.T n (nilCyc O.T n (nilCyc (fun a => O.T (1 + a)) n v))) := by
    by_cases hL : L 0 = L 1
    · rw [hpq hL, h.ev_T_of_invariant (Nat.zero_le _) n.lt_succ_self (h5.trans (hL.trans h6.symm))
        (by simp [mul_comm]) hu]
    · rw [h.ev_T_of_ne (Nat.zero_le _) n.lt_succ_self
        (fun e => hL (h5.symm.trans (e.trans h6))) _ hu]
      congr 2
      simp [mul_comm]
  rw [h4, pass, Module.End.mul_apply, hcq, ← Module.End.mul_apply (O.ev _), ← map_mul, h7, map_mul,
    Module.End.mul_apply, ← Module.End.mul_apply (O.T n), ← nilCyc_succ,
    ← Module.End.mul_apply (O.ev (X (n + 1) ^ p)), ← pass, h1, pass, pass, Module.End.mul_apply,
    Module.End.mul_apply]

end FurtherNotions.Webster
