/-
Dots and crossings of black strands acting on vectors with labelled states.
-/
import Canon.KLR.Algebra
import Canon.Lemmas.FloerLinks.Webster.CapCoherencePoly
import Canon.Lemmas.KLR.NilHeckeDrag
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Dots and crossings acting on states

The proof of Lemma 7.16 of Webster moves diagrams of black strands through a vector that the box
of a cap gives. Here a space of vectors has a submodule for each sequence of labels of the
strands, on which dots and crossings satisfy the relations of the Khovanov–Lauda–Rouquier
algebra. The file moves polynomials of dots through crossings and gives the identities of the
nilHecke relations that are used at a block of strands of one label.

## Main results

* `FloerLinks.Webster.StrandOps.IsKLR.ev_T_of_eq`,
  `FloerLinks.Webster.StrandOps.IsKLR.ev_T_of_ne`: a polynomial passes a crossing.
* `FloerLinks.Webster.StrandOps.IsKLR.apply_eval_nilCyc`,
  `FloerLinks.Webster.StrandOps.IsKLR.apply_eval_nilCycUp`: after a map that the crossings of
  a block kill, dots followed by the crossings of the block are divided differences.
-/

namespace FloerLinks.Webster

open KLRAlgebra Polynomial

variable {I : Type*} {k : Type*} [CommRing k] {N : Type*} [AddCommGroup N] [Module k N]

/-- Dots and crossings of strands in places `0, 1, 2, …` acting on a space of vectors, with the
vectors of each sequence of labels of the strands. -/
structure StrandOps (I k N : Type*) [CommRing k] [AddCommGroup N] [Module k N] where
  /-- The vectors with given labels of the strands. -/
  state : (ℕ → I) → Submodule k N
  /-- The action of the polynomials in the dots. -/
  ev : MvPolynomial ℕ k →ₐ[k] Module.End k N
  /-- The crossing of the strands in the places `a`, `a + 1`. -/
  T : ℕ → Module.End k N

variable (Q : I → I → MvPolynomial (Fin 2) k) (O : StrandOps I k N)

/-- The crossings of the places `lo, …, n` satisfy the relations of the
Khovanov–Lauda–Rouquier algebra on the vectors with given labels. -/
structure StrandOps.IsKLR (lo n : ℕ) : Prop where
  ev_mem : ∀ f L, ∀ v ∈ O.state L, O.ev f v ∈ O.state L
  T_mem : ∀ a, lo ≤ a → a < n → ∀ L, ∀ v ∈ O.state L, O.T a v ∈ O.state (L ∘ Equiv.swap a (a + 1))
  T_comm : ∀ a b, lo ≤ a → a + 1 < b → b < n → Commute (O.T a) (O.T b)
  T_dot : ∀ a b, lo ≤ a → a < n → b ≠ a → b ≠ a + 1 → Commute (O.T a) (O.ev (MvPolynomial.X b))
  dot_T_eq : ∀ a, lo ≤ a → a < n → ∀ L : ℕ → I, L a = L (a + 1) → ∀ v ∈ O.state L,
    O.ev (MvPolynomial.X a) (O.T a v) = O.T a (O.ev (MvPolynomial.X (a + 1)) v) + v ∧
      O.ev (MvPolynomial.X (a + 1)) (O.T a v) = O.T a (O.ev (MvPolynomial.X a) v) - v
  dot_T_ne : ∀ a, lo ≤ a → a < n → ∀ L : ℕ → I, L a ≠ L (a + 1) → ∀ v ∈ O.state L,
    O.ev (MvPolynomial.X a) (O.T a v) = O.T a (O.ev (MvPolynomial.X (a + 1)) v) ∧
      O.ev (MvPolynomial.X (a + 1)) (O.T a v) = O.T a (O.ev (MvPolynomial.X a) v)
  T_sq_eq : ∀ a, lo ≤ a → a < n → ∀ L : ℕ → I, L a = L (a + 1) → ∀ v ∈ O.state L,
    O.T a (O.T a v) = 0
  T_sq_ne : ∀ a, lo ≤ a → a < n → ∀ L : ℕ → I, L a ≠ L (a + 1) → ∀ v ∈ O.state L,
    O.T a (O.T a v) = O.ev (evalTwo (Q (L a) (L (a + 1))) 1 (MvPolynomial.X a)
      (MvPolynomial.X (a + 1))) v
  braid : ∀ a, lo ≤ a → a + 1 < n → ∀ L : ℕ → I,
    ¬(L a = L (a + 2) ∧ L a ≠ L (a + 1)) → ∀ v ∈ O.state L,
    O.T a (O.T (a + 1) (O.T a v)) = O.T (a + 1) (O.T a (O.T (a + 1) v))
  braid_corr : ∀ a, lo ≤ a → a + 1 < n → ∀ L : ℕ → I, L a = L (a + 2) → L a ≠ L (a + 1) →
    ∀ v ∈ O.state L, O.T a (O.T (a + 1) (O.T a v)) = O.T (a + 1) (O.T a (O.T (a + 1) v)) +
      O.ev (divDiff (Q (L a) (L (a + 1))) 1 (MvPolynomial.X a) (MvPolynomial.X (a + 1))
        (MvPolynomial.X (a + 2))) v

/-- A divided difference extends a quotient by a block to one more strand. -/
theorem demazure_eval_blockPoly {q j c : ℕ} (hcq : c < q) {F : (MvPolynomial ℕ k)[X]}
    (hF : F.map (MvPolynomial.rename (Equiv.swap (q + j) (q + j + 1))).toRingHom = F) :
    Soergel.demazure (q + j) (q + j + 1)
      ((F /ₘ blockPoly (Finset.Icc q (q + j))).eval (MvPolynomial.X c)) =
      (F /ₘ blockPoly (Finset.Icc q (q + j + 1))).eval (MvPolynomial.X c) := by
  have hs : (blockPoly (Finset.Ico q (q + j)) : (MvPolynomial ℕ k)[X]).map
      (MvPolynomial.rename (Equiv.swap (q + j) (q + j + 1))).toRingHom =
        blockPoly (Finset.Ico q (q + j)) := by
    rw [map_blockPoly]
    congr 1
    conv_rhs => rw [← Finset.image_id (s := Finset.Ico q (q + j))]
    refine Finset.image_congr fun r hr => ?_
    rw [Finset.coe_Ico, Set.mem_Ico] at hr
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h1 : (blockPoly (Finset.Icc q (q + j)) : (MvPolynomial ℕ k)[X]) =
      blockPoly (Finset.Ico q (q + j)) * (Polynomial.X - Polynomial.C (MvPolynomial.X (q + j))) := by
    rw [mul_comm, ← blockPoly_insert (by simp)]
    congr 1
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h2 : (blockPoly (Finset.Icc q (q + j + 1)) : (MvPolynomial ℕ k)[X]) =
      blockPoly (Finset.Ico q (q + j)) * ((Polynomial.X - Polynomial.C (MvPolynomial.X (q + j))) *
        (Polynomial.X - Polynomial.C (MvPolynomial.X (q + j + 1)))) := by
    rw [mul_left_comm, mul_comm (blockPoly _), ← blockPoly_insert (by simp),
      ← blockPoly_insert (by simp)]
    congr 1
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [h1, h2, ← divByMonic_divByMonic (monic_blockPoly _) (monic_X_sub_C _),
    demazure_eval_divByMonic (by omega) (by omega) (by omega)
      (by rw [map_divByMonic _ (monic_blockPoly _), hF, hs]),
    divByMonic_divByMonic (monic_blockPoly _) ((monic_X_sub_C _).mul (monic_X_sub_C _))]

namespace StrandOps

variable {Q} {O}

/-- The restriction of a crossing to the vectors with given labels, when it keeps them. -/
noncomputable def resT (O : StrandOps I k N) (L : ℕ → I) (p a : ℕ) :
    Module.End k (O.state L) :=
  open Classical in
  if h : ∀ v ∈ O.state L, O.T (p + a) v ∈ O.state L then (O.T (p + a)).restrict h else 0

/-- The restriction of a crossing is the crossing. -/
theorem coe_resT {L : ℕ → I} {p a : ℕ} (h : ∀ v ∈ O.state L, O.T (p + a) v ∈ O.state L)
    (v : O.state L) : (O.resT L p a v : N) = O.T (p + a) v := by
  rw [resT, dif_pos h, LinearMap.restrict_apply]

/-- The word `T (j - 1) ⋯ T 0` of restrictions. -/
theorem coe_nilCyc_resT {L : ℕ → I} {p j : ℕ}
    (h : ∀ a < j, ∀ v ∈ O.state L, O.T (p + a) v ∈ O.state L) (v : O.state L) :
    (nilCyc (O.resT L p) j v : N) = nilCyc (fun a => O.T (p + a)) j v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [nilCyc_succ, nilCyc_succ, Module.End.mul_apply, Module.End.mul_apply,
      coe_resT (h j (by omega)), ih fun a ha => h a (by omega)]

/-- The word `T 0 ⋯ T (j - 1)` of restrictions. -/
theorem coe_nilCycUp_resT {L : ℕ → I} {p j : ℕ}
    (h : ∀ a < j, ∀ v ∈ O.state L, O.T (p + a) v ∈ O.state L) (v : O.state L) :
    (nilCycUp (O.resT L p) j v : N) = nilCycUp (fun a => O.T (p + a)) j v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [nilCycUp_succ, nilCycUp_succ, Module.End.mul_apply, Module.End.mul_apply,
      ih fun a ha => h a (by omega), coe_resT (h j (by omega))]

/-- The longest word of restrictions. -/
theorem coe_nilLong_resT {L : ℕ → I} {p j : ℕ}
    (h : ∀ a, a + 1 < j → ∀ v ∈ O.state L, O.T (p + a) v ∈ O.state L) (v : O.state L) :
    (nilLong (O.resT L p) j v : N) = nilLong (fun a => O.T (p + a)) j v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [nilLong_succ, nilLong_succ, Module.End.mul_apply, Module.End.mul_apply,
      ih fun a ha => h a (by omega), coe_nilCyc_resT fun a ha => h a (by omega)]

/-- A map commutes with the polynomials in the variables whose dots it commutes with. -/
theorem commute_ev_of_supported {s : Set ℕ} {F : Module.End k N}
    (hF : ∀ b ∈ s, Commute F (O.ev (MvPolynomial.X b))) {f : MvPolynomial ℕ k}
    (hf : f ∈ MvPolynomial.supported k s) : Commute F (O.ev f) := by
  rw [MvPolynomial.supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hF b hb
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r F).symm
  | add x y _ _ hx hy => rw [map_add]; exact hx.add_right hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_right hy

namespace IsKLR

variable {lo n : ℕ} (h : O.IsKLR Q lo n)

include h

/-- A crossing of two strands of one label keeps their labels. -/
theorem T_mem_of_eq {a : ℕ} (ha : lo ≤ a) (ha' : a < n) {L : ℕ → I} (hL : L a = L (a + 1))
    {v : N} (hv : v ∈ O.state L) : O.T a v ∈ O.state L := by
  have h1 := h.T_mem a ha ha' L v hv
  have h2 : L ∘ Equiv.swap a (a + 1) = L := by
    funext r
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, hL]
    · rw [h4, hL]
    · rfl
  rwa [h2] at h1

/-- A polynomial passes the crossing of two strands of one label. -/
theorem ev_T_of_eq {a : ℕ} (ha : lo ≤ a) (ha' : a < n) {L : ℕ → I} (hL : L a = L (a + 1))
    (f : MvPolynomial ℕ k) {v : N} (hv : v ∈ O.state L) :
    O.ev f (O.T a v) = O.T a (O.ev (MvPolynomial.rename (Equiv.swap a (a + 1)) f) v) +
      O.ev (Soergel.demazure a (a + 1) f) v := by
  induction f using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [Soergel.demazure_of_invariant (by omega) (MvPolynomial.rename_C _ _), map_zero,
      LinearMap.zero_apply, add_zero, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp hv, hq hv]
    abel
  | mul_X p b hp =>
    have key : O.ev (MvPolynomial.X b) (O.T a v) =
        O.T a (O.ev (MvPolynomial.X (Equiv.swap a (a + 1) b)) v) +
          O.ev (Soergel.demazure a (a + 1) (MvPolynomial.X b)) v := by
      by_cases h1 : b = a
      · subst h1
        rw [Equiv.swap_apply_left, Soergel.demazure_X_left (by omega), map_one,
          Module.End.one_apply]
        exact (h.dot_T_eq b ha ha' L hL v hv).1
      by_cases h2 : b = a + 1
      · subst h2
        rw [Equiv.swap_apply_right, Soergel.demazure_X_right (by omega), map_neg, map_one,
          LinearMap.neg_apply, Module.End.one_apply, ← sub_eq_add_neg]
        exact (h.dot_T_eq a ha ha' L hL v hv).2
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Soergel.demazure_X_of_ne (by omega) h1 h2, map_zero,
        LinearMap.zero_apply, add_zero]
      exact (LinearMap.congr_fun (h.T_dot a b ha ha' h1 h2).eq v).symm
    rw [map_mul O.ev, Module.End.mul_apply, key, map_add, hp (h.ev_mem _ L v hv), mul_comm p,
      Soergel.demazure_mul (by omega) (MvPolynomial.X b) p]
    simp only [map_add, map_mul, MvPolynomial.rename_X, LinearMap.add_apply]
    rw [← map_mul O.ev _ (MvPolynomial.rename (Equiv.swap a (a + 1)) p),
      mul_comm _ (MvPolynomial.rename (Equiv.swap a (a + 1)) p),
      ← map_mul O.ev (Soergel.demazure a (a + 1) (MvPolynomial.X b : MvPolynomial ℕ k)) p,
      mul_comm _ p,
      ← map_mul O.ev (MvPolynomial.X (Equiv.swap a (a + 1) b) : MvPolynomial ℕ k),
      mul_comm (MvPolynomial.X (Equiv.swap a (a + 1) b) : MvPolynomial ℕ k)
        (Soergel.demazure a (a + 1) p)]
    simp only [map_mul, Module.End.mul_apply]
    abel

/-- A polynomial passes the crossing of two strands of different labels. -/
theorem ev_T_of_ne {a : ℕ} (ha : lo ≤ a) (ha' : a < n) {L : ℕ → I} (hL : L a ≠ L (a + 1))
    (f : MvPolynomial ℕ k) {v : N} (hv : v ∈ O.state L) :
    O.ev f (O.T a v) = O.T a (O.ev (MvPolynomial.rename (Equiv.swap a (a + 1)) f) v) := by
  induction f using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp hv, hq hv]
  | mul_X p b hp =>
    have key : O.ev (MvPolynomial.X b) (O.T a v) =
        O.T a (O.ev (MvPolynomial.X (Equiv.swap a (a + 1) b)) v) := by
      by_cases h1 : b = a
      · subst h1
        rw [Equiv.swap_apply_left]
        exact (h.dot_T_ne b ha ha' L hL v hv).1
      by_cases h2 : b = a + 1
      · subst h2
        rw [Equiv.swap_apply_right]
        exact (h.dot_T_ne a ha ha' L hL v hv).2
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact (LinearMap.congr_fun (h.T_dot a b ha ha' h1 h2).eq v).symm
    rw [map_mul O.ev, Module.End.mul_apply, key, hp (h.ev_mem _ L v hv)]
    simp only [map_mul, MvPolynomial.rename_X, Module.End.mul_apply]

/-- A polynomial invariant under an exchange commutes with that crossing of one label. -/
theorem ev_T_of_invariant {a : ℕ} (ha : lo ≤ a) (ha' : a < n) {L : ℕ → I}
    (hL : L a = L (a + 1)) {f : MvPolynomial ℕ k}
    (hf : MvPolynomial.rename (Equiv.swap a (a + 1)) f = f) {v : N} (hv : v ∈ O.state L) :
    O.ev f (O.T a v) = O.T a (O.ev f v) := by
  rw [h.ev_T_of_eq ha ha' hL f hv, hf, Soergel.demazure_of_invariant (by omega) hf, map_zero,
    LinearMap.zero_apply, add_zero]

/-- A map that kills the image of a crossing turns a polynomial before it into a divided
difference. -/
theorem apply_ev_T {M : Type*} [AddCommGroup M] [Module k M] (Lop : N →ₗ[k] M) {a : ℕ}
    (ha : lo ≤ a) (ha' : a < n) {L : ℕ → I} (hL : L a = L (a + 1))
    (hkill : ∀ w ∈ O.state L, Lop (O.T a w) = 0) (f : MvPolynomial ℕ k) {v : N}
    (hv : v ∈ O.state L) :
    Lop (O.ev f (O.T a v)) = Lop (O.ev (Soergel.demazure a (a + 1) f) v) := by
  rw [h.ev_T_of_eq ha ha' hL f hv, map_add, hkill _ (h.ev_mem _ L v hv), zero_add]

/-- The crossings of a block keep the labels. -/
theorem T_mem_block {q a : ℕ} (hq : lo ≤ q) (hn : q + a ≤ n) {i : I} {L : ℕ → I}
    (hc : ∀ r ≤ a, L (q + r) = i) : ∀ r < a, ∀ v ∈ O.state L, O.T (q + r) v ∈ O.state L :=
  fun r hr _ hv => h.T_mem_of_eq (by omega) (by omega)
    (by rw [hc r (by omega), add_assoc, hc (r + 1) (by omega)]) hv

/-- The restrictions to a block of one label satisfy the relations of the nilHecke ring. -/
theorem isNilHecke_resT {q a : ℕ} (hq : lo ≤ q) (hn : q + a ≤ n) {i : I} {L : ℕ → I}
    (hc : ∀ r ≤ a, L (q + r) = i) :
    IsNilHecke (fun r => (O.ev (MvPolynomial.X (q + r))).restrict (h.ev_mem _ L)) (O.resT L q)
      (a + 1) := by
  have hm := h.T_mem_block hq hn hc
  have heq : ∀ r, r < a → L (q + r) = L (q + r + 1) := fun r hr => by
    rw [hc r (by omega), add_assoc, hc (r + 1) (by omega)]
  refine ⟨fun r s hr hs => ?_, fun r hr => ?_, fun r s hrs hs => ?_,
    fun r s hr hs h1 h2 => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  all_goals refine LinearMap.ext fun v => Subtype.ext ?_
  · simp only [Module.End.mul_apply, LinearMap.restrict_apply]
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  · rw [Module.End.mul_apply, coe_resT (hm r (by omega)), coe_resT (hm r (by omega)),
      h.T_sq_eq _ (by omega) (by omega) L (heq r (by omega)) _ v.2]
    rfl
  · rw [Module.End.mul_apply, Module.End.mul_apply, coe_resT (hm r (by omega)),
      coe_resT (hm s (by omega)), coe_resT (hm s (by omega)), coe_resT (hm r (by omega))]
    exact LinearMap.congr_fun (h.T_comm (q + r) (q + s) (by omega) (by omega) (by omega)).eq v.1
  · simp only [Module.End.mul_apply, LinearMap.coe_restrict_apply,
      coe_resT (hm r (by omega))]
    exact LinearMap.congr_fun
      (h.T_dot (q + r) (q + s) (by omega) (by omega) (by omega) (by omega)).eq v.1
  · simp only [Module.End.mul_apply, LinearMap.add_apply, Submodule.coe_add,
      LinearMap.coe_restrict_apply, coe_resT (hm r (by omega)), Module.End.one_apply, ← add_assoc]
    rw [(h.dot_T_eq _ (by omega) (by omega) L (heq r (by omega)) v.1 v.2).2]
    abel
  · simp only [Module.End.mul_apply, LinearMap.add_apply, Submodule.coe_add,
      LinearMap.coe_restrict_apply, coe_resT (hm r (by omega)), Module.End.one_apply, ← add_assoc]
    exact (h.dot_T_eq _ (by omega) (by omega) L (heq r (by omega)) v.1 v.2).1
  · simp only [Module.End.mul_apply]
    rw [coe_resT (hm r (by omega)), coe_resT (hm (r + 1) (by omega)), coe_resT (hm r (by omega)),
      coe_resT (hm (r + 1) (by omega)), coe_resT (hm r (by omega)),
      coe_resT (hm (r + 1) (by omega))]
    simp only [← add_assoc]
    refine h.braid _ (by omega) (by omega) L (fun hb => hb.2 (heq r (by omega))) v.1 v.2

/-- The longest word of the upper part of a block, then the word that drags a strand across it,
kills the crossings of the block. -/
theorem long_cycUp_T_eq_zero {q a : ℕ} (hq : lo ≤ q) (hn : q + a ≤ n) {i : I} {L : ℕ → I}
    (hc : ∀ r ≤ a, L (q + r) = i) {r : ℕ} (hr : r < a) {v : N} (hv : v ∈ O.state L) :
    nilLong (fun s => O.T (q + 1 + s)) a (nilCycUp (fun s => O.T (q + s)) a (O.T (q + r) v)) =
      0 := by
  have hm := h.T_mem_block hq hn hc
  have hH := h.isNilHecke_resT hq hn hc
  have h1 : nilLong (fun s => O.resT L q (1 + s)) a * nilCycUp (O.resT L q) a * O.resT L q r =
      0 := by
    rcases Nat.lt_or_ge (r + 1) a with h2 | h2
    · have h4 := (hH.shift 1 (m := a) (by omega)).nilLong_mul_cross h2 le_rfl
      rw [mul_assoc, hH.nilCycUp_mul_cross h2 (by omega), ← mul_assoc, add_comm r 1, h4, zero_mul]
    · obtain rfl : a = r + 1 := by omega
      rw [nilCycUp_succ, mul_assoc, mul_assoc, hH.cross_sq r (by omega), mul_zero, mul_zero]
  have hs : (fun s => O.resT L q (1 + s)) = O.resT L (q + 1) := by
    funext s
    open Classical in
    exact congrArg (fun b => if h : ∀ w ∈ O.state L, O.T b w ∈ O.state L then (O.T b).restrict h
      else 0) (Nat.add_assoc q 1 s).symm
  rw [hs] at h1
  have hm1 : ∀ s, s + 1 < a → ∀ w ∈ O.state L, O.T (q + 1 + s) w ∈ O.state L := fun s hs w hw => by
    rw [add_assoc]; exact hm (1 + s) (by omega) w hw
  have h3 := congrArg (fun F : Module.End k (O.state L) => ((F ⟨v, hv⟩ : O.state L) : N)) h1
  simp only [Module.End.mul_apply] at h3
  rwa [coe_nilLong_resT hm1, coe_nilCycUp_resT hm, coe_resT (hm r hr)] at h3

/-- The longest word on a block of one label kills its crossings. -/
theorem long_T_eq_zero {q a : ℕ} (hq : lo ≤ q) (hn : q + a ≤ n) {i : I} {L : ℕ → I}
    (hc : ∀ r ≤ a, L (q + r) = i) {r : ℕ} (hr : r < a) {v : N} (hv : v ∈ O.state L) :
    nilLong (fun s => O.T (q + s)) (a + 1) (O.T (q + r) v) = 0 := by
  have hm := h.T_mem_block hq hn hc
  have h1 := (h.isNilHecke_resT hq hn hc).nilLong_mul_cross (m := a + 1) (a := r) (by omega)
    le_rfl
  have h3 := congrArg (fun F : Module.End k (O.state L) => ((F ⟨v, hv⟩ : O.state L) : N)) h1
  simp only [Module.End.mul_apply] at h3
  rwa [coe_nilLong_resT fun s hs => hm s (by omega), coe_resT (hm r hr)] at h3

/-- A strand dragged across a block of its label and back, by the braid relation. -/
theorem palindrome {q a : ℕ} (hq : lo ≤ q) (hn : q + a + 1 ≤ n) {i : I} {L : ℕ → I}
    (hc : ∀ r ≤ a + 1, L (q + r) = i) {v : N} (hv : v ∈ O.state L) :
    nilCycUp (fun s => O.T (q + s)) a (O.T (q + a) (nilCyc (fun s => O.T (q + s)) a v)) =
      nilCyc (fun s => O.T (q + 1 + s)) a
        (O.T q (nilCycUp (fun s => O.T (q + 1 + s)) a v)) := by
  induction a generalizing v with
  | zero => rfl
  | succ a ih =>
    have hm := h.T_mem_block hq (by omega : q + (a + 2) ≤ n) hc
    have hcyc : nilCyc (fun s => O.T (q + s)) a v ∈ O.state L := by
      have := coe_nilCyc_resT (j := a) (fun s hs => hm s (by omega)) ⟨v, hv⟩
      exact this ▸ (nilCyc (O.resT L q) a ⟨v, hv⟩).2
    have hH := h.isNilHecke_resT hq (by omega : q + (a + 2) ≤ n) hc
    have hc1 : ∀ w ∈ O.state L, nilCyc (fun s => O.T (q + s)) a (O.T (q + (a + 1)) w) =
        O.T (q + (a + 1)) (nilCyc (fun s => O.T (q + s)) a w) := fun w hw => by
      have h3 := congrArg (fun F : Module.End k (O.state L) => ((F ⟨w, hw⟩ : O.state L) : N))
        (hH.cross_mul_nilCyc (j := a) (b := a + 1) (by omega) (by omega))
      simp only [Module.End.mul_apply] at h3
      rw [coe_resT (hm (a + 1) (by omega)), coe_nilCyc_resT fun s hs => hm s (by omega),
        coe_nilCyc_resT fun s hs => hm s (by omega), coe_resT (hm (a + 1) (by omega))] at h3
      exact h3.symm
    have hu1 : ∀ w ∈ O.state L, nilCycUp (fun s => O.T (q + s)) a (O.T (q + (a + 1)) w) =
        O.T (q + (a + 1)) (nilCycUp (fun s => O.T (q + s)) a w) := fun w hw => by
      have h3 := congrArg (fun F : Module.End k (O.state L) => ((F ⟨w, hw⟩ : O.state L) : N))
        (nilCycUp_mul_comm (O.resT L q) (j := a) (z := O.resT L q (a + 1))
          fun c hc => hH.cross_comm c (a + 1) (by omega) (by omega))
      simp only [Module.End.mul_apply] at h3
      rwa [coe_resT (hm (a + 1) (by omega)), coe_nilCycUp_resT fun s hs => hm s (by omega),
        coe_nilCycUp_resT fun s hs => hm s (by omega), coe_resT (hm (a + 1) (by omega))] at h3
    have hstep : O.T (q + (a + 1)) (nilCyc (fun s => O.T (q + s)) a v) ∈ O.state L :=
      hm _ (by omega) _ hcyc
    rw [nilCycUp_succ, nilCyc_succ, nilCyc_succ, nilCycUp_succ]
    simp only [Module.End.mul_apply]
    rw [show q + (a + 1) = q + a + 1 from (add_assoc q a 1).symm,
      h.braid (q + a) (by omega) (by omega) L (fun hb => hb.2 (by
        rw [hc a (by omega), add_assoc, hc (a + 1) (by omega)])) _ hcyc,
      show q + a + 1 = q + (a + 1) from add_assoc q a 1,
      hu1 _ (hm a (by omega) _ hstep), ← hc1 _ hv,
      ih (by omega) (fun r hr => hc r (by omega)) (hm _ (by omega) _ hv)]
    simp only [show q + 1 + a = q + (a + 1) by omega]

/-- After a map that the crossings of a block kill, dots on its last strand followed by the
crossings that drag it across the block are a divided difference. -/
theorem apply_eval_nilCyc {M : Type*} [AddCommGroup M] [Module k M] (Lop : N →ₗ[k] M)
    {q j : ℕ} (hq : lo ≤ q) (hn : q + j ≤ n) {i : I} {L : ℕ → I}
    (hc : ∀ r ≤ j, L (q + r) = i)
    (hkill : ∀ r < j, ∀ w ∈ O.state L, Lop (O.T (q + r) w) = 0) {G : (MvPolynomial ℕ k)[X]}
    (hG : ∀ r < j, G.map (MvPolynomial.rename (Equiv.swap (q + r) (q + r + 1))).toRingHom = G)
    {v : N} (hv : v ∈ O.state L) :
    Lop (O.ev (G.eval (MvPolynomial.X (q + j))) (nilCyc (fun r => O.T (q + r)) j v)) =
      Lop (O.ev ((-1) ^ j *
        (G /ₘ blockPoly (Finset.Icc (q + 1) (q + j))).eval (MvPolynomial.X q)) v) := by
  induction j generalizing G v with
  | zero => simp [blockPoly]
  | succ j ih =>
    have hm := h.T_mem_block hq hn hc
    have hw : nilCyc (fun r => O.T (q + r)) j v ∈ O.state L := by
      have := coe_nilCyc_resT (j := j) (fun s hs => hm s (by omega)) ⟨v, hv⟩
      exact this ▸ (nilCyc (O.resT L q) j ⟨v, hv⟩).2
    have hG' := hG j (by omega)
    rw [nilCyc_succ, Module.End.mul_apply, h.apply_ev_T Lop (by omega) (by omega)
      (by rw [hc j (by omega), add_assoc, hc (j + 1) (by omega)]) (hkill j (by omega)) _ hw,
      show q + (j + 1) = q + j + 1 from (add_assoc q j 1).symm,
      demazure_eval (by omega) hG', ← eval_neg,
      ih (by omega) (fun r hr => hc r (by omega)) (fun r hr => hkill r (by omega)) ?_ hv]
    · rw [show Finset.Icc (q + 1) (q + j + 1) = insert (q + j + 1) (Finset.Icc (q + 1) (q + j)) by
          ext; simp; omega, blockPoly_insert (by simp),
        ← divByMonic_divByMonic (monic_X_sub_C _) (monic_blockPoly _)]
      congr 3
      rw [← divMonicHom_apply (monic_blockPoly _) (-_), map_neg, divMonicHom_apply, eval_neg,
        pow_succ]
      ring
    · intro r hr
      rw [Polynomial.map_neg, map_divByMonic _ (monic_X_sub_C _), hG r (by omega),
        Polynomial.map_sub, map_X, map_C]
      congr 3
      refine congrArg C ?_
      show MvPolynomial.rename _ (MvPolynomial.X _) = _
      rw [MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- After a map that the crossings of a block kill, a quotient by the first strand followed by
the crossings that drag it to the end of the block is the quotient by the whole block. -/
theorem apply_eval_nilCycUp {M : Type*} [AddCommGroup M] [Module k M] (Lop : N →ₗ[k] M)
    {q j c : ℕ} (hq : lo ≤ q) (hn : q + j ≤ n) (hcq : c < q) {i : I} {L : ℕ → I}
    (hc : ∀ r ≤ j, L (q + r) = i)
    (hkill : ∀ r < j, ∀ w ∈ O.state L, Lop (O.T (q + r) w) = 0) {F : (MvPolynomial ℕ k)[X]}
    (hF : ∀ r < j, F.map (MvPolynomial.rename (Equiv.swap (q + r) (q + r + 1))).toRingHom = F)
    {v : N} (hv : v ∈ O.state L) :
    Lop (O.ev ((F /ₘ (Polynomial.X - Polynomial.C (MvPolynomial.X q))).eval (MvPolynomial.X c))
      (nilCycUp (fun r => O.T (q + r)) j v)) =
      Lop (O.ev ((F /ₘ blockPoly (Finset.Icc q (q + j))).eval (MvPolynomial.X c)) v) := by
  induction j generalizing v with
  | zero => simp [blockPoly, nilCycUp]
  | succ j ih =>
    have hm := h.T_mem_block hq hn hc
    rw [nilCycUp_succ, Module.End.mul_apply, ih (by omega) (fun r hr => hc r (by omega))
      (fun r hr => hkill r (by omega)) (fun r hr => hF r (by omega)) (hm j (by omega) v hv),
      h.apply_ev_T Lop (by omega) (by omega)
        (by rw [hc j (by omega), add_assoc, hc (j + 1) (by omega)]) (hkill j (by omega)) _ hv,
      demazure_eval_blockPoly hcq (hF j (by omega))]
    rfl

end IsKLR

end StrandOps

end FloerLinks.Webster
