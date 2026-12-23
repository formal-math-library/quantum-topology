/-
A strand that passes a block of strands of its own label under a cap.
-/
import Canon.Lemmas.FloerLinks.Webster.CapCoherencePass

/-!
# A block of the label of the strand

A black strand that goes under a cap and back meets the blocks of the box. At a block
`i^(a)` of its own label `i`, followed by the longest crossing of that block, the map `P` of
`FloerLinks.Webster.Passes` becomes `(-1) ^ a` times the division by `∏ (u - x_b)` over the
block, before and after `P`.

## Main results

* `FloerLinks.Webster.Passes.block`: the step of the induction at such a block.
-/

namespace FloerLinks.Webster

open KLRAlgebra Polynomial

variable {I : Type*} {k : Type*} [CommRing k]

section Polys

/-- An exchange of two neighbours in an interval keeps its product. -/
theorem map_blockPoly_Icc {p m a : ℕ} (h : (p ≤ a ∧ a + 1 ≤ m) ∨ a + 1 < p ∨ m < a) :
    (blockPoly (Finset.Icc p m) : (MvPolynomial ℕ k)[X]).map
      (MvPolynomial.rename (Equiv.swap a (a + 1))).toRingHom = blockPoly (Finset.Icc p m) := by
  rw [map_blockPoly]
  congr 1
  ext r
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro hr
    refine ⟨Equiv.swap a (a + 1) r, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- Quotients by products over variables of `s` have coefficients in these variables. -/
theorem coeff_divByMonic_blockPoly_mem {s : Set ℕ} {t : Finset ℕ} (ht : ↑t ⊆ s)
    {F : (MvPolynomial ℕ k)[X]} (hF : ∀ m, F.coeff m ∈ MvPolynomial.supported k s) (m : ℕ) :
    (F /ₘ blockPoly t).coeff m ∈ MvPolynomial.supported k s := by
  classical
  induction t using Finset.induction_on generalizing F m with
  | empty => simpa [blockPoly] using hF m
  | insert b t hb ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at ht
    rw [blockPoly_insert hb, ← divByMonic_divByMonic (monic_X_sub_C _) (monic_blockPoly t)]
    exact ih ht.2 (fun m' => coeff_divByMonic_mem_supported hF ht.1 m') m

/-- A quotient of a power by an interval, at the strand before it, is invariant under the
exchanges of that strand and the interval. -/
theorem rename_eval_divByMonic_blockPoly {q b r : ℕ} (hr : r ≤ b) (j : ℕ) :
    MvPolynomial.rename (Equiv.swap (q + r) (q + r + 1))
      (((X ^ j : (MvPolynomial ℕ k)[X]) /ₘ blockPoly (Finset.Icc (q + 1) (q + (b + 1)))).eval
        (MvPolynomial.X q)) =
      ((X ^ j : (MvPolynomial ℕ k)[X]) /ₘ blockPoly (Finset.Icc (q + 1) (q + (b + 1)))).eval
        (MvPolynomial.X q) := by
  rcases r with _ | r
  · have h1 : Finset.Icc (q + 1) (q + (b + 1)) =
        insert (q + 1) (Finset.Icc (q + 2) (q + (b + 1))) := by
      ext; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    set H : (MvPolynomial ℕ k)[X] := X ^ j /ₘ blockPoly (Finset.Icc (q + 2) (q + (b + 1))) with hH
    have hHinv : H.map (MvPolynomial.rename (Equiv.swap q (q + 1))).toRingHom = H := by
      rw [hH, map_divByMonic _ (monic_blockPoly _), Polynomial.map_pow, map_X,
        map_blockPoly_Icc (Or.inr (Or.inl (by omega)))]
    have h2 : ((X ^ j : (MvPolynomial ℕ k)[X]) /ₘ
        blockPoly (Finset.Icc (q + 1) (q + (b + 1)))).eval (MvPolynomial.X q) =
          -Soergel.demazure q (q + 1) (H.eval (MvPolynomial.X (q + 1))) := by
      rw [demazure_eval (by omega) hHinv, neg_neg, h1, blockPoly_insert (by simp),
        mul_comm (X - C _), ← divByMonic_divByMonic (monic_blockPoly _) (monic_X_sub_C _), hH]
    rw [show q + 0 = q from rfl, h2, map_neg, Soergel.rename_swap_demazure (by omega)]
  · rw [rename_eval, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      map_divByMonic _ (monic_blockPoly _), Polynomial.map_pow, map_X,
      map_blockPoly_Icc (Or.inl ⟨by omega, by omega⟩)]

end Polys

variable {N₀ N₁ : Type*} [AddCommGroup N₀] [Module k N₀] [AddCommGroup N₁] [Module k N₁]
  {Q : I → I → MvPolynomial (Fin 2) k} {O₀ : StrandOps I k N₀} {O₁ : StrandOps I k N₁}
  {U : N₀ →ₗ[k] N₁} {D : N₁ →ₗ[k] N₀} {μ : I → ℕ} {n : ℕ}

namespace StrandOps.IsKLR

variable {O : StrandOps I k N₀} {lo : ℕ} (h : O.IsKLR Q lo n)

include h

/-- The word that drags a strand up across a block keeps the labels. -/
theorem nilCycUp_mem {p b : ℕ} (hp : lo ≤ p) (hn : p + b ≤ n) {i : I} {L : ℕ → I}
    (hc : ∀ r ≤ b, L (p + r) = i) {v : N₀} (hv : v ∈ O.state L) :
    nilCycUp (fun r => O.T (p + r)) b v ∈ O.state L :=
  coe_nilCycUp_resT (h.T_mem_block hp hn hc) ⟨v, hv⟩ ▸
    (nilCycUp (O.resT L p) b ⟨v, hv⟩).2

/-- A polynomial invariant under the exchanges of a block commutes with the word that drags a
strand across it. -/
theorem ev_nilCycUp_of_invariant {p b : ℕ} (hp : lo ≤ p) (hn : p + b ≤ n) {i : I} {L : ℕ → I}
    (hc : ∀ r ≤ b, L (p + r) = i) {f : MvPolynomial ℕ k}
    (hf : ∀ r < b, MvPolynomial.rename (Equiv.swap (p + r) (p + r + 1)) f = f) {v : N₀}
    (hv : v ∈ O.state L) :
    nilCycUp (fun r => O.T (p + r)) b (O.ev f v) =
      O.ev f (nilCycUp (fun r => O.T (p + r)) b v) := by
  induction b generalizing v with
  | zero => rfl
  | succ b ih =>
    have heq : L (p + b) = L (p + b + 1) := by
      rw [hc b (by omega), add_assoc, hc (b + 1) le_rfl]
    rw [nilCycUp_succ, Module.End.mul_apply, Module.End.mul_apply,
      ← h.ev_T_of_invariant (by omega) (by omega) heq (hf b (by omega)) hv,
      ih (by omega) (fun r hr => hc r (by omega)) (fun r hr => hf r (by omega))
        (h.T_mem_of_eq (by omega) (by omega) heq hv)]

end StrandOps.IsKLR

namespace Passes

variable {pre : ℕ → I} {q : ℕ} {W : Module.End k N₀}
  {P : (MvPolynomial ℕ k)[X] →ₗ[MvPolynomial ℕ k] (MvPolynomial ℕ k)[X]}

/-- A block of the label of the strand: `P` becomes `(-1) ^ a` times itself between two divisions
by the block. -/
theorem block (hP : Passes O₀ O₁ U D n pre q W P) (h : IsPassSetting Q O₀ O₁ U D μ n)
    {e : ℤ} {c : MvPolynomial ℕ k} (hpm : IsPassMap e c P) {b : ℕ} (he : e ≤ (b + 1 : ℕ))
    (hb : q + (b + 1) ≤ n) (hlab : ∀ r ≤ b, pre (q + 1 + r) = pre 0) :
    Passes O₀ O₁ U D n pre (q + (b + 1)) (W * nilLong (fun r => O₀.T (q + 1 + r)) (b + 1))
      ((-1 : MvPolynomial ℕ k) ^ (b + 1) •
        (divMonicHom (monic_blockPoly (Finset.Icc (q + 1) (q + (b + 1)))) ∘ₗ P ∘ₗ
          divMonicHom (monic_blockPoly (Finset.Icc (q + 1) (q + (b + 1)))))) := by
  set bp : (MvPolynomial ℕ k)[X] := blockPoly (Finset.Icc (q + 1) (q + (b + 1))) with hbp
  set Wb₀ := nilLong (fun r => O₀.T (q + 1 + r)) (b + 1) with hWb₀
  set Wb₁ := nilLong (fun r => O₁.T (q + 1 + r)) (b + 1) with hWb₁
  have hWW : Commute W Wb₀ :=
    rel_nilLong (r := fun _ X => Commute W X) (T := fun _ => (0 : k)) (Commute.one_right _)
      (fun _ _ _ _ h1 h2 => h1.mul_right h2) fun r hr => hP.commute_T h (by omega) (by omega)
  have hmid : ∀ F, middle O₁ U D q (Wb₁ * F) = Wb₀ * middle O₁ U D q F :=
    rel_nilLong (r := fun X Y => ∀ F, middle O₁ U D q (X * F) = Y * middle O₁ U D q F)
      (by simp) (fun a a' x x' h1 h2 F => by rw [mul_assoc, h1, h2, mul_assoc])
      fun r hr F => h.middle_T_mul (by omega) (by omega) F
  have hlast : ∀ r ≤ b + 1, ∀ L : ℕ → I, (∀ s ≤ q + (b + 1), L s = pre s) →
      dragLabels L q (q + r) = pre 0 := fun r hr L hL => by
    rcases r with _ | r
    · simp [dragLabels, hL 0 (Nat.zero_le _)]
    · rw [dragLabels, if_neg (by omega), if_neg (by omega), hL _ (by omega),
        show q + (r + 1) = q + 1 + r by omega, hlab r (by omega)]
  have hconst : ∀ r ≤ b, ∀ L : ℕ → I, (∀ s ≤ q + (b + 1), L s = pre s) →
      L (q + 1 + r) = pre 0 := fun r hr L hL => by rw [hL _ (by omega), hlab r hr]
  refine ⟨?_, fun a ha F => ?_, fun L hL v hv j => ?_, fun hq1 L hL hL1 v hv => ?_⟩
  · refine Subalgebra.mul_mem _ (Algebra.adjoin_mono (Set.image_mono
      (show {a | 1 ≤ a ∧ a < q ∧ pre a = pre 0 ∧ pre (a + 1) = pre 0} ⊆
        {a | 1 ≤ a ∧ a < q + (b + 1) ∧ pre a = pre 0 ∧ pre (a + 1) = pre 0} from
        fun a ha => ⟨ha.1, Nat.lt_add_right _ ha.2.1, ha.2.2⟩)) hP.mem_adjoin) ?_
    refine rel_nilLong (r := fun _ X => X ∈ Algebra.adjoin k (O₀.T ''
      {a | 1 ≤ a ∧ a < q + (b + 1) ∧ pre a = pre 0 ∧ pre (a + 1) = pre 0}))
      (T := fun _ => (0 : k)) (Subalgebra.one_mem _)
      (fun _ _ _ _ h1 h2 => Subalgebra.mul_mem _ h1 h2) fun r hr => ?_
    exact Algebra.subset_adjoin ⟨q + 1 + r,
      ⟨by omega, by omega, hlab r (by omega), by rw [add_assoc]; exact hlab (r + 1) (by omega)⟩,
      rfl⟩
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, divMonicHom_apply]
    rw [smul_eq_C_mul, smul_eq_C_mul, Polynomial.map_mul, map_C,
      map_divByMonic _ (monic_blockPoly _), hP.map_swap a (by omega),
      map_divByMonic _ (monic_blockPoly _), map_blockPoly_Icc (Or.inr (Or.inr (by omega)))]
    simp
  · have hLq : ∀ r ≤ q, L r = pre r := fun r hr => hL r (by omega)
    have hL1 : L (q + 1) = pre 0 := by simpa using hconst 0 (Nat.zero_le b) L hL
    set Up₀ := nilCycUp (fun r => O₀.T (q + 1 + r)) b with hUp₀
    set Up₁ := nilCycUp (fun r => O₁.T (q + 1 + r)) b with hUp₁
    set F : (MvPolynomial ℕ k)[X] := C ((-1 : MvPolynomial ℕ k) ^ (b + 1)) * (X ^ j /ₘ bp) with hF
    have hFmem : ∀ m, F.coeff m ∈ MvPolynomial.supported k (Set.Ioi q) := fun m => by
      rw [hF, coeff_C_mul]
      refine Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) ?_
      refine coeff_divByMonic_blockPoly_mem (fun c hc => ?_) (fun m' => ?_) m
      · rw [Finset.coe_Icc, Set.mem_Icc] at hc
        exact Set.mem_Ioi.2 (by omega)
      · rw [coeff_X_pow]
        split_ifs <;> simp
    have hmid' : ∀ G, middle O₁ U D q (G * Up₁) = middle O₁ U D q G * Up₀ :=
      rel_nilCycUp (r := fun X Y => ∀ G, middle O₁ U D q (G * X) = middle O₁ U D q G * Y)
        (by simp) (fun a a' x x' h1 h2 G => by rw [← mul_assoc, h2, h1, mul_assoc])
        fun r hr G => h.middle_mul_T (by omega) (by omega) G
    have hv' : Up₀ v ∈ O₀.state L :=
      h.klr₀.nilCycUp_mem (by omega) (by omega) (fun r hr => hconst r hr L hL) hv
    rw [Module.End.mul_apply, Module.End.mul_apply, middle_add,
      ← Module.End.mul_apply Wb₀, ← hmid, h.middle_congr (by omega) hv
        (G := Wb₁ * (O₁.ev (F.eval (MvPolynomial.X q)) * O₁.T q * Up₁)) fun u hu => ?_]
    · rw [hmid, hmid', Module.End.mul_apply, Module.End.mul_apply,
        ← Module.End.mul_apply W Wb₀, hWW.eq, Module.End.mul_apply,
        hP.cross_eval h hpm (by omega) hLq hL1 hv' hFmem,
        ← Module.End.mul_apply Wb₀ W, ← hWW.eq, Module.End.mul_apply, hUp₀,
        h.klr₀.apply_eval_nilCycUp Wb₀ (by omega) (by omega) (by omega)
          (fun r hr => hconst r hr L hL)
          (fun r hr w hw => h.klr₀.long_T_eq_zero (by omega) (by omega)
            (fun s hs => hconst s hs L hL) hr hw) ?_ hv]
      · simp only [LinearMap.smul_apply, LinearMap.comp_apply, divMonicHom_apply]
        rw [hF, hbp, ← smul_eq_C_mul, map_smul, ← divMonicHom_apply (monic_blockPoly _), map_smul,
          divMonicHom_apply, show q + (b + 1) = q + 1 + b by omega]
      · intro r hr
        rw [hP.map_swap _ (by omega), hF, hbp, Polynomial.map_mul, map_C,
          map_divByMonic _ (monic_blockPoly _), Polynomial.map_pow, map_X,
          map_blockPoly_Icc (Or.inl ⟨by omega, by omega⟩)]
        simp
    · have hc : ∀ r ≤ b + 1, dragLabels L q (q + r) = pre 0 := fun r hr => hlast r hr L hL
      have hlab' : dragLabels L q q = dragLabels L q (q + 1) :=
        (hc 0 (Nat.zero_le _)).trans (hc 1 (by omega)).symm
      have hc' : ∀ r ≤ b, dragLabels L q (q + 1 + r) = pre 0 := fun r hr => by
        rw [add_assoc]; exact hc (1 + r) (by omega)
      have hFe : F.eval (MvPolynomial.X q) =
          (-1) ^ (b + 1) * (X ^ j /ₘ bp).eval (MvPolynomial.X q) := by
        rw [hF, eval_mul, eval_C]
      have hinv : ∀ r ≤ b, MvPolynomial.rename (Equiv.swap (q + r) (q + r + 1))
          (F.eval (MvPolynomial.X q)) = F.eval (MvPolynomial.X q) := fun r hr => by
        rw [hFe, map_mul, rename_eval_divByMonic_blockPoly hr, map_pow, map_neg, map_one]
      have hsplit : nilCycUp (fun r => O₁.T (q + r)) (b + 1) = O₁.T q * Up₁ := by
        rw [nilCycUp_succ', hUp₁]
        simp only [add_assoc, add_zero]
      have key := h.klr₁.apply_eval_nilCyc
        (Wb₁ * nilCycUp (fun r => O₁.T (q + r)) (b + 1)) (Nat.zero_le q) (by omega) hc
        (fun r hr w hw => h.klr₁.long_cycUp_T_eq_zero (Nat.zero_le q) (by omega) hc hr hw)
        (G := X ^ j) (fun r _ => by simp) hu
      rw [eval_pow, eval_X, ← hbp, ← hFe] at key
      simp only [Module.End.mul_apply] at key ⊢
      rw [key, hsplit, Module.End.mul_apply, h.klr₁.ev_nilCycUp_of_invariant (Nat.zero_le _)
        (by omega) hc' (fun r hr => by
          rw [show q + 1 + r = q + (r + 1) by omega]; exact hinv (r + 1) (by omega)) hu,
        h.klr₁.ev_T_of_invariant (Nat.zero_le q) (by omega) hlab'
          (by simpa using hinv 0 (Nat.zero_le b))
          (h.klr₁.nilCycUp_mem (Nat.zero_le _) (by omega) hc' hu)]
  · have hLq : ∀ r ≤ q, L r = pre r := fun r hr => hL r (by omega)
    have hLc : ∀ r ≤ b + 1, L (q + 1 + r) = pre 0 := fun r hr => by
      rcases Nat.lt_or_ge r (b + 1) with hr' | hr'
      · exact hconst r (by omega) L hL
      · rw [show q + 1 + r = q + (b + 1) + 1 by omega, hL1]
    set Up₀ := nilCycUp (fun r => O₀.T (q + 1 + r)) (b + 1) with hUp₀
    set Cyc₀ := nilCyc (fun r => O₀.T (q + 1 + r)) (b + 1) with hCyc₀
    set Cyc₁ := nilCyc (fun r => O₁.T (q + 1 + r)) (b + 1) with hCyc₁
    set Up₁ := nilCycUp (fun r => O₁.T (q + 1 + r)) (b + 1) with hUp₁
    have hmidC : ∀ G, middle O₁ U D q (Cyc₁ * G) = Cyc₀ * middle O₁ U D q G :=
      rel_nilCyc (r := fun X Y => ∀ G, middle O₁ U D q (X * G) = Y * middle O₁ U D q G)
        (by simp) (fun a a' x x' h1 h2 G => by rw [mul_assoc, h1, h2, mul_assoc])
        fun r hr G => h.middle_T_mul (by omega) (by omega) G
    have hmidU : ∀ G, middle O₁ U D q (G * Up₁) = middle O₁ U D q G * Up₀ :=
      rel_nilCycUp (r := fun X Y => ∀ G, middle O₁ U D q (G * X) = middle O₁ U D q G * Y)
        (by simp) (fun a a' x x' h1 h2 G => by rw [← mul_assoc, h2, h1, mul_assoc])
        fun r hr G => h.middle_mul_T (by omega) (by omega) G
    have hWC : Commute W (Wb₀ * Cyc₀) := hWW.mul_right
      (rel_nilCyc (r := fun _ X => Commute W X) (T := fun _ => (0 : k)) (Commute.one_right _)
        (fun _ _ _ _ h1 h2 => h1.mul_right h2) fun r hr => hP.commute_T h (by omega) (by omega))
    have hv' : Up₀ v ∈ O₀.state L :=
      h.klr₀.nilCycUp_mem (by omega) (by omega) hLc hv
    rw [Module.End.mul_apply, Module.End.mul_apply, middle_add,
      ← Module.End.mul_apply Wb₀, ← hmid, h.middle_congr (by omega) hv
        (G := Wb₁ * (Cyc₁ * (O₁.T q * Up₁))) fun u hu => ?_]
    · rw [hmid, hmidC, hmidU]
      simp only [Module.End.mul_apply]
      rw [← Module.End.mul_apply Wb₀ Cyc₀, ← Module.End.mul_apply W (Wb₀ * Cyc₀), hWC.eq, Module.End.mul_apply,
        hP.cross (by omega) L hLq (by simpa using hLc 0 (Nat.zero_le _)) _ hv',
        ← Module.End.mul_apply (Wb₀ * Cyc₀) W, ← hWC.eq, Module.End.mul_apply, hUp₀,
        hWb₀, hCyc₀, ← nilLong_succ,
        h.klr₀.apply_eval_nilCycUp _ (by omega) (by omega) (by omega) hLc
          (fun r hr w hw => h.klr₀.long_T_eq_zero (by omega) (by omega) hLc hr hw)
          (fun r hr => by rw [hP.map_swap _ (by omega), Polynomial.map_one]) hv]
      rcases subsingleton_or_nontrivial k with hk | hk
      · simp [Subsingleton.elim (_ : (MvPolynomial ℕ k)[X]) 0]
      have h1 : (1 : (MvPolynomial ℕ k)[X]) /ₘ bp = 0 := by
        rw [divByMonic_eq_zero_iff (monic_blockPoly _), degree_one,
          degree_eq_natDegree (monic_blockPoly _).ne_zero, natDegree_blockPoly, Nat.card_Icc]
        exact_mod_cast (by omega : 0 < q + (b + 1) + 1 - (q + 1))
      have h2 : P 1 /ₘ blockPoly (Finset.Icc (q + 1) (q + 1 + (b + 1))) = 0 := by
        rw [divByMonic_eq_zero_iff (monic_blockPoly _)]
        refine lt_of_le_of_lt degree_le_natDegree ?_
        rw [degree_eq_natDegree (monic_blockPoly _).ne_zero, natDegree_blockPoly, Nat.card_Icc]
        have h3 := hpm.natDegree_map_le (F := 1) (d := 0) (e := b + 1) natDegree_one.le
          (by simpa using he)
        exact_mod_cast (by omega : (P 1).natDegree < q + 1 + (b + 1) + 1 - (q + 1))
      simp [h2, hbp ▸ h1]
    · simp only [Module.End.mul_apply]
      have hd : ∀ r ≤ b + 2, dragLabels L q (q + r) = pre 0 := fun r hr => by
        rcases Nat.lt_or_ge r (b + 2) with hr' | hr'
        · exact hlast r (by omega) L hL
        · rw [dragLabels, if_neg (by omega), if_neg (by omega),
            show q + r = q + 1 + (b + 1) by omega, hLc (b + 1) le_rfl]
      rw [h.klr₁.palindrome (Nat.zero_le q) (by omega) hd hu, hUp₁, hCyc₁]

end Passes

end FloerLinks.Webster
