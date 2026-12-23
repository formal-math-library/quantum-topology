/-
The symmetrically coloured invariants of the figure-eight knot.
-/
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightStates
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilMinimal
import Canon.Lemmas.Homfly.SymmetricColoured.ValueFormula
import Canon.Lemmas.QuantumInvariant.LongKnotAction

/-!
# The values of the figure-eight knot

For `sl_N`, `N = d + 2`, the invariant of the figure-eight knot coloured by `S^n` is the scalar of
the long knot times the quantum dimension.  The partial trace over the last strand of the word
commutes with the quantum group, so its diagonal entry with the highest monomial on the cut strand
depends on the other monomial only through its number of boxes of the colour `0`, and may be
computed at a corner monomial.  The sum over the states is then the cyclotomic sum, and by
interpolation the invariants are `Homfly.SymColour.figureEightSeq`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.isSatelliteValue_figureEight`: the values;
* `Homfly.SymColour.eq_figureEightSeq`: the invariants of the figure-eight knot;
* `Homfly.SymColour.existsUnique_isSymmetricColouredHomfly_figureEight`: existence and uniqueness.
-/

noncomputable section

open Finset MelvinMorton QHolonomic QuantumGroup QuantumInvariant
open QuantumGroup.CartanDatum SiteMatrix
open scoped Manifold

/-- The figure-eight knot with framing `0` is the framed closure of `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁`. -/
theorem Braid.isFramedClosure_figureEight :
    Braid.IsFramedClosure Homfly.SymColour.figureEightWord
      (⟨Knot.figureEight.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => ReshetikhinTuraev.Component.mk _ 0) := by
  obtain ⟨w', L', hw, hL', hiso⟩ := Braid.ClosedBraid.isClosure_mk_figureEightWord_inv
  obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_of_mk_eq hw
  obtain ⟨f, hf⟩ := hL''
  refine ⟨f, L'', hf, (Knot.Link.IsotopicB.toSphere (hiso'.symm.trans hiso)).symm, fun c => ?_,
    fun c => ?_⟩
  · have h : ∀ k : Fin 3, ReshetikhinTuraev.Component.mk Homfly.SymColour.figureEightWord k =
        ReshetikhinTuraev.Component.mk _ 0 := by decide
    exact (h (f c)).symm
  · have hl : ReshetikhinTuraev.linkingMatrix Homfly.SymColour.figureEightWord =
        Matrix.of fun _ _ => 0 := by decide
    rw [hl]
    rfl

namespace Homfly.SymColour

variable {K : Type*} [Field K] {m n : ℕ} {s : Kˣ}

/-- The exponent of `K_{-2ρ}` on a monomial. -/
theorem sum_neg_twoRho_mul_monoWeight (y : Mono m n) :
    ∑ i, (-(typeA m).twoRho) i * (((typeA m).d i : ℤ) * monoWeight m y.vec i) =
      2 * (pathWeight y.1 : ℤ) - m * n := by
  set c : Fin (m + 1) → ℤ := fun j => y.1 (j : ℕ) with hc
  have hw : monoWeight m y.vec = typeAWeight m c := rfl
  set F : (Fin (m + 1) → ℤ) → ℤ := fun c =>
    ∑ i, (-(typeA m).twoRho) i * (((typeA m).d i : ℤ) * typeAWeight m c i) with hF
  have hdual : ∀ j, F (Pi.single j 1) = -((m : ℤ) - 2 * (j : ℕ)) := by
    intro j
    rw [← form_twoRho_typeAWeight_single, CartanDatum.form]
    simp [hF, sum_neg_distrib]
  have hlin : F c = ∑ j, c j * F (Pi.single j 1) := by
    have e : typeAWeight m c = ∑ j, c j • typeAWeight m (Pi.single j 1) := by
      simp only [← map_zsmul, ← map_sum]
      refine congrArg _ (funext fun i => ?_)
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [hF, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  calc _ = F c := by rw [hw]
    _ = ∑ j : Fin (m + 1), (2 * ((y.1 (j : ℕ) * (j : ℕ) : ℕ) : ℤ) - (m : ℤ) * y.1 (j : ℕ)) := by
      rw [hlin]
      refine sum_congr rfl fun j _ => ?_
      rw [hdual]
      simp only [hc]
      push_cast
      ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, y.sum_fin,
        pathWeight_eq_sum fun c => y.apply_eq_zero,
        Fin.sum_univ_eq_sum_range fun j => y.1 j * j]

variable (s) in
/-- The matrix that closes a strand. -/
def closingMatrix (m n : ℕ) : Matrix (Mono m n) (Mono m n) K :=
  symRep m n s (Uq.K K (s ^ (typeA m).index) (RootDatum.rootLattice (typeA m)) (-(typeA m).twoRho))

/-- The entries of the matrix that closes a strand. -/
theorem closingMatrix_apply (x y : Mono m n) :
    closingMatrix s m n x y = if x = y then
      (((s ^ (typeA m).index) ^ (2 * (pathWeight y.1 : ℤ) - m * n) : Kˣ) : K) else 0 := by
  classical
  have h := congrFun (K_mulVec_of_mem_weightVectors (C := typeA m) (s := s) (ρ := symRep m n s)
    (isWeightVector_single s y) (-(typeA m).twoRho)) x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, sum_neg_twoRho_mul_monoWeight, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero] at h
  exact h

/-- The entry of a generator `F_i` on two factors. -/
theorem slotF_two_apply (i : Fin m) (a b a' b' : Mono m n) :
    slotF (typeA m) s (symRep m n s) i 2 ![a, b] ![a', b'] =
      symRep m n s (Uq.F K _ _ i) a a' * symRep m n s (Uq.K K _ _ (-Finsupp.single i 1)) b b' +
        if a = a' then symRep m n s (Uq.F K _ _ i) b b' else 0 := by
  have h := slotF_snoc (typeA m) s (symRep m n s) i ![a] ![a'] b b'
  have e1 : (Fin.snoc ![a] b : Fin 2 → Mono m n) = ![a, b] := by
    funext j; fin_cases j <;> rfl
  have e2 : (Fin.snoc ![a'] b' : Fin 2 → Mono m n) = ![a', b'] := by
    funext j; fin_cases j <;> rfl
  rw [e1, e2, slotF_one, SiteMatrix.single_apply, if_pos fun l hl =>
    absurd (Subsingleton.elim l 0) hl] at h
  rw [h]
  congr 1
  exact if_congr ⟨fun e => congrFun e 0, fun e => by rw [e]⟩ rfl rfl

/-- A sum over the states of two factors. -/
theorem sum_fin_two_arrow {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 2 → α) → M) :
    ∑ c, f c = ∑ a, ∑ b, f ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => α).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg f ?_
  funext j
  fin_cases j <;> rfl

/-- **A diagonal entry with the highest monomial in the first factor** of an operator commuting
with the quantum group does not change when the second monomial is lowered at a colour `≥ 1`. -/
theorem apply_lowerMono_of_isIntertwiner (hv : ∀ n : ℤ, n ≠ 0 → (s ^ (typeA m).index) ^ n ≠ 1)
    {X : Matrix (Fin 2 → Mono m n) (Fin 2 → Mono m n) K}
    (hX : IsIntertwiner (typeA m) s (symRep m n s) 2 X) {i : Fin m} (hi : (i : ℕ) ≠ 0)
    (x : Mono m n) (hx : x.1 (i : ℕ) ≠ 0) :
    X ![Mono.top m n, ⟨_, lowerMono_mem i.isLt x hx⟩]
        ![Mono.top m n, ⟨_, lowerMono_mem i.isLt x hx⟩] =
      X ![Mono.top m n, x] ![Mono.top m n, x] := by
  classical
  set t := Mono.top m n with ht
  set x' : Mono m n := ⟨_, lowerMono_mem i.isLt x hx⟩ with hx'
  set v := s ^ (typeA m).index
  have htop : ∀ c : ℕ, c ≠ 0 → t.1 c = 0 := fun c hc => by
    simp [ht, Mono.top, Finsupp.single_eq_of_ne hc]
  have hcol : ∀ a, symRep m n s (Uq.F K _ _ i) a t = 0 := fun a => by
    rw [symRep_F_apply, htop _ hi, Nat.cast_zero, qInt_zero, ite_self]
  have hrow : ∀ a, symRep m n s (Uq.F K _ _ i) t a = 0 := fun a => by
    rw [symRep_F_apply]
    split_ifs with h
    · rcases eq_or_ne (a.1 (i : ℕ)) 0 with h0 | h0
      · simp [h0, qInt_zero]
      · have := DFunLike.congr_fun h ((i : ℕ) + 1)
        rw [htop _ (Nat.succ_ne_zero _), lowerMono_apply] at this
        split_ifs at this <;> omega
    · rfl
  have hlow : ∀ b, symRep m n s (Uq.F K _ _ i) b x = if b = x' then qInt v (x.1 (i : ℕ)) else 0 :=
    fun b => by
      rw [symRep_F_apply]
      exact if_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ rfl rfl
  have hup : ∀ b, symRep m n s (Uq.F K _ _ i) x' b = if b = x then qInt v (x.1 (i : ℕ)) else 0 :=
    fun b => by
      rw [symRep_F_apply]
      by_cases hb : b = x
      · rw [if_pos hb, hb, if_pos rfl]
      rw [if_neg hb]
      split_ifs with h
      · rcases eq_or_ne (b.1 (i : ℕ)) 0 with h0 | h0
        · simp [h0, qInt_zero]
        · refine absurd (Subtype.ext ?_) hb
          rw [← raiseMono_lowerMono h0, ← raiseMono_lowerMono hx, ← h]
      · rfl
  have h := congrFun (congrFun (hX.2.1 i).eq ![t, x']) ![t, x]
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_two_arrow, sum_fin_two_arrow] at h
  have hL : ∀ a b, slotF (typeA m) s (symRep m n s) i 2 ![a, b] ![t, x] =
      if a = t ∧ b = x' then qInt v (x.1 (i : ℕ)) else 0 := fun a b => by
    rw [slotF_two_apply, hcol, zero_mul, zero_add, hlow, ite_and]
  have hR : ∀ a b, slotF (typeA m) s (symRep m n s) i 2 ![t, x'] ![a, b] =
      if a = t ∧ b = x then qInt v (x.1 (i : ℕ)) else 0 := fun a b => by
    rw [slotF_two_apply, hrow, zero_mul, zero_add, hup, ite_and]
    exact if_congr eq_comm rfl rfl
  simp only [hL, hR, ite_and, mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, if_true] at h
  rw [mul_comm] at h
  exact mul_left_cancel₀ (qInt_ne_zero_of_zpow hv (by exact_mod_cast hx)) h

/-- The corner monomial as an index. -/
theorem corner_mem {d a : ℕ} (ha : a ≤ n) :
    corner n a (d + 1) ∈ (range (d + 1 + 1)).finsuppAntidiag n := by
  refine mem_mono.2 ⟨?_, fun c hc => by rw [corner_apply]; split_ifs <;> omega⟩
  rw [corner, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl]
  omega

/-- A function of the monomials unchanged by lowering at the colours `≥ 1` depends on the boxes of
the colour `0`. -/
theorem eq_apply_corner {d : ℕ} {M : Type*} (f : Mono (d + 1) n → M)
    (hf : ∀ (i : Fin (d + 1)) (x : Mono (d + 1) n) (hx : x.1 (i : ℕ) ≠ 0), (i : ℕ) ≠ 0 →
      f ⟨_, lowerMono_mem i.isLt x hx⟩ = f x) (x : Mono (d + 1) n) :
    f x = f ⟨corner n (n - x.1 0) (d + 1), corner_mem (n.sub_le _)⟩ := by
  induction hk : n * (d + 1) - pathWeight x.1 using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases h : ∃ i : Fin (d + 1), (i : ℕ) ≠ 0 ∧ x.1 (i : ℕ) ≠ 0
    · obtain ⟨i, hi, hx⟩ := h
      set x' : Mono (d + 1) n := ⟨_, lowerMono_mem i.isLt x hx⟩ with hx'
      have h0 : x'.1 0 = x.1 0 := by
        show lowerMono i x.1 0 = _
        rw [lowerMono_apply, if_neg (Ne.symm hi), if_neg (by omega)]
      have hbound : pathWeight x'.1 ≤ n * (d + 1) := by
        rw [pathWeight_eq_sum fun c => x'.apply_eq_zero]
        calc _ ≤ ∑ c ∈ range (d + 1 + 1), x'.1 c * (d + 1) := sum_le_sum fun c hc =>
              Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 (mem_range.1 hc))
          _ = _ := by rw [← sum_mul, (mem_finsuppAntidiag.1 x'.2).1]
      have hlt : pathWeight x.1 < pathWeight x'.1 := pathWeight_lt_lowerMono hx
      refine (hf i x hx hi).symm.trans ((ih _ (by omega) x' rfl).trans ?_)
      simp only [h0]
    · push Not at h
      refine congrArg f (Subtype.ext (Finsupp.ext fun c => ?_))
      show x.1 c = corner n (n - x.1 0) (d + 1) c
      have hsum := x.sum_fin
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hsum
      simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hsum
      rw [sum_eq_zero fun (i : Fin d) _ => h ⟨(i : ℕ) + 1, by omega⟩ (Nat.succ_ne_zero _)] at hsum
      rw [corner_apply]
      rcases eq_or_ne c 0 with rfl | hc
      · simp
        omega
      rcases lt_trichotomy c (d + 1) with hlt | rfl | hgt
      · rw [if_neg hc, if_neg hlt.ne, h ⟨c, hlt⟩ hc]
      · simp
        omega
      · rw [if_neg hc, if_neg hgt.ne', x.apply_eq_zero hgt]

section Algebra

variable {v : Kˣ}

/-- The powers of `q = v ^ 2` as powers of `v`. -/
theorem sq_pow_eq (v : Kˣ) (k : ℕ) :
    ((v ^ (2 : ℤ) : Kˣ) : K) ^ k = ((v ^ (2 * (k : ℤ)) : Kˣ) : K) := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (v ^ (2 : ℤ)), ← zpow_mul]

/-- The summand of the state sum with `a` boxes away from the colour `0`. -/
def cornerSum (v : Kˣ) (d n a : ℕ) : K :=
  ((v ^ (2 : ℤ) : Kˣ) : K) ^ (a * a) * ∑ b ∈ range (n + 1), if a ≤ b then
    gammaProd (sqInv v) b (n - b) * gammaProd (sqInv v) (b - a) (n - b) *
      (((v ^ (2 : ℤ) : Kˣ) : K) ^ (b + d * a) *
        gaussBinom ((v ^ (2 : ℤ) : Kˣ) : K) (d + b) (b - a)) else 0

/-- **The sum over the last strand at a corner monomial.** -/
theorem sum_diag_corner (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (d : ℕ) {n a : ℕ} (ha : a ≤ n) :
    ∑ y : Mono (d + 1) n, ((v ^ (2 : ℤ) : Kˣ) : K) ^ pathWeight y.1 *
        (((v ^ (-2 * ((n : ℤ) * corner n a (d + 1) 0)) : Kˣ) : K) *
          (symBraid v (Finsupp.single 0 n) y.1 (Finsupp.single 0 n, y.1) *
            symBraid v (corner n a (d + 1)) y.1 (corner n a (d + 1), y.1))) =
      cornerSum v d n a := by
  set q : K := ((v ^ (2 : ℤ) : Kˣ) : K) with hq
  set φ : ℕ → K := fun y0 => q ^ (a * a) *
    (gammaProd (sqInv v) (n - y0) y0 * gammaProd (sqInv v) (n - y0 - a) y0) with hφ
  have hrhs : cornerSum v d n a = ∑ b ∈ range (n + 1), if a ≤ b then
      φ (n - b) * (q ^ (b + d * a) * gaussBinom q (d + b) (b - a)) else 0 := by
    simp only [cornerSum, hφ, ← hq, mul_sum, mul_ite, mul_zero]
    refine sum_congr rfl fun b hb => ?_
    rw [show n - (n - b) = b by have := mem_range.1 hb; omega]
    split_ifs <;> ring
  rw [hrhs, ← sum_mono_gaussBinom q d n a φ]
  refine sum_congr rfl fun y _ => ?_
  have hy : ∑ j ∈ range (d + 1 + 1), y.1 j = n := (mem_finsuppAntidiag.1 y.2).1
  have h0 := symBraid_diag_corner hv (a := 0) (L := d + 1) (by omega) n.zero_le y.1
    (fun j => y.apply_eq_zero) hy
  simp only [corner, Nat.sub_zero, Finsupp.single_zero, add_zero, Nat.cast_zero, mul_zero,
    sub_zero, zero_mul, symBinom_zero_right hv, one_mul] at h0
  have hpow : ((v ^ (-2 * ((n : ℤ) * ((n - a : ℕ) : ℤ))) : Kˣ) : K) *
      ((v ^ ((n : ℤ) * n) : Kˣ) : K) *
      ((v ^ ((n : ℤ) * n - 2 * n * a + a * a + a * y.1 (d + 1)) : Kˣ) : K) *
      symBinom v (y.1 (d + 1)) a = q ^ (a * a) * gaussBinom q (y.1 (d + 1)) a := by
    rw [hq, ← symBinom_eq_gaussBinom_sq hv, sq_pow_eq]
    simp only [← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast [Nat.cast_sub ha]
    ring
  rw [h0, symBraid_diag_corner hv (L := d + 1) (by omega) ha y.1 (fun j => y.apply_eq_zero) hy,
    show corner n a (d + 1) 0 = n - a by simp [corner_apply]]
  simp only [hφ]
  linear_combination (q ^ pathWeight y.1 * gammaProd (sqInv v) (n - y.1 0) (y.1 0) *
    gammaProd (sqInv v) (n - y.1 0 - a) (y.1 0)) * hpow

/-- The sum over the monomials of a function of the boxes of the colour `0`. -/
theorem sum_mono_pow (q : K) (d n : ℕ) (φ : ℕ → K) :
    ∑ y : Mono (d + 1) n, φ (y.1 0) * q ^ pathWeight y.1 =
      ∑ b ∈ range (n + 1), φ (n - b) * (q ^ b * gaussBinom q (d + b) b) := by
  simpa [gaussBinom_zero_right] using sum_mono_gaussBinom q d n 0 φ

/-- The sum over both closed strands. -/
theorem sum_cornerSum (v : Kˣ) (d n : ℕ) :
    ∑ a ∈ range (n + 1), cornerSum v d n a * (((v ^ (2 : ℤ) : Kˣ) : K) ^ a *
        gaussBinom ((v ^ (2 : ℤ) : Kˣ) : K) (d + a) a) =
      ∑ b ∈ range (n + 1), ∑ a ∈ range (b + 1),
        ((v ^ (2 : ℤ) : Kˣ) : K) ^ (a * a + a + b + d * a) *
          (gaussBinom ((v ^ (2 : ℤ) : Kˣ) : K) (d + a) a *
            gaussBinom ((v ^ (2 : ℤ) : Kˣ) : K) (d + b) (b - a)) *
          (gammaProd (sqInv v) b (n - b) * gammaProd (sqInv v) (b - a) (n - b)) := by
  simp only [cornerSum, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_subset (range_subset_range.2 (Nat.succ_le_succ
    (Nat.lt_succ_iff.1 (mem_range.1 hb)))) fun a _ ha => by
      rw [if_neg (by simpa using ha), mul_zero, zero_mul]]
  refine sum_congr rfl fun a ha => ?_
  rw [if_pos (Nat.lt_succ_iff.1 (mem_range.1 ha))]
  ring

/-- The value of the unknot at `a = v ^ (d + 2)`. -/
theorem unknotValue_zpow (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (d k : ℕ) :
    unknotValue (v ^ ((d : ℤ) + 2)) v k = symBinom v (d + 1 + k) k := by
  induction k with
  | zero => simp [unknotValue, symBinom_zero_right hv]
  | succ k ih =>
    have h3 := qInt_mul_symBinom_pred hv (d + 1 + (k + 1)) k
    rw [show d + 1 + (k + 1) - 1 = d + 1 + k by omega, qInt_eq_brc_div, qInt_eq_brc_div] at h3
    have hne : brc v ((k : ℤ) + 1) ≠ 0 := by
      simpa using brc_ne_zero v hv one_ne_zero (n := (k : ℤ) + 1) (by omega)
    have hd0 : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0 := by
      simpa [brc] using brc_ne_zero v hv one_ne_zero (n := 1) one_ne_zero
    rw [unknotValue, prod_range_succ, ← unknotValue, ih]
    have hb : shiftBrc (v ^ ((d : ℤ) + 2)) v k = brc v ((d + 1 + (k + 1) : ℕ) : ℤ) := by
      rw [shiftBrc, brc, zpow_neg, ← zpow_add]
      push_cast
      ring_nf
    rw [hb]
    field_simp at h3 ⊢
    linear_combination h3

end Algebra

/-- The entries of an operator closed on the last strand. -/
theorem single_closingMatrix_mul_apply {k : ℕ}
    (M : Matrix (Fin (k + 1) → Mono m n) (Fin (k + 1) → Mono m n) K)
    (f g : Fin (k + 1) → Mono m n) :
    (SiteMatrix.single (Fin.last k) (closingMatrix s m n) * M) f g =
      closingMatrix s m n (f (Fin.last k)) (f (Fin.last k)) * M f g := by
  rw [single_last_mul_apply, sum_eq_single (f (Fin.last k)), Fin.snoc_init_self]
  · intro y _ hy
    rw [closingMatrix_apply, if_neg (Ne.symm hy), zero_mul]
  · simp

/-- The diagonal of the closing matrix. -/
theorem closingMatrix_apply_self {d : ℕ} (y : Mono (d + 1) n) :
    closingMatrix s (d + 1) n y y =
      (((s ^ (typeA (d + 1)).index) ^ (-((d : ℤ) + 1) * n) : Kˣ) : K) *
        (((s ^ (typeA (d + 1)).index) ^ (2 : ℤ) : Kˣ) : K) ^ pathWeight y.1 := by
  rw [closingMatrix_apply, if_pos rfl, sq_pow_eq, ← Units.val_mul, ← zpow_add]
  congr 2
  push_cast
  ring

/-- The quantum dimension of the symmetric power. -/
theorem trace_closingMatrix {d : ℕ}
    (hv : ∀ k : ℤ, k ≠ 0 → (s ^ (typeA (d + 1)).index) ^ k ≠ 1) :
    (closingMatrix s (d + 1) n).trace =
      unknotValue ((s ^ (typeA (d + 1)).index) ^ ((d : ℤ) + 2)) (s ^ (typeA (d + 1)).index) n := by
  set v := s ^ (typeA (d + 1)).index
  simp only [Matrix.trace, Matrix.diag, closingMatrix_apply_self]
  rw [← mul_sum, unknotValue_zpow hv]
  have h := sum_mono_pow ((v ^ (2 : ℤ) : Kˣ) : K) d n fun _ => 1
  simp only [one_mul] at h
  rw [h, sum_pow_mul_gaussBinom, ← symBinom_eq_gaussBinom_sq hv, ← mul_assoc, ← Units.val_mul,
    ← zpow_add, show -((d : ℤ) + 1) * n + (n : ℤ) * (((d + 1 + n : ℕ) : ℤ) - n) = 0 by
      push_cast; ring, zpow_zero, Units.val_one, one_mul]

/-- **The partial trace of the word** at the highest monomial and `x`. -/
theorem ptraceLast_figureEight_apply {d : ℕ} (hs : ¬ IsOfFinOrder s)
    {w₀ : List (Fin (d + 1))} (hw₀ : (typeA (d + 1)).IsLongestWord w₀) (x : Mono (d + 1) n) :
    ptraceLast (SiteMatrix.single (Fin.last 2) (closingMatrix s (d + 1) n) *
        IsLinkValue.wordOp (symBraiding n s w₀) figureEightWord)
        ![Mono.top (d + 1) n, x] ![Mono.top (d + 1) n, x] =
      ∑ y : Mono (d + 1) n, closingMatrix s (d + 1) n y y *
        ((((s ^ (typeA (d + 1)).index) ^ (-2 * ((n : ℤ) * x.1 0)) : Kˣ) : K) *
          (symBraid (s ^ (typeA (d + 1)).index) (Finsupp.single 0 n) y.1 (Finsupp.single 0 n, y.1) *
            symBraid (s ^ (typeA (d + 1)).index) x.1 y.1 (x.1, y.1))) := by
  have hfin : ¬ IsOfFinOrder (s ^ (typeA (d + 1)).index) := not_isOfFinOrder_index s hs
  have hwr : wordWrithe figureEightWord = 0 := by decide
  simp only [ptraceLast_apply, single_closingMatrix_mul_apply, Fin.snoc_last]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  have e : (Fin.snoc ![Mono.top (d + 1) n, x] y : Fin 3 → Mono (d + 1) n) =
      ![Mono.top (d + 1) n, x, y] := by
    funext j; fin_cases j <;> rfl
  have e' : stateVal ![Mono.top (d + 1) n, x, y] = ![Finsupp.single 0 n, x.1, y.1] := by
    funext j; fin_cases j <;> rfl
  rw [e, wordOp_symRep_apply s hs hw₀, hwr, mul_zero, zpow_zero, Units.val_one, one_mul, e',
    symWord_figureEight_diag fun k hk h => hfin (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, h⟩)]

/-- **The trace of the word of the figure-eight knot for `sl_(d + 2)`.** -/
theorem wordTrace_figureEight {d : ℕ} (hs : ¬ IsOfFinOrder s) {w₀ : List (Fin (d + 1))}
    (hw₀ : (typeA (d + 1)).IsLongestWord w₀) :
    wordTrace (typeA (d + 1)) s (symRep (d + 1) n s) w₀ figureEightWord =
      unknotValue ((s ^ (typeA (d + 1)).index) ^ ((d : ℤ) + 2)) (s ^ (typeA (d + 1)).index) n *
        ∑ j ∈ range (n + 1),
          qFact (s ^ (typeA (d + 1)).index) n /
              (qFact (s ^ (typeA (d + 1)).index) j *
                qFact (s ^ (typeA (d + 1)).index) ((n - j : ℕ) : ℤ)) *
            ∏ t ∈ range j,
              shiftBrc ((s ^ (typeA (d + 1)).index) ^ ((d : ℤ) + 2)) (s ^ (typeA (d + 1)).index)
                  ((n : ℤ) + t) *
                shiftBrc ((s ^ (typeA (d + 1)).index) ^ ((d : ℤ) + 2))
                  (s ^ (typeA (d + 1)).index) ((t : ℤ) - 1) := by
  have hC := isFiniteType_typeA (d + 1)
  have hfin : ¬ IsOfFinOrder (s ^ (typeA (d + 1)).index) := not_isOfFinOrder_index s hs
  have hv : ∀ k : ℤ, k ≠ 0 → (s ^ (typeA (d + 1)).index) ^ k ≠ 1 := fun k hk h =>
    hfin (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, h⟩)
  obtain ⟨hE, hF, hK, -⟩ := isBraiding_symRep (n := n) s hs hw₀
  obtain ⟨J, hJ, htr⟩ := exists_longTrace_wordOp_eq_smul_one hC (pow_index_pow_ne_one _ s hC hs)
    (isHighestWeightSum_symRep (m := d + 1) (n := n) s hfin) hE hF hK (m := 2) figureEightWord
  have hXint := isIntertwiner_ptraceLast hC (isIntertwiner_wordOp hE hF hK (n := 3) figureEightWord)
  set v := s ^ (typeA (d + 1)).index with hvdef
  set c : K := ((v ^ (-((d : ℤ) + 1) * n) : Kˣ) : K) with hc
  set X := ptraceLast (SiteMatrix.single (Fin.last 2) (closingMatrix s (d + 1) n) *
    IsLinkValue.wordOp (symBraiding n s w₀) figureEightWord) with hX
  set t := Mono.top (d + 1) n with ht
  have hXd : ∀ x : Mono (d + 1) n, X ![t, x] ![t, x] = c * cornerSum v d n (n - x.1 0) := by
    intro x
    rw [eq_apply_corner (fun x => X ![t, x] ![t, x])
      (fun i x hx hi => apply_lowerMono_of_isIntertwiner hv hXint hi x hx) x, hX, ht,
      ptraceLast_figureEight_apply hs hw₀]
    simp only [closingMatrix_apply_self, mul_assoc, ← mul_sum, ← hvdef, ← hc]
    rw [sum_diag_corner hv d (n.sub_le _)]
  have hJv : J = ((v ^ (-2 * ((d : ℤ) + 1) * n) : Kˣ) : K) *
      ∑ b ∈ range (n + 1), ∑ a ∈ range (b + 1),
        ((v ^ (2 : ℤ) : Kˣ) : K) ^ (a * a + a + b + d * a) *
          (gaussBinom ((v ^ (2 : ℤ) : Kˣ) : K) (d + a) a *
            gaussBinom ((v ^ (2 : ℤ) : Kˣ) : K) (d + b) (b - a)) *
          (gammaProd (sqInv v) b (n - b) * gammaProd (sqInv v) (b - a) (n - b)) := by
    have h1 := congrFun (congrFun hJ t) t
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    rw [← h1]
    change longTrace (closingMatrix s (d + 1) n) 2 _ t t = _
    rw [longTrace_succ, longTrace_succ, longTrace_zero, ← hX, ptraceLast_apply]
    simp only [single_closingMatrix_mul_apply, Fin.snoc_last]
    have e : ∀ x, (Fin.snoc (fun _ => t) x : Fin 2 → Mono (d + 1) n) = ![t, x] := fun x => by
      funext j; fin_cases j <;> rfl
    have hcc : ((v ^ (-2 * ((d : ℤ) + 1) * n) : Kˣ) : K) = c * c := by
      rw [hc, ← Units.val_mul, ← zpow_add]
      congr 2
      ring
    simp only [e, hXd, closingMatrix_apply_self, ← hvdef, ← hc]
    rw [hcc, ← sum_cornerSum, mul_sum]
    refine (sum_congr rfl fun x _ => ?_).trans ((sum_mono_pow ((v ^ (2 : ℤ) : Kˣ) : K) d n
      (fun y0 => c * c * cornerSum v d n (n - y0))).trans (sum_congr rfl fun a ha => ?_))
    · ring
    · rw [show n - (n - a) = a by have := mem_range.1 ha; omega]
      ring
  rw [← trace_closingMatrix hv, ← doubleSum_eq_shiftBrc hv, ← hJv, mul_comm]
  exact htr

section Interpolation

open MvPolynomial

/-- **The satellite values of the figure-eight knot.** -/
theorem isSatelliteValue_figureEight {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L'.toLink = Knot.figureEight) (hsl : L'.IsSelfLinkingNumber 0) {r : ℕ} {y : AQField}
    (hy : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' (symmetricColour r) y) :
    y = figureEightSeq AQField.a AQField.q r := by
  rw [figureEightSeq_eq_unknot_mul independent_AQField]
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with ht
  have ht0 := QuantumInvariant.not_isOfFinOrder_of_transcendental t transcendental_t.1
  obtain ⟨y₀, hy₀⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA (B + 1)) t
    (CartanDatum.isFiniteType_typeA (B + 1)) ht0 ⟨Knot.figureEight.toSphere, fun _ => 0⟩ _
    (fun _ => isDominant_rows (symmetricColour r) (B + 1))
  have hspec := specialises_linkValue hL hsl hy
    ((colLen_symmetricColour r).trans (by omega)) rfl hy₀
  refine ⟨_, _, y₀, ?_, ?_, hspec, ?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact transcendental_t.2.pow (Nat.succ_pos _)
  · simp only [Int.natAbs_natCast]
    omega
  · rw [weight_symmetricColour] at hy₀
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : List (Fin (B + 1)), (typeA (B + 1)).IsLongestWord w₀ := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, w₀, hw₀, -⟩ := id hy₀
      exact ⟨w₀, hw₀⟩
    have : Nonempty (Mono (B + 1) r) := ⟨Mono.top _ r⟩
    have hy' := isLinkValue_eq_wordTrace Braid.isFramedClosure_figureEight (by decide) hy₀
      (symRep (B + 1) r t) (isHighestWeightSum_symRep t (not_isOfFinOrder_index t ht0)) hw₀
    rw [wordTrace_figureEight ht0 hw₀] at hy'
    have hidx : t ^ (CartanDatum.typeA (B + 1)).index = t ^ (B + 1 + 1) := by
      rw [show (CartanDatum.typeA (B + 1)).index = ((B + 1 + 1 : ℕ) : ℤ) by
        rw [CartanDatum.index_typeA]; push_cast; ring, zpow_natCast]
    rw [hidx] at hy'
    set u : (RatFunc ℚ)ˣ := t ^ (B + 1 + 1) with hu
    have hu0 : ¬ IsOfFinOrder u := fun h => ht0 (h.of_pow (Nat.succ_ne_zero _))
    have huv : ∀ k : ℤ, k ≠ 0 → u ^ k ≠ 1 := fun k hk h =>
      hu0 (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, h⟩)
    have hg : ((B + 1 + 1 : ℕ) : ℤ) = (B : ℤ) + 2 := by push_cast; ring
    rw [← hg] at hy'
    rw [hy']
    set g : ℤ := ((B + 1 + 1 : ℕ) : ℤ)
    have hshift : ∀ k : ℤ, Specialises (powHom u g) (shiftBrc AQField.a AQField.q k)
        (shiftBrc (u ^ g) u k) := fun k => by
      simp only [shiftBrc]
      refine Specialises.sub ?_ ?_
      · rw [Units.val_mul, Units.val_mul]
        exact (specialises_a u g).mul (specialises_val_zpow (specialises_q u g) k)
      · rw [mul_inv, mul_inv, Units.val_mul, Units.val_mul, ← zpow_neg (AQField.q),
          ← zpow_neg u k]
        refine Specialises.mul ?_ (specialises_val_zpow (specialises_q u g) (-k))
        rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
        exact (specialises_a u g).inv (Units.ne_zero _)
    have hbrc : ∀ k : ℤ, Specialises (powHom u g) (brc AQField.q k) (brc u k) := fun k =>
      (specialises_val_zpow (specialises_q u g) k).sub (specialises_val_zpow (specialises_q u g) _)
    have hne : ∀ k : ℕ, qFact u (k : ℤ) ≠ 0 := fun k => by
      simpa using qFact_ne_zero u huv one_ne_zero (Nat.cast_nonneg k)
    have hfact : ∀ k : ℕ, Specialises (powHom u g) (qFact AQField.q (k : ℤ)) (qFact u (k : ℤ)) :=
      fun k => by
      rw [qFact_natCast_eq_prod, qFact_natCast_eq_prod]
      exact Specialises.prod _ fun j _ => hbrc _
    refine Specialises.mul ?_ (Specialises.sum _ fun j _ => ?_)
    · simp only [unknotValue]
      exact Specialises.prod _ fun j _ => (hshift _).div (hbrc _)
        (by simpa using brc_ne_zero u huv one_ne_zero (n := (j : ℤ) + 1) (by omega))
    · exact ((hfact r).div ((hfact j).mul (hfact _)) (mul_ne_zero (hne _) (hne _))).mul
        (Specialises.prod _ fun i _ => (hshift _).mul (hshift _))

/-- **The invariants of the figure-eight knot.** -/
theorem eq_figureEightSeq {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly Knot.figureEight P) :
    P = figureEightSeq AQField.a AQField.q := by
  funext r
  obtain ⟨L', hL, hsl, hy⟩ := hP r
  exact isSatelliteValue_figureEight hL (hsl 0 L' rfl rfl) hy

/-- The figure-eight knot has exactly one sequence of symmetrically coloured invariants. -/
theorem existsUnique_isSymmetricColouredHomfly_figureEight :
    ∃! P, IsSymmetricColouredHomfly Knot.figureEight P := by
  obtain ⟨P, hP⟩ := exists_isSymmetricColouredHomfly Knot.figureEight
  exact ⟨P, hP, fun P' hP' => (eq_figureEightSeq hP').trans (eq_figureEightSeq hP).symm⟩

end Interpolation

end Homfly.SymColour

end
