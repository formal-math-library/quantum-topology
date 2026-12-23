/-
The Euler series of reduced block homology.
-/
import Canon.Lemmas.FurtherTheory.KRSSEuler.ChainEuler
import Canon.Lemmas.FoamCategories.KRSS.BlockTransport
import Canon.Lemmas.Soergel.EulerAdditive
import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.Symmetrizer.ConeCalculus
import Canon.Lemmas.Soergel.Symmetrizer.TorusComplex
import Mathlib.RingTheory.LaurentSeries

/-!
# The Euler series of reduced block homology

The Euler series of the reduced block homology of a complex `M` has at the power `p` the Laurent
polynomial `∑ (-1) ^ (j + b) dim H(p - 2 j, j, b) T ^ (-2 j)`.  It depends on the homotopy type
only, turns shifts of the degrees into monomials, and is additive in decompositions of bounded
complexes.  The members of a family of symmetrizers and their extensions are homotopy equivalent
to bounded complexes.

## Main definitions

* `FurtherTheory.KRSSEuler.eulerRow`, `FurtherTheory.KRSSEuler.blockEuler`: the coefficients and
  the series.

## Main results

* `FurtherTheory.KRSSEuler.blockEuler_of_finrank_eq`: ranks with shifted degrees.
* `FurtherTheory.KRSSEuler.blockEuler_grSum`: additivity.
* `FurtherTheory.KRSSEuler.exists_pieceBound_extendTo`: bounded models of symmetrizers.
-/

noncomputable section

namespace FurtherTheory.KRSSEuler

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction Soergel.Symmetrizer KnotsQuivers
open FoamCat Module
open LaurentPolynomial (T)

variable {k : Type} [Field k] {n m : ℕ}

/-- The coefficient of the power `p` in the Euler series of reduced block homology. -/
def eulerRow (M : BimoduleComplex k n) (r : ℕ) (p : ℤ) : LaurentPolynomial ℤ :=
  ∑ᶠ x : ℤ × ℤ, (((x.1 + x.2).negOnePow : ℤ) *
    (finrank k (ReducedBlockHomology M r (p - 2 * x.1) x.1 x.2) : ℤ)) • T (-2 * x.1)

/-- The Euler series of reduced block homology; zero unless its coefficients vanish below some
power. -/
def blockEuler (M : BimoduleComplex k n) (r : ℕ) : LaurentSeries (LaurentPolynomial ℤ) :=
  open Classical in
  if h : BddBelow (Function.support (eulerRow M r)) then
    HahnSeries.ofSuppBddBelow (eulerRow M r) h
  else 0

section Rules

variable {M : BimoduleComplex k n} {N : BimoduleComplex k m} {r : ℕ}

/-- Ranks that agree up to a shift of the degrees give coefficients that agree up to a
monomial. -/
theorem eulerRow_of_finrank_eq (da dj db : ℤ)
    (h : ∀ a j b : ℤ, finrank k (ReducedBlockHomology M r a j b) =
      finrank k (ReducedBlockHomology N r (a + da) (j + dj) (b + db))) (p : ℤ) :
    eulerRow M r p =
      ((dj + db).negOnePow : ℤ) • (T (2 * dj) * eulerRow N r (p + (da + 2 * dj))) := by
  unfold eulerRow
  rw [← finsum_comp_equiv ((Equiv.addRight dj).prodCongr (Equiv.addRight db))
      (f := fun x : ℤ × ℤ => (((x.1 + x.2).negOnePow : ℤ) *
        (finrank k (ReducedBlockHomology N r (p + (da + 2 * dj) - 2 * x.1) x.1 x.2) : ℤ)) •
          (T (-2 * x.1) : LaurentPolynomial ℤ)), mul_finsum, smul_finsum]
  refine finsum_congr fun x => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight]
  rw [h, mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add]
  change _ = (((dj + db).negOnePow : ℤ) * (((x.1 + dj + (x.2 + db)).negOnePow : ℤ) *
    (finrank k (ReducedBlockHomology N r (p + (da + 2 * dj) - 2 * (x.1 + dj)) (x.1 + dj)
      (x.2 + db)) : ℤ))) • (T (2 * dj + -2 * (x.1 + dj)) : LaurentPolynomial ℤ)
  rw [show 2 * dj + -2 * (x.1 + dj) = -2 * x.1 by ring,
    show p - 2 * x.1 + da = p + (da + 2 * dj) - 2 * (x.1 + dj) by ring, ← mul_assoc,
    ← Units.val_mul, ← Int.negOnePow_add,
    show dj + db + (x.1 + dj + (x.2 + db)) = x.1 + x.2 + 2 * (dj + db) by ring,
    Int.negOnePow_add (x.1 + x.2), Int.negOnePow_even (2 * (dj + db)) (even_two_mul _), mul_one]

/-- **Shifted ranks.**  Ranks that agree up to a shift of the degrees give series that agree up
to a monomial. -/
theorem blockEuler_of_finrank_eq (da dj db : ℤ)
    (h : ∀ a j b : ℤ, finrank k (ReducedBlockHomology M r a j b) =
      finrank k (ReducedBlockHomology N r (a + da) (j + dj) (b + db))) :
    blockEuler M r = HahnSeries.single (-(da + 2 * dj))
        (((dj + db).negOnePow : ℤ) • (T (2 * dj) : LaurentPolynomial ℤ)) * blockEuler N r := by
  have hrow := eulerRow_of_finrank_eq da dj db h
  have hsupp : Function.support (eulerRow M r) =
      (fun p => p + (da + 2 * dj)) ⁻¹' Function.support (eulerRow N r) := by
    ext p
    simp only [Set.mem_preimage, Function.mem_support, hrow]
    rw [ne_eq, smul_eq_zero, not_or, IsUnit.mul_right_eq_zero (LaurentPolynomial.isUnit_T _)]
    exact ⟨fun h => h.2, fun h => ⟨Units.ne_zero _, h⟩⟩
  apply HahnSeries.ext
  funext p
  rw [HahnSeries.coeff_single_mul, sub_neg_eq_add, blockEuler, blockEuler]
  by_cases hb : BddBelow (Function.support (eulerRow N r))
  · have hb' : BddBelow (Function.support (eulerRow M r)) := by
      obtain ⟨c, hc⟩ := hb
      refine ⟨c - (da + 2 * dj), fun p hp => ?_⟩
      rw [hsupp] at hp
      have : c ≤ p + (da + 2 * dj) := hc hp
      omega
    rw [dif_pos hb, dif_pos hb', HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_ofSuppBddBelow,
      hrow, smul_mul_assoc]
  · have hb' : ¬ BddBelow (Function.support (eulerRow M r)) := by
      rintro ⟨c, hc⟩
      refine hb ⟨c + (da + 2 * dj), fun p hp => ?_⟩
      have h1 : p - (da + 2 * dj) ∈ Function.support (eulerRow M r) := by
        rw [hsupp, Set.mem_preimage, sub_add_cancel]
        exact hp
      have := hc h1
      omega
    rw [dif_neg hb, dif_neg hb']
    simp

/-- Homotopy equivalent complexes have the same series. -/
theorem blockEuler_eq_of_htpyEquiv {N : BimoduleComplex k n} (h : HtpyEquiv M N) :
    blockEuler M r = blockEuler N r := by
  have := blockEuler_of_finrank_eq (M := M) (N := N) (r := r) 0 0 0 fun a j b => by
    obtain ⟨e⟩ := nonempty_reducedBlockHomology_equiv h r a j b
    exact e.finrank_eq.trans (by rw [add_zero, add_zero, add_zero])
  simpa using this

/-- The series of a shift. -/
theorem blockEuler_shift (s u : ℤ) :
    blockEuler (M.shift s u) r = HahnSeries.single s (((u.negOnePow : ℤ) : LaurentPolynomial ℤ)) *
      blockEuler M r := by
  have h := blockEuler_of_finrank_eq (M := M.shift s u) (N := M) (r := r) (-s) 0 (-u)
    fun a j b => by
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, add_zero]
      exact (reducedBlockHomologyShiftEquiv r M s u a j b).finrank_eq
  rw [h]
  simp [Int.negOnePow_neg, zsmul_eq_mul]

end Rules

section Bounded

variable {r : ℕ}

/-- The alternating sum over the homological degree of the dimensions of the chains. -/
def chainEuler (M : BimoduleComplex k n) (r : ℕ) (a j : ℤ) : ℤ :=
  ∑ᶠ b : ℤ, (b.negOnePow : ℤ) * chainDim M r a j b

variable {X A B : BimoduleComplex k n} {c : ℤ}

/-- The terms of the alternating sum live in the range of the bound. -/
theorem support_chainEuler_subset (hX : PieceBound X c) (a j : ℤ) :
    (Function.support fun b : ℤ => (b.negOnePow : ℤ) * chainDim X r a j b) ⊆
      ↑(Finset.Icc (-c) c) := by
  intro b hb
  rw [Finset.coe_Icc, Set.mem_Icc]
  by_contra hmem
  exact hb (by simp only []; rw [chainDim_eq_zero
    (blockChains_eq_bot (hX.eq_bot _ b (Or.inr (by omega)))), mul_zero])

/-- **The coefficients from the chains.** -/
theorem eulerRow_eq_sum (hX : PieceBound X c) (p : ℤ) :
    eulerRow X r p = ∑ j ∈ Finset.Icc (0 : ℤ) n,
      ((j.negOnePow : ℤ) * chainEuler X r (p - 2 * j) j) • (T (-2 * j) : LaurentPolynomial ℤ) := by
  unfold eulerRow
  have hsupp : (Function.support fun x : ℤ × ℤ => (((x.1 + x.2).negOnePow : ℤ) *
      (finrank k (ReducedBlockHomology X r (p - 2 * x.1) x.1 x.2) : ℤ)) •
        (T (-2 * x.1) : LaurentPolynomial ℤ)) ⊆
      ↑(Finset.Icc (0 : ℤ) n ×ˢ Finset.Icc (-c) c) := by
    rintro ⟨j, b⟩ hx
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    by_contra hmem
    apply hx
    have h0 : finrank k (ReducedBlockHomology X r (p - 2 * j) j b) = 0 := by
      refine finrank_reducedBlockHomology_eq_zero ?_
      by_cases hj : j < 0 ∨ (n : ℤ) < j
      · exact blockChains_eq_bot_of_degree hj
      · exact blockChains_eq_bot (hX.eq_bot _ b (Or.inr (by omega)))
    simp [h0]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only []
  rw [← Finset.sum_smul]
  congr 1
  rw [chainEuler, finsum_eq_sum_of_support_subset _ (support_chainEuler_subset hX _ _),
    ← sum_finrank_reducedBlockHomology _ _ _ (fun b => hX.finite _ _)
      (fun b hb => hX.eq_bot _ b (Or.inr hb)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Int.negOnePow_add]
  push_cast
  ring

/-- The coefficients below the bound vanish. -/
theorem bddBelow_support_eulerRow (hX : PieceBound X c) :
    BddBelow (Function.support (eulerRow X r)) := by
  refine ⟨-c, fun p hp => ?_⟩
  by_contra hlt
  apply hp
  rw [eulerRow_eq_sum hX]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : chainEuler X r (p - 2 * j) j = 0 := finsum_eq_zero_of_forall_eq_zero fun b => by
    rw [chainDim_eq_zero (blockChains_eq_bot (hX.eq_bot _ b (Or.inl (by omega)))), mul_zero]
  rw [h0, mul_zero, zero_smul]

/-- The coefficients of the series of a bounded complex. -/
theorem coeff_blockEuler (hX : PieceBound X c) (p : ℤ) :
    (blockEuler X r).coeff p = eulerRow X r p := by
  rw [blockEuler, dif_pos (bddBelow_support_eulerRow hX), HahnSeries.coeff_ofSuppBddBelow]

variable {s u s' u' : ℤ} {cA cB : ℤ}

/-- **Additivity.**  The series of a bounded complex whose graded bimodule decomposes into those
of two bounded complexes. -/
theorem blockEuler_grSum (S : GrSum X A B s u s' u') (hX : PieceBound X c)
    (hA : PieceBound A cA) (hB : PieceBound B cB) :
    blockEuler X r =
      HahnSeries.single (-s) (((u.negOnePow : ℤ) : LaurentPolynomial ℤ)) * blockEuler A r +
        HahnSeries.single (-s') (((u'.negOnePow : ℤ) : LaurentPolynomial ℤ)) * blockEuler B r := by
  apply HahnSeries.ext
  funext p
  rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    sub_neg_eq_add, sub_neg_eq_add, coeff_blockEuler hX, coeff_blockEuler hA, coeff_blockEuler hB,
    eulerRow_eq_sum hX, eulerRow_eq_sum hA, eulerRow_eq_sum hB, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, ← zsmul_eq_mul, smul_smul, smul_smul, ← add_smul]
  congr 1
  have key : ∀ (Y : BimoduleComplex k n) (d : ℤ) (v a : ℤ), PieceBound Y d →
      (v.negOnePow : ℤ) * chainEuler Y r a j =
        ∑ᶠ b : ℤ, (b.negOnePow : ℤ) * chainDim Y r a j (b + v) := by
    intro Y d v a hY
    rw [chainEuler, mul_finsum, ← finsum_comp_equiv (Equiv.addRight v)
      (f := fun b : ℤ => (v.negOnePow : ℤ) * ((b.negOnePow : ℤ) * chainDim Y r a j b))]
    refine finsum_congr fun b => ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← Units.val_mul, ← Int.negOnePow_add,
      show v + (b + v) = b + 2 * v by ring, Int.negOnePow_add,
      Int.negOnePow_even (2 * v) (even_two_mul _), mul_one]
  have hfin : ∀ (Y : BimoduleComplex k n) (d : ℤ) (v a : ℤ), PieceBound Y d →
      (Function.support fun b : ℤ => (b.negOnePow : ℤ) * chainDim Y r a j (b + v)).Finite := by
    intro Y d v a hY
    refine (Finset.finite_toSet (Finset.Icc (-d - v) (d - v))).subset fun b hb => ?_
    rw [Finset.coe_Icc, Set.mem_Icc]
    by_contra hmem
    exact hb (by simp only []; rw [chainDim_eq_zero
      (blockChains_eq_bot (hY.eq_bot _ (b + v) (Or.inr (by omega)))), mul_zero])
  rw [show p + s - 2 * j = p - 2 * j + s by ring, show p + s' - 2 * j = p - 2 * j + s' by ring,
    mul_left_comm (u.negOnePow : ℤ), mul_left_comm (u'.negOnePow : ℤ), key A cA u _ hA,
    key B cB u' _ hB, ← mul_add, ← finsum_add_distrib (hfin A cA u _ hA) (hfin B cB u' _ hB),
    chainEuler]
  congr 1
  refine finsum_congr fun b => ?_
  rw [chainDim_grSum S r (hA.finite _ _) (hB.finite _ _), mul_add]

/-- An extension by one variable of a bounded complex is bounded. -/
theorem pieceBound_extend (h : PieceBound X c) : PieceBound X.extend c where
  finite a b := by
    let N : ℕ := (a + c).toNat + 1
    let f : ↥(X.extendPiece a b) →ₗ[k] ((i : Fin N) → ↥(X.piece (a - 2 * (i : ℕ)) b)) :=
      LinearMap.pi fun i => LinearMap.codRestrict _
        (Finsupp.lapply (i : ℕ) ∘ₗ (X.extendPiece a b).subtype) fun φ => φ.2 i
    have hf : Function.Injective f := fun φ ψ hφψ => Subtype.ext (Finsupp.ext fun i => by
      by_cases hi : i < N
      · exact congrArg Subtype.val (congrFun hφψ ⟨i, hi⟩)
      · have h0 : X.piece (a - 2 * (i : ℤ)) b = ⊥ := h.eq_bot _ _ (Or.inl (by omega))
        have h1 := φ.2 i
        have h2 := ψ.2 i
        rw [h0, Submodule.mem_bot] at h1 h2
        exact h1.trans h2.symm)
    have : ∀ i : Fin N, Module.Finite k ↥(X.piece (a - 2 * (i : ℕ)) b) := fun i => h.finite _ _
    exact Module.Finite.of_injective f hf
  eq_bot a b hab := by
    refine eq_bot_iff.mpr fun φ hφ => (Submodule.mem_bot k).mpr (Finsupp.ext fun i => ?_)
    have h1 := hφ i
    rw [h.eq_bot _ _ (by omega), Submodule.mem_bot] at h1
    exact h1

end Bounded

/-- Each member of a family of symmetrizers is homotopy equivalent to a bounded complex. -/
theorem exists_pieceBound_symmetrizer {K : (l : ℕ) → BimoduleComplex k l}
    (hK : IsSymmetrizerFamily K) :
    ∀ l : ℕ, 1 ≤ l → ∃ (X : BimoduleComplex k l) (c : ℤ), HtpyEquiv (K l) X ∧ PieceBound X c
  | 1, _ => ⟨_, 0, hK.1, PieceBound.regular k 1⟩
  | m + 2, _ => by
    obtain ⟨X, c, e, hX⟩ := exists_pieceBound_symmetrizer hK (m + 1) (by omega)
    have hw : ∀ b, HtpyEquiv
        ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) b)).tensor (K (m + 1)).extend)
        ((rouquierModel k (m + 2) (rising (m + 2) 0 (m + 1) b)).tensor X.extend) := fun b =>
      (rouquierEH_htpyEquiv_rouquierModel _).tensor e.extend
    obtain ⟨φ, hφ⟩ :=
      IsCone.congr (hK.2.2 (m + 1) (by omega)) ((hw false).shift 2 0) (hw true)
    have hb : ∀ b, PieceBound ((rouquierModel k (m + 2) (rising (m + 2) 0 (m + 1) b)).tensor
        X.extend) _ := fun b => (pieceBound_rouquierModel _).tensor (pieceBound_extend hX)
    obtain ⟨d, hd1, hd2⟩ : ∃ d : ℤ, ((rising (m + 2) 0 (m + 1) false).length : ℤ) + c + 3 ≤ d ∧
        ((rising (m + 2) 0 (m + 1) true).length : ℤ) + c ≤ d :=
      ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
    have h1 := (((hb false).shift 2 0 _ (sub_le_self _ (by norm_num)) (add_zero _).le
      (sub_zero _).le).shift 0 (-1) d (by omega) (by omega) (by omega)).twist
        ((hb true).mono hd2) φ
    refine ⟨_, d + 2 * ((m + 1 : ℕ) : ℤ), ?_,
      h1.shift (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) _ (by omega) (by omega) (by omega)⟩
    exact ((HtpyEquiv.shift_shift _ _ _ _ _ (add_neg_cancel _) (neg_add_cancel _)).trans
      (HtpyEquiv.shift_zero _)).symm.trans (hφ.shift _ _)

/-- The extension of a symmetrizer to more strands is homotopy equivalent to a bounded
complex. -/
theorem exists_pieceBound_extendTo {K : (l : ℕ) → BimoduleComplex k l}
    (hK : IsSymmetrizerFamily K) {r : ℕ} (hr : 1 ≤ r) {N : ℕ} (hN : r ≤ N) :
    ∃ (X : BimoduleComplex k N) (c : ℤ), HtpyEquiv ((K r).extendTo N) X ∧ PieceBound X c := by
  obtain ⟨X, c, e, hX⟩ := exists_pieceBound_symmetrizer hK r hr
  refine ⟨X.extendTo N, c, e.extendTo hN, ?_⟩
  clear e
  induction N, hN using Nat.le_induction with
  | base => rwa [extendTo_self]
  | succ N hN ih =>
    rw [extendTo_succ X hN]
    exact pieceBound_extend ih

end FurtherTheory.KRSSEuler
