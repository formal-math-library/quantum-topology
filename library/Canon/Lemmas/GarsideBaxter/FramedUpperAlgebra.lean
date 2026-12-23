/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldSeed
import Canon.GarsideBaxter.FrozenUpperAlgebras
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProdZPow

/-!
# The upper cluster algebra of a framed seed

The seeds of `A_prin` carry coefficients of their own.  Fomin and Zelevinsky keep the initial ones
as frozen variables, and add a row of exponents to the exchange matrix for each.  The variables of
both kinds of seeds differ by monomials in the frozen ones, so the Laurent polynomials are the same.

## Main results

* `GarsideBaxter.mem_frozenAPrinUpperAlgebra_iff_framed`: the functions on `A_prin` are those of
  the upper cluster algebra of the framed seed.
* `Cluster.mem_aPrinUpperAlgebra_iff_framed`: the same without frozen indices.
-/

open Cluster GarsideBaxter.DonaldsonThomas Matrix MvPolynomial Relation Set

namespace GarsideBaxter

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J] {T : J → K} {ε : Matrix J J ℤ}
  {z : J ⊕ J → K} {S : (J ⊕ J → K) × Matrix (J ⊕ J) (J ⊕ J) ℤ}

/-- A seed of `A_prin`, with the exchange matrix `ε` and the coordinates `z`, against a framed seed
with the frozen variables `T`: the variables differ by monomials in `T`, and the coefficients of the
first seed are monomials in `T`, from which those in `T` can be recovered. -/
private def Compares (T : J → K) (ε : Matrix J J ℤ) (z : J ⊕ J → K)
    (S : (J ⊕ J → K) × Matrix (J ⊕ J) (J ⊕ J) ℤ) : Prop :=
  ε.IsSkewSymmetrizable ∧ (∀ a b, S.2 (.inl a) (.inl b) = ε a b) ∧ (∀ a, S.1 (.inr a) = T a) ∧
    (∃ m : J → J → ℤ, (∀ a, z (.inl a) = S.1 (.inl a) * ∏ l, T l ^ m a l) ∧
      ∀ a, z (.inr a) = ∏ l, T l ^ (S.2 (.inl a) (.inr l) - ∑ b, ε a b * m b l)) ∧
    ∀ A : Submonoid K, (∀ a, z (.inr a) ∈ A ∧ (z (.inr a))⁻¹ ∈ A) → ∀ a, T a ∈ A ∧ (T a)⁻¹ ∈ A

/-- The seed that the exchange relation at `i` makes. -/
private def exchange (S : (J ⊕ J → K) × Matrix (J ⊕ J) (J ⊕ J) ℤ) (i : J) :
    (J ⊕ J → K) × Matrix (J ⊕ J) (J ⊕ J) ℤ :=
  (Function.update S.1 (.inl i) ((∏ s, S.1 s ^ (S.2 (.inl i) s).toNat +
    ∏ s, S.1 s ^ (-S.2 (.inl i) s).toNat) / S.1 (.inl i)), matrixMutation id S.2 (.inl i))

omit [DecidableEq J] in
private theorem monomial_add (hT : ∀ l, T l ≠ 0) (e e' : J → ℤ) :
    ∏ l, T l ^ (e l + e' l) = (∏ l, T l ^ e l) * ∏ l, T l ^ e' l := by
  simp only [zpow_add₀ (hT _), Finset.prod_mul_distrib]

private theorem Compares.exchange (hT : ∀ l, T l ≠ 0) (h : Compares T ε z S) (i : J) :
    Compares T (matrixMutation id ε i) (principalAMutation ε i z) (exchange S i) := by
  obtain ⟨hε, hS, hx, ⟨m, hA, ht⟩, hg⟩ := h
  obtain ⟨x, M⟩ := S
  simp only at hS hx hA ht
  have h0 : ε i i = 0 := by
    obtain ⟨d, hd, h⟩ := hε
    have h1 := h i i
    have h2 := hd i
    nlinarith
  set E : J → ℤ := fun l => ∑ b, ((-ε i b).toNat : ℤ) * m b l with hE
  set c : J → ℤ := fun l => M (.inl i) (.inr l) with hc
  have pow (n : J → ℕ) : ∏ j, z (.inl j) ^ n j =
      (∏ j, x (.inl j) ^ n j) * ∏ l, T l ^ ∑ b, (n b : ℤ) * m b l := by
    simp only [hA, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    rw [Finset.prod_comm]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← prod_zpow_eq (hT l)]
    exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, zpow_mul, zpow_natCast]
  have hP : ∏ j, z (.inl j) ^ (-ε i j).toNat =
      (∏ j, x (.inl j) ^ (-ε i j).toNat) * ∏ l, T l ^ E l := pow _
  have hti : z (.inr i) = ∏ l, T l ^ (c l - ∑ b, ε i b * m b l) := ht i
  have hEp (l : J) : ∑ b, ((ε i b).toNat : ℤ) * m b l = E l + ∑ b, ε i b * m b l := by
    rw [hE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← add_mul]
    congr 1
    omega
  refine ⟨isSkewSymmetrizable_matrixMutation hε i, fun a b => ?_, fun a => ?_,
    ⟨fun a l => if a = i then -m i l + E l + min (c l) 0 else m a l, fun a => ?_, fun a => ?_⟩,
    fun A hA' => hg A fun a => ?_⟩
  · simp [GarsideBaxter.exchange, matrixMutation, hS]
  · simp [GarsideBaxter.exchange, hx]
  · by_cases ha : a = i
    · have h1 : (∏ l, T l ^ (c l - ∑ b, ε i b * m b l)) *
          ∏ l, T l ^ ∑ b, ((ε i b).toNat : ℤ) * m b l =
            ∏ l, T l ^ (m i l + ((-m i l + E l + min (c l) 0) + max (c l) 0)) := by
        rw [← monomial_add hT]
        refine Finset.prod_congr rfl fun l _ => congrArg _ ?_
        rw [hEp]
        omega
      have h2 : ∏ l, T l ^ E l =
          ∏ l, T l ^ (m i l + ((-m i l + E l + min (c l) 0) + max (-c l) 0)) :=
        Finset.prod_congr rfl fun l _ => congrArg _ (by omega)
      have h3 : (∏ l, T l ^ m i l)⁻¹ * ∏ l, T l ^ m i l = 1 :=
        inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hT l))
      have h4 (e : J → ℤ) : ∏ l, T l ^ (e l).toNat = ∏ l, T l ^ max (e l) 0 :=
        Finset.prod_congr rfl fun l _ => by rw [← zpow_natCast, Int.toNat_eq_max]
      rw [monomial_add hT, monomial_add hT] at h1 h2
      simp only [principalAMutation, GarsideBaxter.exchange, Sum.elim_inl, ha, Function.update_self,
        Fintype.prod_sum_type, hS, hx, if_true]
      rw [hP, pow, hti, h4 c, h4 fun l => -c l, hA, mul_inv, div_eq_mul_inv]
      linear_combination (x (.inl i))⁻¹ * (∏ l, T l ^ m i l)⁻¹ *
        ((∏ j, x (.inl j) ^ (ε i j).toNat) * h1 + (∏ j, x (.inl j) ^ (-ε i j).toNat) * h2) +
        (x (.inl i))⁻¹ * (∏ l, T l ^ (-m i l + E l + min (c l) 0)) *
          ((∏ j, x (.inl j) ^ (ε i j).toNat) * (∏ l, T l ^ max (c l) 0) +
            (∏ j, x (.inl j) ^ (-ε i j).toNat) * ∏ l, T l ^ max (-c l) 0) * h3
    · simp [principalAMutation, GarsideBaxter.exchange, ha, hA]
  · by_cases ha : a = i
    · subst ha
      simp only [principalAMutation, GarsideBaxter.exchange, Sum.elim_inr, if_true]
      rw [hti, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      have h1 : matrixMutation id M (.inl a) (.inl a) (.inr l) = -c l := by
        simp [matrixMutation, hc]
      rw [← zpow_neg, neg_sub', ← Finset.sum_neg_distrib, h1]
      congr 2
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = a
      · simp [hb, h0, matrixMutation]
      · simp [hb, matrixMutation]
    · simp only [principalAMutation, GarsideBaxter.exchange, Sum.elim_inr, if_neg ha]
      rw [ht, hti, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hT l)]
      congr 1
      have h1 (b : J) : matrixMutation id ε i a b *
          (if b = i then -m i l + E l + min (c l) 0 else m b l) =
            ε a b * m b l + max (ε a i) 0 * (ε i b * m b l) +
              ε a i * (((-ε i b).toNat : ℤ) * m b l) -
                if b = i then ε a i * (E l + min (c l) 0) else 0 := by
        by_cases hb : b = i
        · simp [hb, h0, matrixMutation]
          ring
        · simp only [if_neg hb, matrixMutation_of_ne id ε i a b ha hb, Int.toNat_eq_max, id]
          ring
      rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ i), matrixMutation_of_ne id M _ _ _ (by simpa using ha) (by simp)]
      have h2 : max (-c l) 0 + min (c l) 0 = 0 := by omega
      simp only [id, hS]
      linear_combination (c l - ∑ b, ε i b * m b l) * Int.toNat_eq_max (ε a i) - ε a i * h2
  · have h1 : z (.inr i) ∈ A ∧ (z (.inr i))⁻¹ ∈ A := by
      simpa [principalAMutation, and_comm] using hA' i
    by_cases ha : a = i
    · exact ha ▸ h1
    have h2 : z (.inr i) ≠ 0 := by
      rw [hti]
      exact Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hT l)
    obtain ⟨h3, h4⟩ := hA' a
    simp only [principalAMutation, Sum.elim_inr, if_neg ha] at h3 h4
    have h5 := pow_ne_zero (ε a i).toNat h2
    constructor
    · have := mul_mem h3 (pow_mem h1.2 (ε a i).toNat)
      rwa [inv_pow, mul_inv_cancel_right₀ h5] at this
    · have := mul_mem h4 (pow_mem h1.1 (ε a i).toNat)
      rwa [mul_inv, inv_mul_cancel_right₀ h5] at this

omit [DecidableEq J] in
/-- The Laurent polynomials in the coordinates of a seed of `A_prin` are those in the variables of
the framed seed. -/
private theorem Compares.adjoin_eq {F : Type*} [Field F] [Algebra F K] (hT : ∀ l, T l ≠ 0)
    (h : Compares T ε z S) :
    Algebra.adjoin F (range z ∪ range fun s => (z s)⁻¹) =
      Algebra.adjoin F (range S.1 ∪ range fun s => (S.1 s)⁻¹) := by
  obtain ⟨-, -, hx, ⟨m, hA, ht⟩, hg⟩ := h
  have mem (A : Subalgebra F K) (h : ∀ l, T l ∈ A ∧ (T l)⁻¹ ∈ A) (e : J → ℤ) :
      ∏ l, T l ^ e l ∈ A ∧ (∏ l, T l ^ e l)⁻¹ ∈ A := by
    have h1 (e : J → ℤ) : ∏ l, T l ^ e l ∈ A := prod_mem fun l _ => by
      obtain ⟨n, hn | hn⟩ := (e l).eq_nat_or_neg
      · simpa [hn] using pow_mem (h l).1 n
      · simpa [hn] using pow_mem (h l).2 n
    exact ⟨h1 e, by simpa using h1 fun l => -e l⟩
  have gen (y : J ⊕ J → K) (s : J ⊕ J) :
      y s ∈ Algebra.adjoin F (range y ∪ range fun s => (y s)⁻¹) ∧
        (y s)⁻¹ ∈ Algebra.adjoin F (range y ∪ range fun s => (y s)⁻¹) :=
    ⟨Algebra.subset_adjoin (.inl ⟨s, rfl⟩), Algebra.subset_adjoin (.inr ⟨s, rfl⟩)⟩
  have le (y y' : J ⊕ J → K) (h : ∀ s, y s ∈ Algebra.adjoin F (range y' ∪ range fun s => (y' s)⁻¹) ∧
      (y s)⁻¹ ∈ Algebra.adjoin F (range y' ∪ range fun s => (y' s)⁻¹)) :
      Algebra.adjoin F (range y ∪ range fun s => (y s)⁻¹) ≤
        Algebra.adjoin F (range y' ∪ range fun s => (y' s)⁻¹) :=
    Algebra.adjoin_le (union_subset (range_subset_iff.2 fun s => (h s).1)
      (range_subset_iff.2 fun s => (h s).2))
  refine le_antisymm (le _ _ ?_) (le _ _ ?_)
  · have h1 := mem _ fun l => hx l ▸ gen S.1 (.inr l)
    rintro (a | a)
    · rw [hA, mul_inv]
      exact ⟨mul_mem (gen S.1 _).1 (h1 _).1, mul_mem (gen S.1 _).2 (h1 _).2⟩
    · rw [ht]
      exact h1 _
  · have h1 := hg (Algebra.adjoin F (range z ∪ range fun s => (z s)⁻¹)).toSubmonoid fun a =>
      gen z (.inr a)
    have h2 := mem _ h1
    rintro (a | a)
    · have h3 : S.1 (.inl a) = z (.inl a) * (∏ l, T l ^ m a l)⁻¹ := by
        rw [hA, mul_inv_cancel_right₀]
        exact Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hT l)
      rw [h3, mul_inv, inv_inv]
      exact ⟨mul_mem (gen z _).1 (h2 _).2, mul_mem (gen z _).2 (h2 _).1⟩
    · rw [hx]
      exact h1 a

/-- **The upper cluster algebra with principal coefficients**: the regular functions on `A_prin` are
the Laurent polynomials in the variables of every seed that exchange relations make of the initial
one.  This has the variables `A i` and a frozen variable for each, and the exchange matrix `ε`
framed by the identity matrix. -/
theorem mem_frozenAPrinUpperAlgebra_iff_framed (hε : ε.IsSkewSymmetrizable) (ex : Finset J)
    (F : Type*) [Field F] {f : FractionRing (MvPolynomial (J ⊕ J) F)} :
    f ∈ frozenAPrinUpperAlgebra ε ex F ↔
      ∀ S, ReflTransGen (fun U V : (J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) F)) ×
          Matrix (J ⊕ J) (J ⊕ J) ℤ => ∃ i ∈ ex, V =
            (Function.update U.1 (.inl i) ((∏ s, U.1 s ^ (U.2 (.inl i) s).toNat +
              ∏ s, U.1 s ^ (-U.2 (.inl i) s).toNat) / U.1 (.inl i)),
            matrixMutation id U.2 (.inl i)))
          (fun s => algebraMap _ _ (X s : MvPolynomial (J ⊕ J) F), fromBlocks ε 1 (-1) 0) S →
        f ∈ Algebra.adjoin F (range S.1 ∪ range fun s => (S.1 s)⁻¹) := by
  set x₀ : J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) F) := fun s =>
    algebraMap _ _ (X s : MvPolynomial (J ⊕ J) F) with hx₀
  set R := fun U V : (J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) F)) × Matrix (J ⊕ J) (J ⊕ J) ℤ =>
    ∃ i ∈ ex, V = exchange U i
  have hT : ∀ l, x₀ (.inr l) ≠ 0 := fun l => by simp [hx₀]
  have start : Compares (fun l => x₀ (.inr l)) ε x₀ (x₀, fromBlocks ε 1 (-1) 0) := by
    refine ⟨hε, fun a b => rfl, fun a => rfl, ⟨0, fun a => by simp, fun a => ?_⟩, fun A h => h⟩
    rw [Finset.prod_eq_single a (fun l _ hl => by simp [one_apply_ne hl.symm]) (by simp)]
    simp
  have forth (ks : List ex) : ∀ η z U, Compares (fun l => x₀ (.inr l)) η z U →
      ∃ S θ, ReflTransGen R U S ∧
        Compares (fun l => x₀ (.inr l)) θ (principalARun η (ks.map Subtype.val) z) S := by
    induction ks with
    | nil => exact fun η z U h => ⟨U, η, .refl, h⟩
    | cons k ks ih =>
      intro η z U h
      obtain ⟨S, θ, h1, h2⟩ := ih _ _ _ (h.exchange hT k)
      exact ⟨S, θ, .head ⟨k, k.2, rfl⟩ h1, h2⟩
  have back {U S} (h : ReflTransGen R U S) : ∀ η z, Compares (fun l => x₀ (.inr l)) η z U →
      ∃ (ks : List ex) (θ : _),
        Compares (fun l => x₀ (.inr l)) θ (principalARun η (ks.map Subtype.val) z) S := by
    induction h using ReflTransGen.head_induction_on with
    | refl => exact fun η z h => ⟨[], η, h⟩
    | head h _ ih =>
      obtain ⟨k, hk, rfl⟩ := h
      intro η z h
      obtain ⟨ks, θ, h1⟩ := ih _ _ (h.exchange hT k)
      exact ⟨⟨k, hk⟩ :: ks, θ, h1⟩
  rw [frozenAPrinUpperAlgebra, Algebra.mem_iInf]
  constructor
  · intro h S hS
    obtain ⟨ks, θ, h1⟩ := back hS ε x₀ start
    exact h1.adjoin_eq (F := F) hT ▸ h ks
  · intro h ks
    obtain ⟨S, θ, h1, h2⟩ := forth ks ε x₀ _ start
    exact (h2.adjoin_eq (F := F) hT).symm ▸ h S h1

/-- **The upper cluster algebra with principal coefficients, without frozen indices**: the regular
functions on `A_prin` are the Laurent polynomials in the variables of every seed that exchange
relations make of the framed initial one. -/
theorem _root_.Cluster.mem_aPrinUpperAlgebra_iff_framed (hε : ε.IsSkewSymmetrizable)
    (F : Type*) [Field F] {f : FractionRing (MvPolynomial (J ⊕ J) F)} :
    f ∈ aPrinUpperAlgebra ε F ↔
      ∀ S, ReflTransGen (fun U V : (J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) F)) ×
          Matrix (J ⊕ J) (J ⊕ J) ℤ => ∃ i, V =
            (Function.update U.1 (.inl i) ((∏ s, U.1 s ^ (U.2 (.inl i) s).toNat +
              ∏ s, U.1 s ^ (-U.2 (.inl i) s).toNat) / U.1 (.inl i)),
            matrixMutation id U.2 (.inl i)))
          (fun s => algebraMap _ _ (X s : MvPolynomial (J ⊕ J) F), fromBlocks ε 1 (-1) 0) S →
        f ∈ Algebra.adjoin F (range S.1 ∪ range fun s => (S.1 s)⁻¹) := by
  have h : aPrinUpperAlgebra ε F = frozenAPrinUpperAlgebra ε Finset.univ F := by
    refine le_antisymm (le_iInf fun ks => iInf_le_of_le (ks.map Subtype.val) le_rfl)
      (le_iInf fun ks => iInf_le_of_le (ks.map fun i => ⟨i, Finset.mem_univ i⟩) ?_)
    simp [Function.comp_def]
  rw [h, mem_frozenAPrinUpperAlgebra_iff_framed hε]
  simp

end GarsideBaxter
