import Canon.Cluster.UpperAlgebras
import Canon.Lemmas.Cluster.RationalFunctionField
import Canon.Lemmas.Cluster.Scattering.Mutation.Monomial
import Canon.Lemmas.FieldTheory.RationalCoordinates
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ExchangeableBlock
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The seeds of `A_prin` as coordinate systems

A system of rational coordinates of a field, indexed by the coordinates `A i` and `t i` of
`A_prin`, stays one along every run of mutations at exchangeable indices, when the matrix is
skew-symmetric in the pairs that meet them.  The Laurent monomials in such a system are
independent, and they span the algebra that the coordinates and their inverses generate.

## Main statements

* `GarsideBaxter.DonaldsonThomas.coordinates_principalARun`: coordinates after a run.
* `GarsideBaxter.DonaldsonThomas.linearIndependent_prod_zpow`,
  `GarsideBaxter.DonaldsonThomas.adjoin_toSubmodule_eq_span_prod_zpow`: Laurent monomials.
-/

open Cluster MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

section LaurentMonomials

variable {F K κ : Type*} [Field F] [Field K] [Algebra F K] [Fintype κ] {z : κ → K}

omit [Field F] [Algebra F K] in
/-- The Laurent monomial of a unit vector is the coordinate. -/
theorem prod_zpow_single [DecidableEq κ] (s : κ) (n : ℤ) :
    ∏ l, z l ^ (Pi.single s n : κ → ℤ) l = z s ^ n := by
  rw [Finset.prod_eq_single s (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same]

/-- **The Laurent monomials in algebraically independent elements are linearly independent.** -/
theorem linearIndependent_prod_zpow (hz : AlgebraicIndependent F z) :
    LinearIndependent F fun a : κ → ℤ => ∏ s, z s ^ a s := by
  classical
  rw [linearIndependent_iff']
  intro t g hg a ha
  set N : κ → ℕ := fun s => t.sup fun b => (-b s).toNat
  have hN : ∀ b ∈ t, ∀ s, 0 ≤ b s + N s := fun b hb s => by
    have h : (-b s).toNat ≤ N s := Finset.le_sup (f := fun b : κ → ℤ => (-b s).toNat) hb
    omega
  let e : (κ → ℤ) → κ →₀ ℕ := fun b =>
    Finsupp.equivFunOnFinite.symm fun s => (b s + N s).toNat
  have he : ∀ b ∈ t, ∀ s, (e b s : ℤ) = b s + N s := fun b hb s => by
    simp [e, Int.toNat_of_nonneg (hN b hb s)]
  have hp : aeval z (∑ b ∈ t, monomial (e b) (g b)) = 0 := by
    rw [map_sum, Finset.sum_congr rfl fun b hb =>
      show aeval z (monomial (e b) (g b)) =
          (g b • ∏ s, z s ^ b s) * ∏ s, z s ^ (N s : ℤ) from ?_, ← Finset.sum_mul, hg, zero_mul]
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, smul_mul_assoc,
      ← Finset.prod_mul_distrib, Algebra.smul_def]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← zpow_add₀ (hz.ne_zero s), ← he b hb s, zpow_natCast]
  have h0 := congrArg (coeff (e a)) (hz.eq_zero_of_aeval_eq_zero _ hp)
  rw [coeff_sum, Finset.sum_eq_single_of_mem a ha fun b hb hba => ?_, coeff_monomial, if_pos rfl,
    coeff_zero] at h0
  · exact h0
  · rw [coeff_monomial, if_neg]
    refine fun h => hba (funext fun s => ?_)
    have h' := he b hb s
    rw [h, he a ha s] at h'
    omega

/-- **The coordinates and their inverses generate the span of the Laurent monomials.** -/
theorem adjoin_toSubmodule_eq_span_prod_zpow (hz : ∀ s, z s ≠ 0) :
    Subalgebra.toSubmodule (Algebra.adjoin F (Set.range z ∪ Set.range fun s => (z s)⁻¹)) =
      Submodule.span F (Set.range fun a : κ → ℤ => ∏ s, z s ^ a s) := by
  classical
  rw [Algebra.adjoin_eq_span]
  congr 1
  refine Set.Subset.antisymm (fun y hy => ?_) ?_
  · induction hy using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨Pi.single s 1, (prod_zpow_single s 1).trans (zpow_one _)⟩
      · exact ⟨Pi.single s (-1), (prod_zpow_single s (-1)).trans (zpow_neg_one _)⟩
    | one => exact ⟨0, by simp⟩
    | mul y y' _ _ hy hy' =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hy'
      exact ⟨a + b, prod_zpow_add hz a b⟩
  · rintro _ ⟨a, rfl⟩
    refine prod_mem fun s _ => ?_
    obtain ⟨n, hn | hn⟩ := (a s).eq_nat_or_neg
    · rw [hn, zpow_natCast]
      refine pow_mem ?_ n
      exact Submonoid.subset_closure (Or.inl (Set.mem_range_self s))
    · rw [hn, zpow_neg, zpow_natCast, ← inv_pow]
      refine pow_mem ?_ n
      exact Submonoid.subset_closure (Or.inr (Set.mem_range_self s))

end LaurentMonomials

section Coordinates

variable {F K I : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq I] [Fintype I]
  {ε : Matrix I I ℤ} {z : I ⊕ I → K}

omit [DecidableEq I] in
/-- In algebraically independent coordinates the exchange relation is not zero. -/
theorem exchange_ne_zero (hz : AlgebraicIndependent F z) (k : I) :
    z (.inr k) * (∏ j, z (.inl j) ^ (ε k j).toNat) + ∏ j, z (.inl j) ^ (-ε k j).toNat ≠ 0 := by
  intro h
  set p : MvPolynomial (I ⊕ I) F :=
    X (Sum.inr k) * (∏ j, X (Sum.inl j) ^ (ε k j).toNat) + ∏ j, X (Sum.inl j) ^ (-ε k j).toNat
  have hp : p = 0 := hz.eq_zero_of_aeval_eq_zero _ (by simpa [p] using h)
  simpa [p] using congrArg (eval (Sum.elim (fun _ : I => (1 : F)) fun _ => 0)) hp

/-- **A mutation of `A_prin` keeps rational coordinates.** -/
theorem coordinates_principalAMutation {k : I} (hkk : ε k k = 0)
    (hz : AlgebraicIndependent F z) (hzt : IntermediateField.adjoin F (Set.range z) = ⊤) :
    AlgebraicIndependent F (principalAMutation ε k z) ∧
      IntermediateField.adjoin F (Set.range (principalAMutation ε k z)) = ⊤ := by
  suffices h : IntermediateField.adjoin F (Set.range (principalAMutation ε k z)) = ⊤ from
    ⟨hz.of_adjoin_eq_top hzt h, h⟩
  set L := IntermediateField.adjoin F (Set.range (principalAMutation ε k z))
  have hL : ∀ s, principalAMutation ε k z s ∈ L := fun s =>
    IntermediateField.subset_adjoin F _ ⟨s, rfl⟩
  have htk : z (.inr k) ∈ L := by
    simpa [principalAMutation] using inv_mem (hL (.inr k))
  have ht : ∀ i, z (.inr i) ∈ L := by
    intro i
    by_cases hi : i = k
    · exact hi ▸ htk
    have h := div_mem (hL (.inr i)) (pow_mem htk (ε i k).toNat)
    simp only [principalAMutation, Sum.elim_inr, hi, if_false] at h
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (hz.ne_zero _))] at h
  have hA : ∀ j, j ≠ k → z (.inl j) ∈ L := fun j hj => by
    simpa [principalAMutation, hj] using hL (.inl j)
  have hprod : ∀ e : I → ℕ, e k = 0 → ∏ j, z (.inl j) ^ e j ∈ L := fun e he =>
    prod_mem fun j _ => by
      by_cases hj : j = k
      · subst hj
        simp [he]
      · exact pow_mem (hA j hj) _
  have hAk : z (.inl k) ∈ L := by
    have h := div_mem (add_mem (mul_mem htk (hprod (fun j => (ε k j).toNat) (by simp [hkk])))
      (hprod (fun j => (-ε k j).toNat) (by simp [hkk]))) (hL (.inl k))
    simp only [principalAMutation, Sum.elim_inl, Function.update_self] at h
    rwa [div_mul_cancel_right₀ (exchange_ne_zero hz k), inv_inv] at h
  rw [← top_le_iff, ← hzt, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j | i, rfl⟩
  · by_cases hj : j = k
    · exact hj ▸ hAk
    · exact hA j hj
  · exact ht i

/-- **Rational coordinates stay such along a run of mutations of `A_prin`.** -/
theorem coordinates_principalARun {ex : Finset I} (ks : List ex) :
    ∀ {ε : Matrix I I ℤ}, (∀ i ∈ ex, ∀ j, ε i j = -ε j i) → ∀ {z : I ⊕ I → K},
      AlgebraicIndependent F z → IntermediateField.adjoin F (Set.range z) = ⊤ →
        AlgebraicIndependent F (principalARun ε (ks.map Subtype.val) z) ∧
          IntermediateField.adjoin F (Set.range (principalARun ε (ks.map Subtype.val) z)) = ⊤ := by
  induction ks with
  | nil => exact fun _ _ hz hzt => ⟨hz, hzt⟩
  | cons k ks ih =>
    intro ε hε z hz hzt
    have h := coordinates_principalAMutation (apply_self_eq_zero_of_mem hε k) hz hzt
    exact ih (matrixMutation_skew_of_mem hε k) h.1 h.2

/-- The variables are rational coordinates after every run of mutations of `A_prin`. -/
theorem coordinates_principalARun_X (F : Type*) [Field F] {ex : Finset I}
    (hε : ∀ i ∈ ex, ∀ j, ε i j = -ε j i) (ks : List ex) :
    let z := principalARun ε (ks.map Subtype.val) fun s =>
      algebraMap (MvPolynomial (I ⊕ I) F) (FractionRing (MvPolynomial (I ⊕ I) F)) (X s)
    AlgebraicIndependent F z ∧ IntermediateField.adjoin F (Set.range z) = ⊤ :=
  coordinates_principalARun ks hε (isTranscendenceBasis_algebraMap_X (I ⊕ I) F).1
    (adjoin_range_algebraMap_X (I ⊕ I) F)

end Coordinates

end GarsideBaxter.DonaldsonThomas
