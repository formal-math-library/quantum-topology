import Canon.Lemmas.KacMoody.Canonical.Gamma.PositiveSigns
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Canonical
import Canon.Lemmas.QuantumGroup.Positivity.Objects.PositivityTheorem

/-!
# Characterisations of the canonical basis

For an element `b'` of the canonical basis `B` of `f` that is not in `θ_i f`, and `n ≥ 0`, exactly
one element `b` of `B` has `b - θ_i^(n) b' ∈ θ_i^(n+1) f`. This rule and `1 ∈ B` fix the signs: for
every Cartan datum the canonical basis is the only basis of the integral form that is fixed by the
bar involution, almost orthonormal, contains `1` and satisfies the rule. For a symmetric datum the
rule may be replaced by positivity: the products `θ_i^(n) b` are sums of elements `q^m b'`.

## Main results

* `FurtherTheorems.CanonicalBasis.existsUnique_mem_canonicalBasis_sub_eq`: the rule.
* `FurtherTheorems.CanonicalBasis.eq_canonicalBasis_iff`: every Cartan datum.
* `FurtherTheorems.CanonicalBasis.eq_canonicalBasis_iff_of_symmetric`: symmetric data.
-/

open scoped Pointwise

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB

variable {I : Type*} {C : CartanDatum I}

/-- **The elements of a string.** For an element `b'` of the canonical basis that is not in
`θ_i f`, and `n ≥ 0`, exactly one element `b` of the canonical basis has
`b - θ_i^(n) b' ∈ θ_i^(n+1) f`. -/
theorem existsUnique_mem_canonicalBasis_sub_eq (i : I) (n : ℕ) {b' : LusztigAlgebraB C}
    (hb' : b' ∈ canonicalBasis C) (hi : ¬ ∃ y, b' = theta C i * y) :
    ∃! b, b ∈ canonicalBasis C ∧ ∃ y, b - dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n * b' =
        theta C i ^ (n + 1) * y := by
  have h := IntegrableModule.RootForm.loopOutput C
  have hf := globalInv C
  rw [canonicalBasis_eq_globalBasis h hf] at hb' ⊢
  obtain ⟨η, hη⟩ := exists_mem_weightSpace_of_mem_globalBasis h hf hb'
  have he : kashiwaraE C i b' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C :=
    ((hf η.degree).lower η le_rfl b' hb' hη i).resolve_right fun h1 =>
      hi (exists_eq_theta_mul_of_mem_lowerForm C i h1)
  obtain ⟨G, hG, hGF, hL⟩ := exists_mem_globalBasis_sub_mem_lowerForm h hf i n hb' he
  obtain ⟨z, hz⟩ := exists_eq_theta_pow_mul_of_mem_lowerForm C i (n + 1) hL
  refine ⟨G, ⟨hG, z, hz⟩, ?_⟩
  rintro b ⟨hb, y, hy⟩
  have hfix := kashiwaraF_pow_kashiwaraE_pow_theta_pow_mul C i (n + 1) (y - z)
  rw [mul_sub, ← hy, ← hz, sub_sub_sub_cancel_right] at hfix
  -- `ẽ_i^(n+1)` sends `G` into `q L`
  have hEG : (kashiwaraE C i ^ (n + 1)) G ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
    have h1 := add_mem (kashiwaraE_pow_mem_X_smul h i (n + 1) hGF) he
    rwa [map_sub, show (kashiwaraE C i ^ (n + 1)) ((kashiwaraF C i ^ n) b') = kashiwaraE C i b' by
      rw [pow_succ', Module.End.mul_apply, kashiwaraE_pow_kashiwaraF_pow_apply],
      sub_add_cancel] at h1
  by_cases hEb : (kashiwaraE C i ^ (n + 1)) b ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C
  · refine eq_of_mk_eq_of_mem_globalBasis h hf hb hG ((Submodule.Quotient.eq _).mpr ?_)
    rw [← hfix, map_sub]
    exact kashiwaraF_pow_mem_X_smul C i (n + 1) (sub_mem hEb hEG)
  · refine absurd ?_ (notMem_X_smul_of_mem_globalBasis hG)
    have h1 := sub_mem (kashiwaraF_pow_mem_X_smul C i (n + 1) hEG)
      (h.kashiwaraF_pow_kashiwaraE_pow_sub_mem i (n + 1) (mk_mem_crystalImage_of_mem_globalBasis hb)
        hEb)
    rw [map_sub, map_sub] at hfix
    rwa [sub_sub_eq_add_sub, add_comm, ← sub_sub_eq_add_sub, hfix, sub_sub_cancel] at h1

/-- **The canonical basis is determined by its properties**, for every Cartan datum: it is the only
basis of the integral form that is fixed by the bar involution, almost orthonormal, contains `1`
and with an element `b'` not in `θ_i f` contains, for every `n ≥ 0`, an element `b` with
`b - θ_i^(n) b' ∈ θ_i^(n+1) f`. -/
theorem eq_canonicalBasis_iff {B : Set (LusztigAlgebraB C)} :
    B = canonicalBasis C ↔
      IsCanonicalBasisUpToSign C B ∧ (1 : LusztigAlgebraB C) ∈ B ∧
        ∀ (i : I) (n : ℕ), ∀ b' ∈ B, (¬ ∃ y, b' = theta C i * y) →
          ∃ b ∈ B, ∃ y, b - dividedPowerB
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n * b' =
              theta C i ^ (n + 1) * y := by
  have h := IntegrableModule.RootForm.loopOutput C
  have hf := globalInv C
  have hcan := isCanonicalBasisUpToSign_canonicalBasis C
  constructor
  · rintro rfl
    refine ⟨hcan, ?_, fun i n b' hb' hi => ?_⟩
    · rw [canonicalBasis_eq_globalBasis h hf]
      exact one_mem_globalBasis C
    · obtain ⟨b, hb, -⟩ := existsUnique_mem_canonicalBasis_sub_eq i n hb' hi
      exact ⟨b, hb⟩
  · rintro ⟨hB, h1, hrule⟩
    obtain ⟨e, he⟩ := hB.exists_equiv_eq_or_eq_neg hcan
    have hsigned : ∀ b ∈ B, b ∈ signedBasis C := by
      intro b hb
      obtain ⟨ν, hν⟩ : ∃ ν, (e ⟨b, hb⟩ : LusztigAlgebraB C) ∈ weightSpace C ν :=
        exists_mem_weightSpace_of_mem_globalBasis h hf
          (canonicalBasis_eq_globalBasis h hf ▸ (e ⟨b, hb⟩).2)
      refine ⟨⟨ν, ?_⟩, ?_, hB.2.2.1 b hb, fun x hx y hy => hB.2.2.2 x (hx ▸ hb) y (hy ▸ hb)⟩
      · rcases he ⟨b, hb⟩ with h2 | h2
        · rwa [h2] at hν
        · rw [h2] at hν
          exact (Submodule.neg_mem_iff _).1 hν
      · have h2 := Submodule.subset_span (R := laurentSubalgebra ℤ ℚ) hb
        rwa [hB.2.1] at h2
    have hclosed : ∀ (i : I) (n : ℕ) (b b' : LusztigAlgebraB C), b' ∈ canonicalBasis C →
        (¬ ∃ y, b' = theta C i * y) → b ∈ signedBasis C →
        (∃ y, b - dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n * b' = theta C i ^ (n + 1) * y) → b ∈ canonicalBasis C :=
      fun i n b b' hb' hi hb hr S hS => hS.2 i n b b' (hb' S hS) hi hb hr
    -- the elements of the canonical basis that lie in `B` are closed under the rule
    have hsub : canonicalBasis C ⊆ B := fun b hb =>
      (hb {b | b ∈ canonicalBasis C ∧ b ∈ B} ⟨⟨fun S hS => hS.1, h1⟩,
        fun i n b b' hb' hi hb hr => by
          have hbC := hclosed i n b b' hb'.1 hi hb hr
          obtain ⟨b'', hb'', hr''⟩ := hrule i n b' hb'.2 hi
          obtain rfl := (existsUnique_mem_canonicalBasis_sub_eq i n hb'.1 hi).unique ⟨hbC, hr⟩
            ⟨hclosed i n b'' b' hb'.1 hi (hsigned b'' hb'') hr'', hr''⟩
          exact ⟨hbC, hb''⟩⟩).2
    refine Set.Subset.antisymm (fun b hb => ?_) hsub
    have h3 := (e ⟨b, hb⟩).2
    rcases he ⟨b, hb⟩ with h2 | h2 <;> rw [h2] at h3
    · exact h3
    · exact absurd (hsub h3) (hB.2.2.2.neg_notMem hb)

/-- The sums of products `q^n z` with `z` in `S` are stable under multiplication by the Laurent
polynomials in `q` with natural coefficients. -/
theorem smul_mem_positiveSpan {S : Set (LusztigAlgebraB C)} {a : RatFunc ℚ}
    (ha : a ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) {v : LusztigAlgebraB C}
    (hv : v ∈ positiveSpan S) : a • v ∈ positiveSpan S := by
  have hpow : ∀ (m : ℤ), ∀ v ∈ positiveSpan S, ((RatFunc.X : RatFunc ℚ) ^ m) • v ∈
      positiveSpan S := by
    intro m v hv
    induction hv using AddSubmonoid.closure_induction with
    | mem v hv =>
      obtain ⟨n, z, hz, rfl⟩ := hv
      refine AddSubmonoid.subset_closure ⟨m + n, z, hz, ?_⟩
      rw [smul_smul, zpow_add₀ RatFunc.X_ne_zero]
    | zero => rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  induction ha using Subsemiring.closure_induction generalizing v with
  | mem a ha =>
    rcases ha with rfl | rfl
    · simpa using hpow 1 v hv
    · simpa using hpow (-1) v hv
  | zero => rw [zero_smul]; exact zero_mem _
  | one => rwa [one_smul]
  | add a b _ _ ha hb => rw [add_smul]; exact add_mem (ha hv) (hb hv)
  | mul a b _ _ ha hb => rw [mul_smul]; exact ha (hb hv)

/-- **The canonical basis of a symmetric datum is the positive one**: for a datum with `i · i = 2`
for every `i` it is the only basis of the integral form that is fixed by the bar involution,
almost orthonormal, contains `1` and for which all products `θ_i^(n) b` are sums of elements
`q^m b'`, with `b` and `b'` in the basis. -/
theorem eq_canonicalBasis_iff_of_symmetric [Finite I] (hC : ∀ i, C.pairing i i = 2)
    {B : Set (LusztigAlgebraB C)} :
    B = canonicalBasis C ↔
      IsCanonicalBasisUpToSign C B ∧ (1 : LusztigAlgebraB C) ∈ B ∧
        ∀ (i : I) (n : ℕ), ∀ b ∈ B, dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n * b ∈
            AddSubmonoid.closure
              {v | ∃ m : ℤ, ∃ b' ∈ B, v = ((RatFunc.X : RatFunc ℚ) ^ m) • b'} := by
  constructor
  · rintro rfl
    obtain ⟨B, hB, ⟨h1, h2⟩, h3, -⟩ := PositivityRoute.exists_positive_basis C hC
    obtain rfl : B = canonicalBasis C := eq_canonicalBasis_of_positive hB h1 h2
      fun b hb b' hb' => let ⟨c, hc, hc'⟩ := h3 b hb b' hb'; ⟨c, hc.1, hc'⟩
    refine ⟨hB, h1, fun i n b hb => ?_⟩
    obtain ⟨c, ⟨hc, -⟩, hpos⟩ := h3 _ (h2 i n) b hb
    rw [hc]
    exact sum_mem fun b' _ => smul_mem_positiveSpan (hpos b')
      (AddSubmonoid.subset_closure ⟨0, b', b'.2, by rw [zpow_zero, one_smul]⟩)
  · rintro ⟨hB, h1, hpos⟩
    exact (hB.canonicalBasis_eq_of_positive
      (AddSubmonoid.subset_closure ⟨0, 1, h1, by rw [zpow_zero, one_smul]⟩) hpos).symm

end FurtherTheorems.CanonicalBasis
