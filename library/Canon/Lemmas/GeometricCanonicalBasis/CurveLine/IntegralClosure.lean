/-
The functions on a curve that are integral over the affine line.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.ClassGroup

/-!
# Finite covers of the affine line by a curve

Let `t` be a non-constant function on a curve over an algebraically closed field of any
characteristic. The functions integral over `k[t]` are those that are regular where `t` is. They are
finite over `k[t]`: a basis over `k(t)` and the functions of bounded order at the poles of `t`
generate them. So they are a Dedekind domain.

## Main results

* `CurveLine.isIntegral_iff`: the functions integral over the line.
* `CurveLine.finite_integralClosure`: they are finite over the line.
* `CurveLine.exists_span_singleton_eq`: the ideal of a function with one simple zero and other
  multiplicities divisible by an integer.
-/

open AlgebraicSet CurveField IsDedekindDomain Polynomial StatementNotions.CurveField.Divisible
  UniqueFactorizationMonoid

namespace ComparisonTheorems.GeometricCanonicalBasis.CurveLine

section Closure

variable {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [IsCurveField k L]
  [Algebra k[X] L] [IsScalarTower k k[X] L]

/-- The functions integral over the line are those that are regular where the coordinate is. -/
theorem isIntegral_iff {g : L} : IsIntegral k[X] g ↔
    ∀ x : Place k L, algebraMap k[X] L X ∈ x.ring → g ∈ x.ring := by
  set t := algebraMap k[X] L X
  have ht : ∀ p : k[X], aeval t p = algebraMap k[X] L p := fun p => by
    rw [aeval_algebraMap_apply, aeval_X_left_apply]
  let f : k[X] →+* Algebra.adjoin k {t} := (algebraMap k[X] L).codRestrict
    (Algebra.adjoin k {t}).toSubring fun p => ht p ▸ aeval_mem_adjoin_singleton k t
  let := f.toAlgebra
  have : IsScalarTower k[X] (Algebra.adjoin k {t}) L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral k[X] (Algebra.adjoin k {t}) :=
    Algebra.isIntegral_of_surjective fun y => by
      obtain ⟨p, hp⟩ := (Algebra.adjoin_singleton_eq_range_aeval k t).le y.2
      exact ⟨p, Subtype.ext ((ht p).symm.trans hp)⟩
  exact Iff.trans ⟨fun h => h.tower_top, fun h => isIntegral_trans (A := Algebra.adjoin k {t}) g h⟩
    CurveField.mem_integralClosure_iff

variable [FaithfulSMul k[X] L]

omit [IsAlgClosed k] [IsCurveField k L] in
variable (k L) in
/-- The coordinate is transcendental. -/
theorem transcendental_X : Transcendental k (algebraMap k[X] L X) :=
  transcendental_iff_injective.2 (by
    have h : (aeval (algebraMap k[X] L X) : k[X] →ₐ[k] L) = IsScalarTower.toAlgHom k k[X] L :=
      Polynomial.algHom_ext (by simp)
    rw [h]
    exact FaithfulSMul.algebraMap_injective k[X] L)

/-- The functions regular where the coordinate is have the function field as their fractions. -/
theorem isFractionRing_integralClosure : IsFractionRing (integralClosure k[X] L) L := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  have ht := transcendental_X k L
  have hfin := (finite_setOf_notMem (k := k) z).inter_of_left {x | algebraMap k[X] L X ∈ x.ring}
  obtain ⟨p, hp, -, hpz⟩ := exists_aeval_mul_mem ht hfin.toFinset
    (fun x hx => ((Set.Finite.mem_toFinset _).1 hx).2) z 0
  have hp' : aeval (algebraMap k[X] L X) p = algebraMap k[X] L p := by
    rw [aeval_algebraMap_apply, aeval_X_left_apply]
  refine ⟨⟨aeval (algebraMap k[X] L X) p * z, isIntegral_iff.2 fun x hx => ?_⟩,
    ⟨algebraMap k[X] L p, isIntegral_algebraMap⟩, ?_⟩
  · by_cases hz : z ∈ x.ring
    · exact mul_mem (aeval_mem_ring x hx p) hz
    · exact (hpz x (hfin.mem_toFinset.2 ⟨hz, hx⟩)).1
  · change z = aeval (algebraMap k[X] L X) p * z / algebraMap k[X] L p
    rw [hp', mul_div_cancel_left₀]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] L)).2 hp

/-- **The curve is finite over the line**, in every characteristic. -/
theorem finite_integralClosure : Module.Finite k[X] (integralClosure k[X] L) := by
  classical
  have ht := transcendental_X k L
  have h0 : ∀ p : k[X], aeval (algebraMap k[X] L X) p = algebraMap k[X] L p := fun p => by
    rw [aeval_algebraMap_apply, aeval_X_left_apply]
  have hint : ∀ {g : L}, IsIntegral k[X] g ↔ _ := isIntegral_iff (k := k)
  set t := algebraMap k[X] L X
  obtain ⟨b, hb⟩ := exists_regular_basis ht
  have hfin := finite_setOf_notMem (k := k) t
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i, ∀ x ∈ hfin.toFinset, -(M : ℤ) ≤ ord x (b i) :=
    ⟨∑ i, ∑ x ∈ hfin.toFinset, (ord x (b i)).natAbs, fun i x hx => by
      have h1 := Finset.single_le_sum (f := fun x => (ord x (b i)).natAbs)
        (fun _ _ => Nat.zero_le _) hx
      have h2 := Finset.single_le_sum (f := fun i => ∑ x ∈ hfin.toFinset, (ord x (b i)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
  -- the functions of bounded order at infinity
  let D : Place k L →₀ ℤ := Finsupp.onFinset hfin.toFinset (fun x => if t ∈ x.ring then 0 else M)
    fun x hx => by simp_all
  have hD : ∀ x, D x = if t ∈ x.ring then 0 else (M : ℤ) := fun x => rfl
  obtain ⟨m, w, hw⟩ := exists_span_range_eq_H0 D
  have hwD : ∀ {g : L}, g ∈ Submodule.span k (Set.range w) ↔ ∀ x, g ∈ ordGE x (-D x) := hw ▸ mem_H0
  have hle : Submodule.span k[X] (Set.range b ∪ Set.range w) =
      Subalgebra.toSubmodule (integralClosure k[X] L) := by
    refine le_antisymm (Submodule.span_le.2 (Set.union_subset ?_ ?_)) fun g hg => ?_
    · rintro _ ⟨i, rfl⟩
      exact hint.2 (hb i)
    · rintro _ ⟨i, rfl⟩
      refine hint.2 fun x hx => ?_
      have h1 := hwD.1 (Submodule.subset_span ⟨i, rfl⟩) x
      rwa [hD, if_pos hx, neg_zero, ordGE_zero] at h1
    · choose p hp using fun i => exists_aeval_add_proper (b.repr g i).2 ht
      have h1 : ∑ i, p i • b i ∈ Submodule.span k[X] (Set.range b ∪ Set.range w) :=
        sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      have h2 : g - ∑ i, p i • b i ∈ Submodule.span k (Set.range w) := hwD.2 fun x => by
        rw [hD]
        split_ifs with hx
        · rw [neg_zero, ordGE_zero]
          refine sub_mem (hint.1 hg x hx) (sum_mem fun i _ => ?_)
          rw [Algebra.smul_def, ← h0]
          exact mul_mem (S := ValuationSubring L) (aeval_mem_ring x hx _) (hb i x hx)
        · have hxt := ord_neg_of_notMem x hx
          have ht0 : t ≠ 0 := fun h => by simp [h] at hxt
          have hg' : g - ∑ i, p i • b i = ∑ i, ((b.repr g i : L) - aeval t (p i)) * b i := by
            conv_lhs => rw [← b.sum_repr g]
            simp [sub_mul, Algebra.smul_def, h0]
          rw [hg', ← zero_add (-(M : ℤ))]
          refine sum_mem fun i _ => mul_mem_ordGE ?_ (Or.inr (hM i x (hfin.mem_toFinset.2 hx)))
          rw [ordGE_zero, ← inv_mul_cancel_left₀ ht0 (_ - _)]
          exact mul_mem (S := ValuationSubring L)
            (mem_ring_of_ord_nonneg x (by rw [ord_inv]; omega)) (hp i x hxt)
      have h3 := add_mem (Submodule.span_le_restrictScalars k k[X] _ (Submodule.span_mono
        Set.subset_union_right h2)) h1
      rwa [sub_add_cancel] at h3
  exact Module.Finite.iff_fg.2
    (hle ▸ Submodule.fg_span ((Set.finite_range b).union (Set.finite_range w)))

/-- The functions integral over the line are a Dedekind domain. -/
theorem isDedekindDomain_integralClosure : IsDedekindDomain (integralClosure k[X] L) := by
  have := isFractionRing_integralClosure (k := k) (L := L)
  have := finite_integralClosure (k := k) (L := L)
  exact (isDedekindDomain_iff _ L).2 ⟨inferInstance, IsNoetherianRing.of_finite k[X] _,
    inferInstance, fun {x} hx => ⟨⟨x, isIntegral_trans (R := k[X]) x hx⟩, rfl⟩⟩

end Closure

variable {k L R : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [IsCurveField k L]
  [CommRing R] [IsDedekindDomain R] [Algebra R L] [IsFractionRing R L] [Algebra k R]
  [IsScalarTower k R L]

/-- **The divisor of a function** with one simple zero and other multiplicities divisible by `N`. -/
theorem exists_span_singleton_eq {Q : Place k L} (hR : ∀ r : R, algebraMap R L r ∈ Q.ring)
    {z : R →ₐ[k] k} (hz : ∀ r : R, z r = 0 ↔ algebraMap R L r ∈ ordGE Q 1) {N : ℕ} {f : R}
    (hf : ord Q (algebraMap R L f) = 1)
    (h : ∀ x : Place k L, (∀ r : R, algebraMap R L r ∈ x.ring) → x ≠ Q →
      (N : ℤ) ∣ ord x (algebraMap R L f)) :
    ∃ J : Ideal R, Ideal.span {f} = RingHom.ker z * J ^ N := by
  classical
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf
  have hfI : Ideal.span {f} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hf0
  have hfz : f ∈ RingHom.ker z := (hz f).2 (Or.inr hf.ge)
  obtain ⟨I, hI⟩ := Ideal.dvd_span_singleton.2 hfz
  have hz0 : RingHom.ker z ≠ ⊥ := fun h0 => hf0 (by rwa [h0] at hfz)
  have hI0 : I ≠ ⊥ := fun h0 => hfI (by rw [hI, h0]; exact mul_zero _)
  suffices hN : ∀ P ∈ normalizedFactors I, N ∣ (normalizedFactors I).count P by
    obtain ⟨u, hu⟩ := Multiset.exists_smul_of_dvd_count _ hN
    refine ⟨u.prod, ?_⟩
    rw [hI, ← Multiset.prod_nsmul, ← hu, Ideal.prod_normalizedFactors_eq_self hI0]
  intro P hP
  have hPp := prime_of_normalized_factor P hP
  let v : HeightOneSpectrum R := ⟨P, Ideal.isPrime_of_prime hPp, hPp.ne_zero⟩
  obtain ⟨x, hx⟩ := exists_place_valuation_eq k (K := L) v
  have hxR : ∀ r : R, algebraMap R L r ∈ x.ring := fun r => by
    rw [← valuation_le_one_iff, hx]
    exact v.valuation_le_one r
  have hcount : ord x (algebraMap R L f) =
      ((normalizedFactors (RingHom.ker z)).count P + (normalizedFactors I).count P : ℕ) := by
    rw [← Multiset.count_add, ← normalizedFactors_mul hz0 hI0, ← hI, ord, hx,
      HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hf0, WithZero.log_exp,
      neg_neg, Ideal.count_associates_factors_eq hfI v.isPrime v.ne_bot]
  have hmem : ∀ r : R, r ∈ P ↔ algebraMap R L r ∈ ordGE x 1 := fun r => by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    have hr' : algebraMap R L r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).2 hr
    rw [mem_ordGE, or_iff_right hr', Order.one_le_iff_pos, ord, neg_pos,
      ← WithZero.log_one (M := ℤ),
      WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hr') one_ne_zero, hx]
    exact (v.valuation_lt_one_iff_mem r).symm
  have hzI : Irreducible (RingHom.ker z) :=
    (Ideal.prime_of_isPrime hz0 (RingHom.ker_isPrime z)).irreducible
  rw [normalizedFactors_irreducible hzI, normalize_eq, Multiset.count_singleton] at hcount
  split_ifs at hcount with hPz
  · have hxQ : x = Q := Place.eq_of_ring_le fun u hu => by
      rw [← valuation_le_one_iff, hx] at hu
      obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer u hu
      have hd0 : algebraMap R L d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).2
        fun h0 => hd (h0 ▸ P.zero_mem)
      have hdQ : algebraMap R L d ∉ ordGE Q 1 := fun h0 => hd (show d ∈ P from hPz ▸ (hz d).2 h0)
      rw [mem_ordGE, or_iff_right hd0] at hdQ
      rw [(eq_mul_inv_iff_mul_eq₀ hd0).2 hnd]
      exact mul_mem (hR n) (mem_ring_of_ord_nonneg Q (by rw [ord_inv]; omega))
    rw [hxQ, hf] at hcount
    rw [show (normalizedFactors I).count P = 0 by omega]
    exact dvd_zero N
  · have hxQ : x ≠ Q := by
      rintro rfl
      exact hPz (Ideal.ext fun r => (hmem r).trans (hz r).symm)
    have h1 := h x hxR hxQ
    rw [hcount, zero_add] at h1
    exact_mod_cast h1

end ComparisonTheorems.GeometricCanonicalBasis.CurveLine
