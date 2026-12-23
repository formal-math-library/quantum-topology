import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Determinants of families with stable span

Let `y` be a semilinear map of a free module `K` over a principal ideal domain whose square is
multiplication by a unit `c`. If `y` preserves the span of elements `x i` of `K`, as many as the
rank, then their determinant is a product of elements `p * σ p` and of primes `p` for which `c` is a
norm modulo `p`: the span is enlarged step by step.
-/

open Module Submodule

variable {ι R K : Type*} [CommRing R] [IsDomain R] [AddCommGroup K] [Module R K] [Fintype ι]
  [DecidableEq ι]

/-- A family can be enlarged by an element `v` with `p • v` in its span, for a prime `p`. The
determinant is divided by `p`. -/
theorem Module.Basis.exists_det_eq_mul [IsPrincipalIdealRing R] (b : Basis ι R K) (x : ι → K)
    {p : R} (hp : Prime p) {v : K} (hv : v ∉ span R (Set.range x))
    (hpv : p • v ∈ span R (Set.range x)) :
    ∃ x' : ι → K, span R (Set.range x') = span R (Set.range x) ⊔ span R {v} ∧
      b.det x = p * b.det x' := by
  have := b.isTorsionFree
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun R).1 hpv
  obtain ⟨j, hj⟩ : ∃ j, ¬ p ∣ a j := by
    by_contra! h
    choose a' ha' using h
    refine hv ((mem_span_range_iff_exists_fun R).2 ⟨a', smul_right_injective K hp.ne_zero ?_⟩)
    simp only [Finset.smul_sum, smul_smul, ← ha', ha]
  obtain ⟨r, s, hrs⟩ := (hp.irreducible.coprime_iff_not_dvd).2 hj
  let w := ∑ i ∈ Finset.univ.erase j, a i • x i
  have hw : w + a j • x j = p • v := by
    rw [← ha]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ j)
  let v' := s • v + r • x j
  have hv' : v = a j • v' + r • w := by
    linear_combination (norm := module) -hrs • v - r • hw
  have hxj : x j = p • v' - s • w := by
    linear_combination (norm := module) -hrs • x j + s • hw
  have hwx : ∀ N : Submodule R K, (∀ i ≠ j, x i ∈ N) → w ∈ N := fun N hN ↦
    sum_mem fun i hi ↦ N.smul_mem _ (hN i (Finset.ne_of_mem_erase hi))
  have h1 : v' ∈ span R (Set.range (Function.update x j v')) :=
    subset_span ⟨j, Function.update_self ..⟩
  have h2 : ∀ i ≠ j, x i ∈ span R (Set.range (Function.update x j v')) := fun i hi ↦
    subset_span ⟨i, Function.update_of_ne hi ..⟩
  refine ⟨Function.update x j v', le_antisymm (span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_))
    (sup_le (span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)) ?_), ?_⟩
  · obtain rfl | hi := eq_or_ne i j
    · rw [Function.update_self]
      exact add_mem (mem_sup_right (smul_mem _ _ (mem_span_singleton_self v)))
        (mem_sup_left (smul_mem _ _ (subset_span ⟨i, rfl⟩)))
    · rw [Function.update_of_ne hi]
      exact mem_sup_left (subset_span ⟨i, rfl⟩)
  · obtain rfl | hi := eq_or_ne i j
    exacts [hxj ▸ sub_mem (smul_mem _ _ h1) (smul_mem _ _ (hwx _ h2)), h2 i hi]
  · rw [span_singleton_le_iff_mem, hv']
    exact add_mem (smul_mem _ _ h1) (smul_mem _ _ (hwx _ h2))
  · have h3 : b.det (Function.update x j w) = 0 := by
      rw [AlternatingMap.map_update_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _
        (Finset.ne_of_mem_erase hi).symm, smul_zero]
    rw [← smul_eq_mul, ← AlternatingMap.map_update_smul, ← sub_add_cancel (p • v') (s • w), ← hxj,
      AlternatingMap.map_update_add, Function.update_eq_self, AlternatingMap.map_update_smul, h3,
      smul_zero, add_zero]

/-- If the determinant of a family is divisible by a prime `p`, then there is an element `v` outside
its span with `p • v` in the span. -/
theorem Module.Basis.exists_smul_mem_of_dvd_det (b : Basis ι R K) {x : ι → K} (hx : b.det x ≠ 0)
    {p : R} (hp : Prime p) (hpx : p ∣ b.det x) :
    ∃ v ∉ span R (Set.range x), p • v ∈ span R (Set.range x) := by
  have := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  let φ := Ideal.Quotient.mk (Ideal.span {p})
  have hφ : ∀ a, φ a = 0 ↔ p ∣ a := fun a ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    ((φ.map_det (b.toMatrix x)).symm.trans ((hφ _).2 hpx))
  choose a' ha' using fun i ↦ Ideal.Quotient.mk_surjective (a i)
  have h1 : ∀ i, p ∣ b.repr (∑ j, a' j • x j) i := fun i ↦ by
    rw [← hφ, map_sum, Finsupp.finsetSum_apply, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (congrFun ha i)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, ha', mul_comm]
    rfl
  choose v hv using h1
  have hpv : p • ∑ i, v i • b i = ∑ j, a' j • x j := by
    rw [← b.sum_repr (∑ j, a' j • x j), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, hv]
  refine ⟨∑ i, v i • b i, fun h ↦ ha0 ?_, hpv ▸ sum_mem fun j _ ↦
    smul_mem _ _ (subset_span ⟨j, rfl⟩)⟩
  obtain ⟨e, he⟩ := (mem_span_range_iff_exists_fun R).1 h
  have h2 : (fun j ↦ a' j - p * e j) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := b.toMatrix x) hx (funext fun i ↦ ?_)
    have h3 : ∑ j, (a' j - p * e j) • x j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← smul_smul, ← Finset.smul_sum, he, hpv,
        sub_self]
    have h4 := congrArg (b.repr · i) h3
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      map_zero, Finsupp.zero_apply] at h4
    exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans h4
  funext j
  rw [← ha', Pi.zero_apply]
  exact (hφ _).2 ⟨e j, sub_eq_zero.1 (congrFun h2 j)⟩

/-- **Theorem.** Let `y` be a semilinear map of a free module over a principal ideal domain whose
square is multiplication by a unit `c`, and let `x i` be elements, as many as the rank, whose span
is stable under `y`. Their determinant is contained in every submonoid that contains the units, the
elements `p * σ p`, and the primes `p` stable under `σ` for which `c` is a norm modulo `p`. -/
theorem Module.Basis.det_mem_of_semilinear [IsPrincipalIdealRing R] (b : Basis ι R K) {σ : R ≃+* R}
    {c : R} (hc : IsUnit c) (y : K →ₛₗ[(σ : R →+* R)] K) (hy : ∀ v, y (y v) = c • v)
    (G : Submonoid R) (hG : ∀ u, IsUnit u → u ∈ G) (hG1 : ∀ p, Prime p → p * σ p ∈ G)
    (hG2 : ∀ p a, Prime p → Associated (σ p) p → p ∣ c - σ a * a → p ∈ G) (x : ι → K)
    (hx : b.det x ≠ 0) (hyx : ∀ i, y (x i) ∈ span R (Set.range x)) : b.det x ∈ G := by
  induction hd : b.det x using IsWellFounded.induction (DvdNotUnit (α := R)) generalizing x with
  | _ d ih =>
  by_cases hd1 : IsUnit d
  · exact hG d hd1
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hd1 (hd ▸ hx)
  replace hp := hp.prime
  have hσp : Prime (σ p) := (MulEquiv.prime_iff σ).2 hp
  obtain ⟨v, hv, hpv⟩ := b.exists_smul_mem_of_dvd_det hx hp (hd ▸ hpd)
  obtain ⟨x', hx', hdet⟩ := b.exists_det_eq_mul x hp hv hpv
  have hdet' : b.det x' ≠ 0 := right_ne_zero_of_mul (hdet ▸ hx)
  have hy1 : span R (Set.range x) ≤ (span R (Set.range x)).comap y :=
    span_le.2 (Set.range_subset_iff.2 hyx)
  have hann : ∀ r : R, r • v ∈ span R (Set.range x) → p ∣ r := fun r hr ↦ by
    by_contra h
    obtain ⟨a, e, h⟩ := hp.irreducible.coprime_iff_not_dvd.2 h
    refine hv ?_
    rw [← one_smul R v, ← h, add_smul, mul_smul, mul_smul]
    exact add_mem (smul_mem _ a hpv) (smul_mem _ e hr)
  have hσv : σ p • y v ∈ span R (Set.range x) := by
    have h := hy1 hpv
    rwa [mem_comap, map_smulₛₗ] at h
  have hle : span R (Set.range x) ≤ span R (Set.range x') := hx' ▸ le_sup_left
  have hvx' : v ∈ span R (Set.range x') := hx' ▸ mem_sup_right (mem_span_singleton_self v)
  by_cases hyv : y v ∈ span R (Set.range x')
  · obtain ⟨w, hw, _, hav, hwa⟩ := mem_sup.1 (hx' ▸ hyv)
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 hav
    have h1 : p ∣ σ p * a := by
      refine hann _ ?_
      rw [mul_smul, ← add_sub_cancel_left w (a • v), hwa, smul_sub]
      exact sub_mem hσv (smul_mem _ _ hw)
    have h2 : ¬ p ∣ a := by
      rintro ⟨e, rfl⟩
      have h3 : y v ∈ span R (Set.range x) := by
        rw [← hwa, mul_comm, mul_smul]
        exact add_mem hw (smul_mem _ _ hpv)
      exact hp.not_isUnit (isUnit_of_dvd_unit (hann c (hy v ▸ hy1 h3)) hc)
    have h3 : (c - σ a * a) • v = y w + σ a • w := by
      have h4 : y (y v) = y w + σ a • y v := by
        conv_lhs => rw [← hwa, map_add, map_smulₛₗ]
        rfl
      rw [sub_smul, ← hy, h4, ← hwa]
      module
    have h4 : span R (Set.range x') ≤ (span R (Set.range x')).comap y := by
      nth_rw 1 [hx']
      exact sup_le (fun z hz ↦ hle (hy1 hz)) ((span_singleton_le_iff_mem v _).2 hyv)
    rw [← hd, hdet]
    have h5 := hp.associated_of_dvd hσp ((hp.dvd_or_dvd h1).resolve_right h2)
    exact G.mul_mem (hG2 p a hp h5.symm (hann _ (h3 ▸ add_mem (hy1 hw) (smul_mem _ _ hw))))
      (ih _ ⟨hdet', p, hp.not_isUnit, by rw [← hd, hdet, mul_comm]⟩ x' hdet'
        (fun i ↦ h4 (subset_span ⟨i, rfl⟩)) rfl)
  · obtain ⟨x'', hx'', hdet''⟩ := b.exists_det_eq_mul x' hσp hyv (hle hσv)
    have hle' : span R (Set.range x') ≤ span R (Set.range x'') := hx'' ▸ le_sup_left
    have h1 : y v ∈ span R (Set.range x'') := hx'' ▸ mem_sup_right (mem_span_singleton_self _)
    have h2 : span R (Set.range x'') ≤ (span R (Set.range x'')).comap y := by
      nth_rw 1 [hx'', hx']
      refine sup_le (sup_le (fun z hz ↦ hle' (hle (hy1 hz))) ((span_singleton_le_iff_mem v _).2 h1))
        ((span_singleton_le_iff_mem _ _).2 ?_)
      rw [mem_comap, hy]
      exact smul_mem _ c (hle' hvx')
    have h3 : b.det x'' ≠ 0 := right_ne_zero_of_mul (hdet'' ▸ hdet')
    rw [← hd, hdet, hdet'', ← mul_assoc]
    exact G.mul_mem (hG1 p hp) (ih _ ⟨h3, p * σ p,
      fun h ↦ hp.not_isUnit (isUnit_of_mul_isUnit_left h),
      by rw [← hd, hdet, hdet'', ← mul_assoc, mul_comm]⟩ x'' h3
      (fun i ↦ h2 (subset_span ⟨i, rfl⟩)) rfl)
