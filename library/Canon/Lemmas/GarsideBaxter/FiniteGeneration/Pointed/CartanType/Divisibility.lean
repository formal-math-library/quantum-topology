/-
Divisibility by geometric sums in the group ring of a lattice.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Hilbert
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Divisibility by geometric sums

Geometric sums in independent degrees of a lattice are coprime, and a quotient of an element in
non-negative degrees by one with constant term one stays in non-negative degrees.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.geomSum_dvd_of_dvd_mul`: coprimality.
* `GarsideBaxter.FiniteGeneration.Pointed.inNonnegCone_of_mul`: degrees of a quotient.
-/

noncomputable section

open AddMonoidAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {L : Type*} [AddCommGroup L]

/-- An element killed by `t ^ e - 1` for `e` of infinite order is zero. -/
theorem eq_zero_of_single_sub_one_mul {e : L} (he : ∀ n : ℤ, n • e = 0 → n = 0)
    {x : AddMonoidAlgebra ℤ L} (h : (single e 1 - 1) * x = 0) : x = 0 := by
  have hstep : ∀ v, x.coeff (v + e) = x.coeff v := fun v => by
    have h1 : single e 1 * x = x := by simpa [sub_mul, sub_eq_zero] using h
    conv_lhs => rw [← h1]
    rw [coeff_single_mul_eq_mul_coeff v fun m _ => by rw [add_comm v e, add_right_inj], one_mul]
  by_contra hx
  obtain ⟨v, hv⟩ : ∃ v, x.coeff v ≠ 0 := by
    by_contra! hall
    exact hx (AddMonoidAlgebra.ext (Finsupp.ext hall))
  have hmem : ∀ n : ℕ, v + (n : ℤ) • e ∈ x.coeff.support := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [Finsupp.mem_support_iff, Nat.cast_succ, add_smul, one_smul, ← add_assoc, hstep]
      exact Finsupp.mem_support_iff.1 ih
  refine Set.infinite_of_injective_forall_mem (fun a b hab => ?_) hmem x.coeff.support.finite_toSet
  have := he ((a : ℤ) - b) (by rw [sub_smul, sub_eq_zero]; exact add_left_cancel hab)
  omega

/-- An element which vanishes in the quotient lattice by `γ` is divisible by `t ^ γ - 1`. -/
theorem single_sub_one_dvd_of_mapDomain_eq_zero {γ : L} {f : AddMonoidAlgebra ℤ L}
    (h : mapDomainRingHom ℤ (QuotientAddGroup.mk' (AddSubgroup.zmultiples γ)) f = 0) :
    single γ 1 - 1 ∣ f := by
  set π := QuotientAddGroup.mk' (AddSubgroup.zmultiples γ)
  have hnat : ∀ (n : ℕ), (single γ 1 - 1 : AddMonoidAlgebra ℤ L) ∣ single (n • γ) 1 - 1 :=
    fun n => by
      simpa [single_pow] using sub_one_dvd_pow_sub_one (single γ (1 : ℤ)) n
  have hint : ∀ n : ℤ, (single γ 1 - 1 : AddMonoidAlgebra ℤ L) ∣ single (n • γ) 1 - 1 := by
    intro n
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using hnat m
    · have hmul : (single (-(m : ℤ) • γ) 1 : AddMonoidAlgebra ℤ L) - 1 =
          -(single (-(m : ℤ) • γ) 1 * (single (m • γ) 1 - 1)) := by
        rw [mul_sub, single_mul_single, mul_one, mul_one, neg_smul, natCast_zsmul, neg_add_cancel,
          ← one_def]
        ring
      rw [hmul]
      exact (dvd_mul_of_dvd_right (hnat m) _).neg_right
  have key : ∀ g : AddMonoidAlgebra ℤ L,
      single γ 1 - 1 ∣ g - mapDomain Quotient.out (mapDomain π g) := by
    intro g
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [mapDomain_add, mapDomain_add, add_sub_add_comm]
      exact dvd_add ha hb
    | single v c =>
      rw [mapDomain_single, mapDomain_single]
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
        ((QuotientAddGroup.eq (s := AddSubgroup.zmultiples γ) (a := Quotient.out (π v)) (b := v)).1
          (QuotientAddGroup.out_eq' _))
      have hv : (single v c : AddMonoidAlgebra ℤ L) - single (Quotient.out (π v)) c =
          single (Quotient.out (π v)) c * (single (n • γ) 1 - 1) := by
        rw [mul_sub, single_mul_single, mul_one, mul_one, hn, add_neg_cancel_left]
      rw [hv]
      exact dvd_mul_of_dvd_right (hint n) _
  have h' := key f
  rwa [show mapDomain π f = 0 from h, mapDomain_zero, sub_zero] at h'

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- A geometric sum times `t ^ v - 1`. -/
theorem geomSum_mul_single_sub_one (v : ι → ℤ) (N : ℕ) :
    geomSum v N * (single v 1 - 1) = single ((N : ℤ) • v) 1 - 1 := by
  have h : geomSum v N = ∑ n ∈ Finset.range N, (single v 1 : AddMonoidAlgebra ℤ (ι → ℤ)) ^ n :=
    Finset.sum_congr rfl fun n _ => by rw [single_pow, one_pow, natCast_zsmul]
  rw [h, geom_sum_mul, single_pow, one_pow, natCast_zsmul]

omit [DecidableEq ι] in
/-- Geometric sums are mapped to geometric sums. -/
theorem mapDomain_geomSum (φ : (ι → ℤ) →+ (ι → ℤ)) (v : ι → ℤ) (N : ℕ) :
    mapDomainRingHom ℤ φ (geomSum v N) = geomSum (φ v) N := by
  simp only [geomSum, map_sum]
  exact Finset.sum_congr rfl fun n _ => mapDomain_single.trans (by rw [map_zsmul])

omit [DecidableEq ι] in
/-- **Coprimality** of geometric sums in independent degrees. -/
theorem geomSum_dvd_of_dvd_mul {β e : ι → ℤ} {M N : ℕ} (hN : 0 < N) (hβ : β ≠ 0)
    (h : ∀ n : ℤ, n • e ∈ AddSubgroup.zmultiples ((M : ℤ) • β) → n = 0)
    {K : AddMonoidAlgebra ℤ (ι → ℤ)} (hdvd : geomSum β M ∣ geomSum e N * K) :
    geomSum β M ∣ K := by
  obtain ⟨X, hX⟩ := hdvd
  set π := mapDomainRingHom ℤ (QuotientAddGroup.mk' (AddSubgroup.zmultiples ((M : ℤ) • β)))
  have hπ : π (single ((M : ℤ) • β) 1 - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    refine mapDomain_single.trans ?_
    rw [QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _), ← one_def]
  have h0 : π (geomSum e N * (single e 1 - 1)) * π (K * (single β 1 - 1)) = 0 := by
    rw [← map_mul, show geomSum e N * (single e 1 - 1) * (K * (single β 1 - 1)) =
      X * (single e 1 - 1) * (geomSum β M * (single β 1 - 1)) by
        linear_combination (single e 1 - 1) * (single β 1 - 1) * hX,
      geomSum_mul_single_sub_one, map_mul, hπ, mul_zero]
  rw [geomSum_mul_single_sub_one, map_sub, map_one] at h0
  have h1 : π (K * (single β 1 - 1)) = 0 := by
    refine eq_zero_of_single_sub_one_mul (e := (QuotientAddGroup.mk' _ ((N : ℤ) • e))) ?_
      (by rwa [show π (single ((N : ℤ) • e) 1) = _ from mapDomain_single] at h0)
    intro n hn
    rw [← map_zsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, smul_smul] at hn
    have := h _ hn
    rcases mul_eq_zero.1 this with h2 | h2 <;> omega
  obtain ⟨Y, hY⟩ := single_sub_one_dvd_of_mapDomain_eq_zero h1
  refine ⟨Y, mul_right_cancel₀ (b := (single β 1 - 1 : AddMonoidAlgebra ℤ (ι → ℤ))) ?_ ?_⟩
  · intro h2
    have := congrArg (fun f => f.coeff β) h2
    simp [one_def, hβ.symm] at this
  · rw [hY, ← geomSum_mul_single_sub_one]
    ring

/-- The elements in non-negative degrees. -/
def InNonnegCone (f : AddMonoidAlgebra ℤ (ι → ℤ)) : Prop :=
  ∀ v, f.coeff v ≠ 0 → 0 ≤ v

omit [DecidableEq ι] in
/-- Products stay in non-negative degrees. -/
theorem InNonnegCone.mul {f g : AddMonoidAlgebra ℤ (ι → ℤ)} (hf : InNonnegCone f)
    (hg : InNonnegCone g) : InNonnegCone (f * g) := fun v hv => by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Finset.mem_add.1 (support_coeff_mul_subset f g (Finsupp.mem_support_iff.2 hv))
  exact add_nonneg (hf a (Finsupp.mem_support_iff.1 ha)) (hg b (Finsupp.mem_support_iff.1 hb))

omit [DecidableEq ι] in
/-- The constant term of a product in non-negative degrees. -/
theorem InNonnegCone.coeff_mul_zero {f g : AddMonoidAlgebra ℤ (ι → ℤ)} (hf : InNonnegCone f)
    (hg : InNonnegCone g) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [show (0 : ι → ℤ) = 0 + 0 from (add_zero 0).symm, coeff_mul_add_of_uniqueAdd]
  · simp
  intro a b ha hb hab
  exact (add_eq_zero_iff_of_nonneg (hf a (Finsupp.mem_support_iff.1 ha))
    (hg b (Finsupp.mem_support_iff.1 hb))).1 (hab.trans (add_zero 0))

omit [DecidableEq ι] in
/-- **A quotient** by an element with constant term one stays in non-negative degrees. -/
theorem inNonnegCone_of_mul {f g : AddMonoidAlgebra ℤ (ι → ℤ)} (hf : InNonnegCone f)
    (hf0 : f.coeff 0 ≠ 0) (hfg : InNonnegCone (f * g)) : InNonnegCone g := by
  classical
  intro v hv a
  by_contra hva
  obtain ⟨w, hw, hmin⟩ := g.coeff.support.exists_min_image (fun u => u a)
    ⟨v, Finsupp.mem_support_iff.2 hv⟩
  set A := f.coeff.support.filter fun u => u a = 0
  set B := g.coeff.support.filter fun u => u a = w a
  obtain ⟨p, hp, b, hb, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty (A := A) (B := B)
    ⟨0, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hf0, rfl⟩⟩
    ⟨w, Finset.mem_filter.2 ⟨hw, rfl⟩⟩
  obtain ⟨hpf, hpa⟩ := Finset.mem_filter.1 hp
  obtain ⟨hbg, hba⟩ := Finset.mem_filter.1 hb
  have hU : UniqueAdd f.coeff.support g.coeff.support p b := fun u z hu hz huz => by
    have h1 := hf u (Finsupp.mem_support_iff.1 hu) a
    have h2 := hmin z hz
    have h3 := congrFun huz a
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h3
    exact huniq (Finset.mem_filter.2 ⟨hu, by omega⟩) (Finset.mem_filter.2 ⟨hz, by omega⟩) huz
  have hne : (f * g).coeff (p + b) ≠ 0 := by
    rw [coeff_mul_add_of_uniqueAdd hU]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 hpf) (Finsupp.mem_support_iff.1 hbg)
  have h4 := hfg _ hne a
  have h5 := hmin v (Finsupp.mem_support_iff.2 hv)
  simp only [Pi.add_apply, Pi.zero_apply] at h4 hva
  omega

end GarsideBaxter.FiniteGeneration.Pointed
