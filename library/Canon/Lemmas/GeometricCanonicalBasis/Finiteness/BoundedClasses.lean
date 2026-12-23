/-
Functions on an affine curve whose ideal is a power.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Canon.Lemmas.FurtherProofs.CurveTorsor.FunctionFields
import Mathlib.RingTheory.Etale.Basic

/-!
# Functions whose ideal is a power

The functions on a smooth affine curve whose ideal is an `N`-th power lie, up to `N`-th powers, in
one finite-dimensional space.  For the divisor of such a function `f` is `N` times a divisor `E`, up
to a bounded part at infinity; so the degree of `E` is bounded below, and by Riemann–Roch there is a
function `g` with few poles besides `- E`.  Then `f g ^ N` has few poles.

## Main results

* `BoundedClasses.exists_mul_pow_mem_H0`: the sections of one divisor.
* `exists_bounded_classes`: the finite-dimensional space of functions.
-/

open AlgebraicSet CurveField Polynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

namespace BoundedClasses

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- If the ideal of `f` is an `N`-th power, then `N` divides the order of `f` at the places of the
affine curve. -/
theorem dvd_ord_of_pow_eq_span {A : Type*} [CommRing A] [Algebra A L] {x : Place k L}
    (hx : ∀ a : A, algebraMap A L a ∈ x.ring) {f : A} (hf : algebraMap A L f ≠ 0) {N : ℕ}
    {I : Ideal A} (hI : I ^ N = Ideal.span {f}) : (N : ℤ) ∣ ord x (algebraMap A L f) := by
  let φ : A →+* x.ring := (algebraMap A L).codRestrict x.ring.toSubring hx
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (I.map φ)
  have h := congrArg (Ideal.map φ) hI
  rw [Ideal.map_pow, ha, Ideal.submodule_span_eq, Ideal.span_singleton_pow, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u, hu⟩ := h
  have h1 : (a : L) ^ N * (u : x.ring) = algebraMap A L f := congrArg Subtype.val hu
  have h2 : ((u : x.ring) : L) * ((u⁻¹ : x.ringˣ) : x.ring) = 1 := congrArg Subtype.val u.mul_inv
  have h3 := (mem_ring_iff x (left_ne_zero_of_mul_eq_one h2)).1 (u : x.ring).2
  have h4 := (mem_ring_iff x (right_ne_zero_of_mul_eq_one h2)).1 ((u⁻¹ : x.ringˣ) : x.ring).2
  have h5 := ord_mul x (left_ne_zero_of_mul_eq_one h2) (right_ne_zero_of_mul_eq_one h2)
  rw [h2, ord_one] at h5
  rw [← h1] at hf ⊢
  rw [ord_mul x (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf), ← zpow_natCast, ord_zpow]
  exact ⟨ord x a, by omega⟩

variable [IsAlgClosed k] [IsCurveField k L]

/-- An affine curve has finitely many places at infinity. -/
theorem finite_setOf_exists_notMem (A : Type*) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra A L] [IsScalarTower k A L] :
    {x : Place k L | ∃ a : A, algebraMap A L a ∉ x.ring}.Finite := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  refine (s.finite_toSet.biUnion fun a _ => finite_setOf_notMem (k := k)
    (algebraMap A L a)).subset fun x ⟨a, ha⟩ => ?_
  by_contra! h
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at h
  have has : a ∈ Algebra.adjoin k (s : Set A) := hs ▸ Algebra.mem_top
  refine ha (Algebra.adjoin_induction (p := fun a _ => algebraMap A L a ∈ x.ring) h (fun c => ?_)
    (fun a b _ _ ha hb => ?_) (fun a b _ _ ha hb => ?_) has)
  · rw [← IsScalarTower.algebraMap_apply]
    exact x.algebraMap_mem c
  · rw [map_add]
    exact add_mem ha hb
  · rw [map_mul]
    exact mul_mem ha hb

/-- **The sections of one divisor** contain, up to `N`-th powers, all functions whose order is
divisible by `N` outside a finite set of places. -/
theorem exists_mul_pow_mem_H0 {N : ℕ} (hN : N ≠ 0) {S : Set (Place k L)} (hS : S.Finite) :
    ∃ D : Place k L →₀ ℤ, ∀ f : L, f ≠ 0 → (∀ x ∉ S, (N : ℤ) ∣ ord x f) →
      ∃ g : L, g ≠ 0 ∧ f * g ^ N ∈ H0 (divisorLattice D) := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := L)
  obtain ⟨P, -⟩ := exists_notMem_ring (K := L) ht
  let deg : (Place k L →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ
  let G : Place k L →₀ ℤ := Finsupp.indicator hS.toFinset fun _ _ => 1
  let G' : Place k L →₀ ℤ := G + Finsupp.single P (genus k L : ℤ)
  refine ⟨N • G', fun f hf hfS => ?_⟩
  let E : Place k L →₀ ℤ := (principal f).mapRange (· / (N : ℤ)) (Int.zero_ediv _)
  have hN' : (0 : ℤ) < N := by omega
  -- the degree of `E` is bounded below
  have h1 : ∀ x, ord x f ≤ N * (E x + G x) := fun x => by
    by_cases hx : x ∈ S
    · have h2 : G x = 1 := by simp [G, hx]
      have h3 := Int.lt_ediv_add_one_mul_self (ord x f) hN'
      rw [h2, mul_comm]
      exact h3.le
    · have h2 : G x = 0 := by simp [G, hx]
      rw [h2, add_zero]
      exact (Int.mul_ediv_cancel' (hfS x hx)).ge
  have h2 : 0 ≤ deg (E + G) := by
    have h3 : 0 ≤ deg (N • (E + G) - principal f) := Finset.sum_nonneg fun x _ => by
      have := h1 x
      simpa [mul_add] using this
    rw [map_sub, show deg (principal f) = 0 from degree_principal f, sub_zero, map_nsmul,
      nsmul_eq_mul] at h3
    exact nonneg_of_mul_nonneg_right h3 hN'
  -- Riemann–Roch
  have h3 := chi_divisorLattice (E + G')
  rw [show degree (E + G') = deg (E + G) + genus k L by
    rw [← add_assoc]
    exact (map_add deg _ _).trans (congrArg _ (Finsupp.sum_single_index rfl)), chi] at h3
  have h4 : H0 (divisorLattice (E + G')) ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at h3
    omega
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  refine ⟨g, hg0, mem_H0.2 fun x => Or.inr ?_⟩
  have h5 := (mem_H0.1 hg x).resolve_left hg0
  have h6 : N * E x ≤ ord x f := Int.mul_ediv_self_le hN'.ne'
  rw [ord_mul x hf (pow_ne_zero N hg0), ← zpow_natCast, ord_zpow]
  have h7 := mul_le_mul_of_nonneg_left h5 hN'.le
  simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at h7 ⊢
  linarith

end BoundedClasses

open BoundedClasses

/-- The functions whose ideal is an `N`-th power, for a Dedekind domain of finite type. -/
theorem exists_bounded_classes_of_finiteType (K A : Type*) [Field K] [IsAlgClosed K] [CommRing A]
    [IsDedekindDomain A] [Algebra K A] [Algebra.FiniteType K A] {N : ℕ} (hN : N ≠ 0) :
    ∃ (n : ℕ) (v : Fin n → A), ∀ f : A, f ≠ 0 → (∃ I : Ideal A, I ^ N = Ideal.span {f}) →
      ∃ (g h : A) (c : Fin n → K), g ≠ 0 ∧ h ≠ 0 ∧ f * g ^ N = (∑ j, c j • v j) * h ^ N := by
  by_cases hA : IsField A
  · let := hA.toField
    have : Module.Finite K A := finite_of_finite_type_of_isJacobsonRing K A
    refine ⟨1, 1, fun f _ _ => ?_⟩
    obtain ⟨c, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := A)).2 f
    exact ⟨1, 1, fun _ => c, one_ne_zero, one_ne_zero, by simp [Algebra.smul_def]⟩
  let L := FractionRing A
  have : IsCurveField K L := CurveTorsor.isCurveField_of_isDedekindDomain L hA
  obtain ⟨D, hD⟩ := exists_mul_pow_mem_H0 hN (finite_setOf_exists_notMem (k := K) (L := L) A)
  obtain ⟨n, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Module.Finite.iff_fg.1 (isLatticeFamily_divisorLattice D).isFiniteFamily.1)
  obtain ⟨⟨b, hb⟩, hbw⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) w
  choose v hv using hbw
  have hinj := IsFractionRing.injective A L
  refine ⟨n, fun j => b ^ (N - 1) * v j, fun f hf ⟨I, hI⟩ => ?_⟩
  have hf' : algebraMap A L f ≠ 0 := (map_ne_zero_iff _ hinj).2 hf
  obtain ⟨g, hg, hfg⟩ := hD _ hf' fun x hx => dvd_ord_of_pow_eq_span (by simpa using hx) hf' hI
  rw [← hw, Submodule.mem_span_range_iff_exists_fun] at hfg
  obtain ⟨c, hc⟩ := hfg
  obtain ⟨g, h, hh, rfl⟩ := IsFractionRing.div_surjective (A := A) g
  have hg0 : g ≠ 0 := fun h0 => hg (by rw [h0, map_zero, zero_div])
  have hh' : algebraMap A L h ≠ 0 := (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hh)
  refine ⟨b * g, h, c, mul_ne_zero (nonZeroDivisors.ne_zero hb) hg0, nonZeroDivisors.ne_zero hh,
    hinj ?_⟩
  have h1 : algebraMap A L (∑ j, c j • (b ^ (N - 1) * v j)) =
      algebraMap A L b ^ N * ∑ j, c j • w j := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, hv, map_pow,
      Algebra.smul_def, Algebra.smul_def, ← mul_pow_sub_one hN]
    ring
  rw [map_mul, map_mul, h1, hc, div_pow, map_pow, map_pow, map_mul, mul_pow, mul_assoc, mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero N hh')]
  ring

variable (K A : Type*) [Field K] [IsAlgClosed K] [CommRing A] [IsDedekindDomain A] [Algebra K A]
  [Algebra K[X] A] [IsScalarTower K K[X] A] [Algebra.Etale K[X] A]

/-- **The functions whose ideal is an `N`-th power** lie in one finite-dimensional space, up to
`N`-th powers. -/
theorem exists_bounded_classes {N : ℕ} (hN : N ≠ 0) : ∃ (n : ℕ) (v : Fin n → A),
    ∀ f : A, f ≠ 0 → (∃ I : Ideal A, I ^ N = Ideal.span {f}) →
      ∃ (g h : A) (c : Fin n → K), g ≠ 0 ∧ h ≠ 0 ∧ f * g ^ N = (∑ j, c j • v j) * h ^ N :=
  have : Algebra.FiniteType K A := .trans (S := K[X]) inferInstance inferInstance
  exists_bounded_classes_of_finiteType K A hN

end ComparisonTheorems.GeometricCanonicalBasis
