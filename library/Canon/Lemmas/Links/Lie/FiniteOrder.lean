/-
Commuting automorphisms of a semisimple Lie algebra without a common fixed vector.
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Automorphisms without a common fixed vector have finite order

Let `A` and `B` be commuting automorphisms of a semisimple Lie algebra over an algebraically closed
field of characteristic zero.  If they have no common fixed vector except zero, then both have
finite order.

A derivation that commutes with `A` and `B` is the bracket with a common fixed vector, so it is
zero.  If an eigenvalue of `B` had infinite order, a homomorphism from the multiplicative group of
the field to the additive group would give such a derivation, a multiple of the identity on every
generalised eigenspace of `B`.  So some power of `B` is unipotent, and its logarithm is a derivation
of this kind as well.

## Main result

* `Published.Links.CommutingPair.isOfFinOrder_of_forall_eq_zero`: both automorphisms have finite
  order.
-/

open Module Polynomial

namespace Published.Links.CommutingPair

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- For an element `μ` of infinite order of the multiplicative group of a field of characteristic
zero, some function takes products of nonzero elements to sums and has the value `1` at `μ`. -/
theorem exists_map_mul_eq_add [CharZero K] {μ : Kˣ} (hμ : ¬ IsOfFinOrder μ) :
    ∃ χ : K → K, (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) ∧ χ μ = 1 := by
  classical
  have hinj : Function.Injective (zmultiplesHom (Additive Kˣ) (Additive.ofMul μ)) := fun a b h =>
    injective_zpow_iff_not_isOfFinOrder.2 hμ h
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom _ hinj
    (Int.castAddHom K)
  refine ⟨fun ν => if h : ν = 0 then 0 else φ (Additive.ofMul (Units.mk0 ν h)),
    fun a b ha hb => ?_, ?_⟩
  · simp only [dif_neg ha, dif_neg hb, dif_neg (mul_ne_zero ha hb)]
    rw [← map_add, ← ofMul_mul, ← Units.mk0_mul]
  · simp only [dif_neg μ.ne_zero, Units.mk0_val]
    simpa using DFunLike.congr_fun hφ 1

/-- The bracket of two generalised eigenspaces of a homomorphism lies in the generalised eigenspace
of the product of the eigenvalues. -/
theorem lie_mem_maxGenEigenspace {f : End K L} (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) {μ ν : K}
    {x y : L} (hx : x ∈ f.maxGenEigenspace μ) (hy : y ∈ f.maxGenEigenspace ν) :
    ⁅x, y⁆ ∈ f.maxGenEigenspace (μ * ν) := by
  rw [Module.End.mem_maxGenEigenspace] at hx hy ⊢
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨k + l, ?_⟩
  induction hn : k + l generalizing k l x y with
  | zero =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    simp_all
  | succ n ih =>
    rcases k with _ | k
    · simp_all
    rcases l with _ | l
    · simp_all
    have h1 : (f - (μ * ν) • (1 : End K L)) ⁅x, y⁆ =
        ⁅(f - μ • (1 : End K L)) x, f y⁆ + μ • ⁅x, (f - ν • (1 : End K L)) y⁆ := by
      simp [hf, mul_smul, smul_sub]
    have hcomm : Commute ((f - ν • (1 : End K L)) ^ (l + 1)) f :=
      ((Commute.refl f).sub_left ((Commute.one_left f).smul_left ν)).pow_left _
    have h2 : ((f - ν • (1 : End K L)) ^ (l + 1)) (f y) = 0 := by
      rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, hl, map_zero]
    have h3 := ih k (by rw [pow_succ] at hk; exact hk) (l + 1) h2 (by omega)
    have h4 := ih (k + 1) hk l (by rw [pow_succ] at hl; exact hl) (by omega)
    rw [pow_succ, Module.End.mul_apply, h1, map_add, map_smul, h3, h4, smul_zero, add_zero]

/-- A derivation of a semisimple Lie algebra that commutes with two automorphisms without a common
fixed vector is zero. -/
theorem derivation_eq_zero [FiniteDimensional K L] [LieAlgebra.IsKilling K L] {A B : L ≃ₗ⁅K⁆ L}
    (h0 : ∀ x, A x = x → B x = x → x = 0) {D : End K L}
    (hD : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) (hA : ∀ x, D (A x) = A (D x))
    (hB : ∀ x, D (B x) = B (D x)) : D = 0 := by
  obtain ⟨z, hz⟩ := LieDerivation.IsKilling.exists_eq_ad (R := K) (L := L)
    ⟨D, fun x y => by rw [hD, ← lie_skew y, sub_neg_eq_add, add_comm]⟩
  have hz' : ∀ x, ⁅z, x⁆ = D x := fun x => by
    rw [← LieDerivation.ad_apply_apply K, hz]
    rfl
  have hfix : ∀ C : L ≃ₗ⁅K⁆ L, (∀ x, D (C x) = C (D x)) → C z = z := by
    intro C hC
    rw [← sub_eq_zero, ← LieDerivation.IsKilling.ad_apply_eq_zero_iff K L]
    ext x
    obtain ⟨x, rfl⟩ := C.surjective x
    have h1 : ⁅C z, C x⁆ = ⁅z, C x⁆ := by
      rw [← LieEquiv.map_lie, hz', hz', hC]
    simp [h1]
  ext x
  rw [← hz', h0 z (hfix A hA) (hfix B hB), zero_lie, LinearMap.zero_apply]

/-- An endomorphism of a finite-dimensional space over an algebraically closed field has companions
that are any given multiples of the identity on its generalised eigenspaces. -/
theorem exists_end_apply_eq_smul {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [IsAlgClosed K] (f : End K V) (χ : K → K) :
    ∃ D : End K V, ∀ ν, ∀ x ∈ f.maxGenEigenspace ν, D x = χ ν • x := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap f.maxGenEigenspace) h
  refine ⟨DirectSum.toModule K K V (fun ν => χ ν • (f.maxGenEigenspace ν).subtype) ∘ₗ e.symm,
    fun ν x hx => ?_⟩
  have h1 : e.symm x = DirectSum.lof K K (fun ν => f.maxGenEigenspace ν) ν ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof f.maxGenEigenspace ν ⟨x, hx⟩).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, DirectSum.toModule_lof]
  rfl

section Logarithm

variable [CharZero K]

variable (K) in
/-- The polynomial with the value `t.choose j` at every natural number `t`. -/
noncomputable def choosePoly (j : ℕ) : K[X] :=
  C ((j.factorial : K)⁻¹) * descPochhammer K j

/-- The values of the binomial polynomials at natural numbers. -/
theorem eval_choosePoly (j t : ℕ) : (choosePoly K j).eval (t : K) = t.choose j := by
  rw [choosePoly, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div, div_eq_inv_mul]

/-- If two families of vectors with polynomial coefficients have the same sum at every natural
number, then the derivatives of the coefficients at `0` give the same sum. -/
theorem sum_derivative_smul_eq {V ι κ : Type*} [AddCommGroup V] [Module K V] {s : Finset ι}
    {s' : Finset κ} {p : ι → K[X]} {q : κ → K[X]} {v : ι → V} {w : κ → V}
    (h : ∀ t : ℕ, ∑ i ∈ s, (p i).eval (t : K) • v i = ∑ j ∈ s', (q j).eval (t : K) • w j) :
    ∑ i ∈ s, (derivative (p i)).eval 0 • v i = ∑ j ∈ s', (derivative (q j)).eval 0 • w j := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro l
  have h1 : ∑ i ∈ s, p i * C (l (v i)) = ∑ j ∈ s', q j * C (l (w j)) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (Nat.cast_injective (R := K))).mono ?_)
    rintro _ ⟨t, rfl⟩
    simpa [eval_finsetSum] using congrArg l (h t)
  have h2 := congrArg (fun P => (derivative P).eval 0) h1
  simp only [derivative_sum, derivative_mul, derivative_C, mul_zero, add_zero, eval_finsetSum,
    eval_mul, eval_C] at h2
  simp [h2]

omit [CharZero K] in
/-- The powers of a unipotent element are polynomials in the exponent. -/
theorem pow_eq_sum_choose_smul {R : Type*} [Ring R] [Algebra K R] {f : R} {m : ℕ}
    (hm : (f - 1) ^ m = 0) (t : ℕ) :
    f ^ t = ∑ j ∈ Finset.range m, (t.choose j : K) • (f - 1) ^ j := by
  have h1 : f ^ t = ∑ j ∈ Finset.range (t + 1), (t.choose j : K) • (f - 1) ^ j := by
    conv_lhs => rw [← sub_add_cancel f 1, (Commute.one_right (f - 1)).add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
  have h2 : ∑ j ∈ Finset.range (t + 1), (t.choose j : K) • (f - 1) ^ j =
      ∑ j ∈ Finset.range (max (t + 1) m), (t.choose j : K) • (f - 1) ^ j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_smul]
  have h3 : ∑ j ∈ Finset.range m, (t.choose j : K) • (f - 1) ^ j =
      ∑ j ∈ Finset.range (max (t + 1) m), (t.choose j : K) • (f - 1) ^ j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_
    rw [pow_eq_zero_of_le (by simpa using hj) hm, smul_zero]
  rw [h1, h2, h3]

/-- A unipotent automorphism `f` of a Lie algebra has a logarithm, which is a derivation.  It is the
product of `f - 1` and an invertible map that commutes with everything that commutes with `f`. -/
theorem exists_derivation_of_isNilpotent {f : End K L} (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆)
    (hnil : IsNilpotent (f - 1)) :
    ∃ E : End K L, IsUnit E ∧ (∀ C : End K L, Commute C f → Commute C E) ∧
      ∀ x y, ((f - 1) * E) ⁅x, y⁆ = ⁅((f - 1) * E) x, y⁆ + ⁅x, ((f - 1) * E) y⁆ := by
  obtain ⟨m, hm⟩ := hnil
  let c : ℕ → K := fun j => (derivative (choosePoly K j)).eval 0
  have hc0 : c 0 = 0 := by simp [c, choosePoly]
  have hc1 : c 1 = 1 := by simp [c, choosePoly]
  have hval : ∀ j, (choosePoly K j).eval 0 = if j = 0 then 1 else 0 := fun j => by
    have := eval_choosePoly (K := K) j 0
    rw [Nat.cast_zero] at this
    rw [this]
    cases j <;> simp
  refine ⟨∑ j ∈ Finset.range (m + 1), c (j + 1) • (f - 1) ^ j, ?_, fun C hC => ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.range m, c (j + 1 + 1) • (f - 1) ^ (j + 1) =
        (f - 1) * ∑ j ∈ Finset.range m, c (j + 1 + 1) • (f - 1) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, pow_succ']
    rw [Finset.sum_range_succ', add_comm, hc1, pow_zero, one_smul, h1]
    refine IsNilpotent.isUnit_one_add (Commute.isNilpotent_mul_right ?_ ⟨m, hm⟩)
    exact Commute.sum_right _ _ _ fun j _ => ((Commute.refl _).pow_right j).smul_right _
  · exact Commute.sum_right _ _ _ fun j _ =>
      ((hC.sub_right (Commute.one_right C)).pow_right j).smul_right _
  · have hD : (f - 1) * ∑ j ∈ Finset.range (m + 1), c (j + 1) • (f - 1) ^ j =
        ∑ j ∈ Finset.range (m + 2), c j • (f - 1) ^ j := by
      rw [Finset.sum_range_succ' _ (m + 1), hc0, zero_smul, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, pow_succ']
    have hm' : (f - 1) ^ (m + 2) = 0 := pow_eq_zero_of_le (Nat.le_add_right m 2) hm
    have hpow : ∀ (t : ℕ) z, (f ^ t) z =
        ∑ j ∈ Finset.range (m + 2), (t.choose j : K) • ((f - 1) ^ j) z := fun t z => by
      rw [pow_eq_sum_choose_smul (K := K) hm' t]
      simp [LinearMap.sum_apply]
    have hfpow : ∀ (t : ℕ) x y, (f ^ t) ⁅x, y⁆ = ⁅(f ^ t) x, (f ^ t) y⁆ := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        intro x y
        rw [pow_succ', Module.End.mul_apply, ih, hf]
        rfl
    intro x y
    have key := sum_derivative_smul_eq (s := Finset.range (m + 2))
      (s' := Finset.range (m + 2) ×ˢ Finset.range (m + 2)) (p := choosePoly K)
      (q := fun ij => choosePoly K ij.2 * choosePoly K ij.1) (v := fun j => ((f - 1) ^ j) ⁅x, y⁆)
      (w := fun ij => ⁅((f - 1) ^ ij.1) x, ((f - 1) ^ ij.2) y⁆) fun t => by
        simp only [eval_choosePoly, eval_mul]
        rw [← hpow, hfpow, hpow t x, hpow t y, sum_lie_sum, Finset.sum_product]
        simp only [smul_lie, lie_smul, smul_smul]
    have hsum : ∀ z, (∑ j ∈ Finset.range (m + 2), c j • (f - 1) ^ j) z =
        ∑ j ∈ Finset.range (m + 2), c j • ((f - 1) ^ j) z := fun z => by
      simp [LinearMap.sum_apply]
    rw [hD, hsum, hsum, hsum, key, Finset.sum_product]
    simp only [derivative_mul, eval_add, eval_mul, hval, add_smul, Finset.sum_add_distrib]
    rw [add_comm, Finset.sum_comm (s := Finset.range (m + 2)) (t := Finset.range (m + 2))
      (f := fun i j => (eval 0 (derivative (choosePoly K j)) * if i = 0 then 1 else 0) • _)]
    simp [ite_smul, c, sum_lie, lie_sum]

end Logarithm

section Killing

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  {A B : L ≃ₗ⁅K⁆ L}

/-- If two commuting automorphisms have no common fixed vector, then the eigenvalues of the second
one are roots of unity. -/
theorem isOfFinOrder_of_hasEigenvalue (hc : ∀ x, A (B x) = B (A x))
    (h0 : ∀ x, A x = x → B x = x → x = 0) {μ : Kˣ}
    (hμ : End.HasEigenvalue (B.toLinearEquiv : End K L) (μ : K)) : IsOfFinOrder μ := by
  by_contra hfin
  obtain ⟨χ, hχ, hχμ⟩ := exists_map_mul_eq_add hfin
  set f : End K L := (B.toLinearEquiv : L →ₗ[K] L)
  have hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆ := B.map_lie
  have hzero : ∀ x ∈ f.maxGenEigenspace 0, x = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
    rw [zero_smul, sub_zero, Module.End.pow_apply] at hk
    exact B.injective.iterate k (hk.trans (iterate_map_zero f k).symm)
  obtain ⟨D, hD⟩ := exists_end_apply_eq_smul f χ
  have htop : ∀ x, x ∈ ⨆ ν, f.maxGenEigenspace ν := fun x => by
    rw [f.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  have hcomm : ∀ C : L ≃ₗ⁅K⁆ L, (∀ x, C (B x) = B (C x)) → ∀ x, D (C x) = C (D x) := by
    intro C hC x
    induction htop x using Submodule.iSup_induction' with
    | mem ν x hx =>
      have h1 : C x ∈ f.maxGenEigenspace ν := Module.End.mapsTo_maxGenEigenspace_of_comm
        (g := (C.toLinearEquiv : End K L)) (LinearMap.ext fun x => (hC x).symm) ν hx
      rw [hD ν x hx, hD ν _ h1, map_smul]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
  have hder : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ := by
    intro x y
    induction htop x using Submodule.iSup_induction' with
    | mem ν x hx =>
      induction htop y using Submodule.iSup_induction' with
      | mem ν' y hy =>
        by_cases h1 : ν = 0
        · subst h1
          simp [hzero x hx]
        by_cases h2 : ν' = 0
        · subst h2
          simp [hzero y hy]
        rw [hD _ _ (lie_mem_maxGenEigenspace hf hx hy), hD ν x hx, hD ν' y hy, hχ ν ν' h1 h2,
          add_smul, smul_lie, lie_smul]
      | zero => simp
      | add y y' _ _ hy hy' =>
        simp only [lie_add, map_add, hy, hy']
        abel
    | zero => simp
    | add x x' _ _ hx hx' =>
      simp only [add_lie, map_add, hx, hx']
      abel
  have hD0 := derivation_eq_zero h0 hder (hcomm A hc) (hcomm B fun _ => rfl)
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have h1 := hD μ x (Module.End.eigenspace_le_maxGenEigenspace hx.1)
  rw [hD0, hχμ, one_smul] at h1
  exact hx.2 h1.symm

/-- If two commuting automorphisms have no common fixed vector, then the second one has finite
order. -/
theorem isOfFinOrder_right (hc : ∀ x, A (B x) = B (A x)) (h0 : ∀ x, A x = x → B x = x → x = 0) :
    IsOfFinOrder B.toLinearEquiv := by
  set f : End K L := (B.toLinearEquiv : L →ₗ[K] L)
  -- a power of `B` has no eigenvalue other than `1`
  obtain ⟨N, hN, hfN⟩ : ∃ N, 0 < N ∧ ∀ μ, f.HasEigenvalue μ → μ ^ N = 1 := by
    have hunit : ∀ μ, f.HasEigenvalue μ → ∃ n, 0 < n ∧ μ ^ n = 1 := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := by
        rintro rfl
        obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
        exact hx.2 (B.injective ((hx.apply_eq_smul.trans (zero_smul K x)).trans (map_zero B).symm))
      obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1
        (isOfFinOrder_of_hasEigenvalue hc h0 (μ := Units.mk0 μ hμ0) hμ)
      exact ⟨n, hn, by simpa using congrArg Units.val h⟩
    choose! n hn hpow using hunit
    have hfin := Module.End.finite_hasEigenvalue f
    refine ⟨∏ μ ∈ hfin.toFinset, n μ, Finset.prod_pos fun μ hμ => hn μ (by simpa using hμ),
      fun μ hμ => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (hfin.mem_toFinset.2 hμ)
    rw [hk, pow_mul, hpow μ hμ, one_pow]
  have heig : ∀ ν, (f ^ N).HasEigenvalue ν → ν = 1 := by
    intro ν hν
    have h1 := hν.mem_spectrum
    rw [spectrum.map_pow_of_pos f hN] at h1
    obtain ⟨μ, hμ, rfl⟩ := h1
    exact hfN μ (Module.End.hasEigenvalue_iff_mem_spectrum.2 hμ)
  -- so this power is unipotent
  have htop : (f ^ N).maxGenEigenspace 1 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (f ^ N)]
    refine iSup_le fun ν => ?_
    by_cases h : (f ^ N).maxGenEigenspace ν = ⊥
    · exact h.le.trans bot_le
    · rw [heig ν ((Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)).1 h)]
  have hnil : IsNilpotent (f ^ N - 1) := by
    refine ⟨finrank K L, LinearMap.ext fun x => ?_⟩
    have h1 : x ∈ (f ^ N).maxGenEigenspace 1 := htop ▸ Submodule.mem_top
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.mem_genEigenspace_nat, one_smul] at h1
    exact h1
  -- its logarithm is zero
  have hf : ∀ (t : ℕ) x y, (f ^ t) ⁅x, y⁆ = ⁅(f ^ t) x, (f ^ t) y⁆ := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      intro x y
      rw [pow_succ', Module.End.mul_apply, ih]
      exact B.map_lie _ _
  obtain ⟨E, hE, hcomm, hder⟩ := exists_derivation_of_isNilpotent (hf N) hnil
  have hC : ∀ C : L ≃ₗ⁅K⁆ L, (∀ x, C (B x) = B (C x)) →
      ∀ x, ((f ^ N - 1) * E) (C x) = C (((f ^ N - 1) * E) x) := by
    intro C hC x
    have h1 : Commute (C.toLinearEquiv : L →ₗ[K] L) f := LinearMap.ext hC
    have h2 := (h1.pow_right N).sub_right (Commute.one_right _)
    exact (LinearMap.congr_fun (h2.mul_right (hcomm _ (h1.pow_right N))).eq x).symm
  have h1 := derivation_eq_zero h0 hder (hC A hc) (hC B fun _ => rfl)
  have h2 : f ^ N = 1 := sub_eq_zero.1 (hE.mul_left_eq_zero.1 h1)
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, LinearEquiv.toLinearMap_injective
    ((map_pow LinearEquiv.automorphismGroup.toLinearMapMonoidHom B.toLinearEquiv N).trans h2)⟩

/-- **Commuting automorphisms without a common fixed vector have finite order.**  If two commuting
automorphisms of a semisimple Lie algebra over an algebraically closed field of characteristic zero
fix no common vector except zero, then both have finite order. -/
theorem isOfFinOrder_of_forall_eq_zero (hc : ∀ x, A (B x) = B (A x))
    (h0 : ∀ x, A x = x → B x = x → x = 0) :
    IsOfFinOrder A.toLinearEquiv ∧ IsOfFinOrder B.toLinearEquiv :=
  ⟨isOfFinOrder_right (fun x => (hc x).symm) fun x hB hA => h0 x hA hB, isOfFinOrder_right hc h0⟩

end Killing

end Published.Links.CommutingPair
