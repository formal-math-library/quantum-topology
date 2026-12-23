import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The `ℓ`-adic character of a finite field

The automorphisms of an algebraic closure of a finite field act on the extension of degree `n` by a
power of the Frobenius. For the powers `n` of a prime number `ℓ` the exponents form an `ℓ`-adic
integer. This gives a continuous homomorphism from the Galois group to `ℤ_ℓ` that takes the
Frobenius to one.
-/

open FiniteField Polynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

variable (k K : Type*) [Field k] [Fintype k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

/-- The elements of an algebraic extension that are fixed by a power of the Frobenius. -/
noncomputable def frobeniusFixed (n : ℕ) : IntermediateField k K :=
  IntermediateField.fixedField (Subgroup.zpowers (frobeniusAlgEquivOfAlgebraic k K ^ n))

variable {k K}

/-- The powers of the Frobenius. -/
theorem frobenius_pow_apply (n : ℕ) (x : K) :
    (frobeniusAlgEquivOfAlgebraic k K ^ n) x = x ^ Fintype.card k ^ n := by
  rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- An element is fixed by all powers of an automorphism if it is fixed by the automorphism. -/
theorem mem_frobeniusFixed {n : ℕ} {x : K} :
    x ∈ frobeniusFixed k K n ↔ (frobeniusAlgEquivOfAlgebraic k K ^ n) x = x := by
  rw [frobeniusFixed, IntermediateField.mem_fixedField_iff]
  exact ⟨fun h ↦ h _ (Subgroup.mem_zpowers _), fun h _ hf ↦
    Subgroup.zpowers_le.2 (show _ ∈ MulAction.stabilizer Gal(K/k) x from h) hf⟩

/-- The fixed field of a power of the Frobenius grows with the exponent. -/
theorem frobeniusFixed_le {m n : ℕ} (h : m ∣ n) : frobeniusFixed k K m ≤ frobeniusFixed k K n := by
  obtain ⟨r, rfl⟩ := h
  intro x hx
  rw [mem_frobeniusFixed] at hx ⊢
  rw [pow_mul]
  exact pow_mem (show _ ∈ MulAction.stabilizer Gal(K/k) x from hx) r

/-- The number of elements that are fixed by a power of the Frobenius. -/
theorem natCard_frobeniusFixed [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (frobeniusFixed k K n) = Fintype.card k ^ n := by
  obtain ⟨p, _⟩ := CharP.exists K
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  obtain ⟨m, hp, hm⟩ := FiniteField.card k p
  have hq : 1 < Fintype.card k ^ n := Nat.one_lt_pow hn Fintype.one_lt_card
  have hsep : (X ^ Fintype.card k ^ n - X : K[X]).Separable :=
    galois_poly_separable p _ (dvd_pow (hm ▸ dvd_pow_self p m.ne_zero) hn)
  have h₁ := card_rootSet_eq_natDegree (K := K) hsep (IsAlgClosed.splits _)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq K hq] at h₁
  rw [← h₁, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [mem_frobeniusFixed, frobenius_pow_apply, mem_rootSet]
  simp [sub_eq_zero, FiniteField.X_pow_card_sub_X_ne_zero K hq]

/-- The Frobenius of the extension of degree `n` has order `n`. -/
theorem orderOf_frobeniusFixed [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) :
    Finite (frobeniusFixed k K n) ∧
      orderOf (frobeniusAlgEquivOfAlgebraic k (frobeniusFixed k K n)) = n := by
  have hq := Nat.card_eq_fintype_card (α := k) ▸ Fintype.one_lt_card (α := k)
  have h := natCard_frobeniusFixed (k := k) (K := K) hn
  have : Finite (frobeniusFixed k K n) :=
    Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero n Fintype.card_ne_zero)
  refine ⟨this, (orderOf_frobeniusAlgEquivOfAlgebraic k _).trans (Nat.pow_right_injective hq ?_)⟩
  simp only [Nat.card_eq_fintype_card]
  rw [← h, ← Nat.card_eq_fintype_card, ← Module.natCard_eq_pow_finrank]

/-- Automorphisms act on the extension of degree `n` by powers of the Frobenius. -/
theorem exists_forall_eq_frobenius [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) (σ : Gal(K/k)) :
    ∃ i : ℕ, ∀ x ∈ frobeniusFixed k K n, σ x = (frobeniusAlgEquivOfAlgebraic k K ^ i) x := by
  have := (orderOf_frobeniusFixed (k := k) (K := K) hn).1
  obtain ⟨i, hi⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow k (frobeniusFixed k K n)).2
    (AlgEquiv.restrictNormalHom _ σ)
  refine ⟨i, fun x hx ↦ ?_⟩
  have h := congrArg Subtype.val (DFunLike.congr_fun hi ⟨x, hx⟩)
  rw [AlgEquiv.restrictNormalHom_apply] at h
  rw [← h]
  simp only [frobenius_pow_apply]
  rfl

/-- The exponent of the Frobenius on the extension of degree `n` is unique modulo `n`. -/
theorem modEq_of_forall_eq_frobenius [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) {i j : ℕ}
    (h : ∀ x ∈ frobeniusFixed k K n, (frobeniusAlgEquivOfAlgebraic k K ^ i) x =
      (frobeniusAlgEquivOfAlgebraic k K ^ j) x) : i ≡ j [MOD n] := by
  rw [← (orderOf_frobeniusFixed (k := k) (K := K) hn).2, ← pow_eq_pow_iff_modEq]
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  have := h x.1 x.2
  simp only [frobenius_pow_apply] at this ⊢
  exact this

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The character of the absolute Galois group of a finite field with values in the `ℓ`-adic
integers that takes the Frobenius to one. -/
theorem exists_frobeniusCharacter [IsAlgClosed K] : ∃ χ : Gal(K/k) → ℤ_[ℓ], Continuous χ ∧
    (∀ σ τ, χ (σ * τ) = χ σ + χ τ) ∧ χ (frobeniusAlgEquivOfAlgebraic k K) = 1 := by
  have hℓ (n : ℕ) : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  choose c hc using fun (σ : Gal(K/k)) (n : ℕ) ↦ exists_forall_eq_frobenius (hℓ n) σ
  have hc' (σ : Gal(K/k)) (n : ℕ) : (ℓ : ℤ) ^ n ∣ c σ (n + 1) - c σ n := by
    have := modEq_of_forall_eq_frobenius (hℓ n) fun x hx ↦ (hc σ n x hx).symm.trans
      (hc σ (n + 1) x (frobeniusFixed_le (pow_dvd_pow ℓ n.le_succ) hx))
    exact_mod_cast (Nat.modEq_iff_dvd.1 this)
  let χ (σ : Gal(K/k)) : ℤ_[ℓ] := PadicInt.ofIntSeq _
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n ↦ c σ n) ℓ (hc' σ))
  have hχ (σ : Gal(K/k)) (n i : ℕ) (h : ∀ x ∈ frobeniusFixed k K (ℓ ^ n), σ x =
      (frobeniusAlgEquivOfAlgebraic k K ^ i) x) : PadicInt.toZModPow n (χ σ) = i := by
    refine (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ ℓ (hc' σ) n).trans ?_
    have := modEq_of_forall_eq_frobenius (hℓ n) fun x hx ↦ (hc σ n x hx).symm.trans (h x hx)
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 this
  have hmul (σ τ : Gal(K/k)) : χ (σ * τ) = χ σ + χ τ := by
    refine PadicInt.ext_of_toZModPow.1 fun n ↦ ?_
    rw [map_add, hχ σ n _ (hc σ n), hχ τ n _ (hc τ n), ← Nat.cast_add]
    refine hχ _ n _ fun x hx ↦ ?_
    rw [AlgEquiv.mul_apply, hc τ n x hx, frobenius_pow_apply, map_pow, hc σ n x hx,
      frobenius_pow_apply, frobenius_pow_apply, ← pow_mul, pow_add]
  refine ⟨χ, continuous_iff_continuousAt.2 fun σ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_, hmul,
    PadicInt.ext_of_toZModPow.1 fun n ↦ ?_⟩
  · obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ℓ hε
    have := (orderOf_frobeniusFixed (k := k) (K := K) (hℓ n)).1
    have h := ((frobeniusFixed k K (ℓ ^ n)).fixingSubgroup_isOpen.leftCoset σ).mem_nhds
      (mem_own_leftCoset _ σ)
    filter_upwards [h] with τ hτ
    refine lt_of_le_of_lt ?_ hn
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero, hχ σ n _ (hc σ n)]
    refine hχ τ n _ fun x hx ↦ (σ.symm_apply_eq.1 ?_).trans (hc σ n x hx)
    exact (mem_leftCoset_iff σ).1 hτ ⟨x, hx⟩
  · rw [map_one, ← Nat.cast_one]
    exact hχ _ n 1 fun x _ ↦ by rw [pow_one]

end ComparisonTheorems.GeometricCanonicalBasis
