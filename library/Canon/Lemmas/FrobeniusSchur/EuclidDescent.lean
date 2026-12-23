import Canon.Lemmas.LinearAlgebra.TraceRootsOfUnity
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Euclidean descent for families of traces, and its cyclotomic consequences

This file contains no categories.  It treats a family of complex numbers `ν m l X`, indexed by a
natural number `m`, an integer `l` and an element `X` of a finite set with a surjection
`X ↦ star X` onto itself, that satisfies the two relations of the generalized Frobenius–Schur
indicators `ν^X_{m,l}(V)` of a fixed object `V`:

* the relation for `𝔰`: `∑ Y, s X Y * ν m (-l) Y = d * ν l m (star X)` for natural numbers `m`,
  `l`;
* the relation for `𝔱`: for `m > 0` the `ν m l X` are the traces of the integer powers of an
  invertible endomorphism `E` with `E ^ m = (θ X)⁻¹`, so that
  `ν m (l + m) X = (θ X)⁻¹ * ν m l X`.

The Euclidean algorithm on the pair `(m, l)` writes every `ν m l X` with `m > 0` through the
numbers `ν j 0 Y`, which are dimensions, the entries of `s`, `d⁻¹` and the `θ Y`.

## Main results

* `FrobeniusSchur.mem_of_descent`: the descent, for a subfield `F` of any field: if `s`, `d`,
  the `θ X` and the `ν m 0 X` lie in `F`, so does every `ν m l X` with `m > 0`.
* `FrobeniusSchur.mem_adjoin_int_of_isIntegral`: for a primitive `N`-th root of unity `ζ` in a
  field of characteristic zero, the elements of `ℚ(ζ)` that are integral over `ℤ` lie in `ℤ[ζ]`.
* `FrobeniusSchur.exists_algEquiv_gen_zpow`: for `a` prime to `N` the field `ℚ(ζ)` has an
  automorphism raising `ζ` to the power `a`.
* `FrobeniusSchur.coe_algEquiv_eq_sum_zpow`: such an automorphism sends an element of `ℚ(ζ)` of
  the form `∑ μ, f μ * μ ^ l`, with the `μ` roots of unity of order dividing a multiple `M` of
  `N` and `a` prime to `M`, to `∑ μ, f μ * μ ^ (a * l)`.
* `FrobeniusSchur.exists_finset_trace_pow`: the traces of the integer powers of an endomorphism
  `E` with `E ^ m = c • 1` are such sums over the `m`-th roots of `c`.
* `FrobeniusSchur.mem_adjoin_and_galois_of_descent`: with `s`, `d` in `ℚ(ζ)` and `θ X ^ N = 1`,
  every `ν m l X` lies in `ℤ[ζ]`, and the automorphism `ζ ↦ ζ ^ a` sends `ν m l X` to
  `ν m (a * l) X` when `a` is prime to `N` and to `m`.
-/

namespace FrobeniusSchur

open Finset

section Descent

variable {k : Type*} [Field k] {I : Type*} [Fintype I]

/-- If `ν (l + m) = θ⁻¹ * ν l` for all integers `l`, then `ν (l + q * m) = θ ^ (-q) * ν l` for
all integers `l` and `q`. -/
theorem descent_add_mul {θ : k} (hθ : θ ≠ 0) {ν : ℤ → k} {m : ℤ}
    (hT : ∀ l : ℤ, ν (l + m) = θ⁻¹ * ν l) (l q : ℤ) :
    ν (l + q * m) = θ ^ (-q) * ν l := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, ← add_assoc, hT, ih, neg_add, zpow_add₀ hθ, zpow_neg_one]
    ring
  | pred q ih =>
    have h := hT (l + (-(q : ℤ) - 1) * m)
    have e : l + (-(q : ℤ) - 1) * m + m = l + -(q : ℤ) * m := by ring
    rw [e, ih, neg_neg] at h
    have h' : ν (l + (-(q : ℤ) - 1) * m) = θ * (θ ^ (q : ℤ) * ν l) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul]
    have e2 : -(-(q : ℤ) - 1) = (q : ℤ) + 1 := by ring
    rw [h', e2, zpow_add₀ hθ, zpow_one]
    ring

/-- **The Euclidean descent.**  Let `ν m l X` be numbers indexed by a natural number `m`, an
integer `l` and an element `X` of a finite set with a surjection `star` onto itself, in a field
`k` with a subfield `F`.  Suppose that `∑ Y, s X Y * ν m (-l) Y = d * ν l m (star X)` for all
natural numbers `m`, `l`, with `d ≠ 0` and the entries of `s` and `d` in `F`; that
`ν m (l + m) X = (θ X)⁻¹ * ν m l X` for `m > 0`, with `θ X ≠ 0` in `F`; and that the `ν m 0 X`
lie in `F`.  Then every `ν m l X` with `m > 0` lies in `F`. -/
theorem mem_of_descent (F : Subfield k) {s : Matrix I I k} {d : k} {θ : I → k}
    {ν : ℕ → ℤ → I → k} {star : I → I} (hstar : Function.Surjective star)
    (hs : ∀ X Y, s X Y ∈ F) (hd : d ≠ 0) (hdF : d ∈ F)
    (hθ : ∀ X, θ X ≠ 0) (hθF : ∀ X, θ X ∈ F)
    (hS : ∀ (m l : ℕ) (X : I), ∑ Y, s X Y * ν m (-(l : ℤ)) Y = d * ν l m (star X))
    (hT : ∀ m : ℕ, 0 < m → ∀ (l : ℤ) (X : I), ν m (l + m) X = (θ X)⁻¹ * ν m l X)
    (h0 : ∀ (m : ℕ) (X : I), ν m 0 X ∈ F) :
    ∀ m : ℕ, 0 < m → ∀ (l : ℤ) (X : I), ν m l X ∈ F := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm l X
    have key : ∀ r : ℕ, r < m → ν m r X ∈ F := by
      intro r hr
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simpa using h0 m X
      · obtain ⟨b, rfl⟩ := hstar X
        have h3 : ν m r (star b) = d⁻¹ * ∑ Y, s b Y * ν r (-(m : ℤ)) Y := by
          rw [hS r m b, ← mul_assoc d⁻¹, inv_mul_cancel₀ hd, one_mul]
        rw [h3]
        exact F.mul_mem (F.inv_mem hdF) (F.sum_mem fun Y _ => F.mul_mem (hs b Y)
          (ih r hr hr0 (-(m : ℤ)) Y))
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have e : l = ((l % m).toNat : ℤ) + (l / m) * m := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg l hm'), mul_comm]
      exact (Int.emod_add_mul_ediv l m).symm
    have h4 := descent_add_mul (hθ X) (ν := fun l => ν m l X) (m := m)
      (fun l => hT m hm l X) ((l % m).toNat : ℤ) (l / m)
    rw [← e] at h4
    rw [h4]
    refine F.mul_mem (F.zpow_mem (hθF X) _) (key _ ?_)
    have := Int.emod_lt_of_pos l (by exact_mod_cast hm : (0 : ℤ) < m)
    omega

/-- In the situation of `mem_of_descent`, the numbers `ν 0 m X` with `m` a natural number lie in
`F` as well. -/
theorem mem_of_descent_zero (F : Subfield k) {s : Matrix I I k} {d : k}
    {ν : ℕ → ℤ → I → k} {star : I → I} (hstar : Function.Surjective star)
    (hs : ∀ X Y, s X Y ∈ F) (hd : d ≠ 0) (hdF : d ∈ F)
    (hS : ∀ (m l : ℕ) (X : I), ∑ Y, s X Y * ν m (-(l : ℤ)) Y = d * ν l m (star X))
    (h0 : ∀ (m : ℕ) (X : I), ν m 0 X ∈ F) (m : ℕ) (X : I) : ν 0 m X ∈ F := by
  obtain ⟨b, rfl⟩ := hstar X
  have h3 : ν 0 m (star b) = d⁻¹ * ∑ Y, s b Y * ν m (-((0 : ℕ) : ℤ)) Y := by
    rw [hS m 0 b, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [h3]
  exact F.mul_mem (F.inv_mem hdF) (F.sum_mem fun Y _ => F.mul_mem (hs b Y) (by simpa using h0 m Y))

end Descent

section CharacterSums

variable {k : Type*} [Field k]

/-- Shifting the exponent of a sum of powers by `m`, when all the bases have the same `m`-th
power `c`. -/
theorem sum_zpow_add_eq_mul {J : Finset k} {f : k → ℕ} {m : ℕ} (hm : 0 < m) {c : k}
    (hc : c ≠ 0) (hJ : ∀ μ ∈ J, μ ^ m = c) (l : ℤ) :
    ∑ μ ∈ J, (f μ : k) * μ ^ (l + m) = c * ∑ μ ∈ J, (f μ : k) * μ ^ l := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hJ 0 hμ, zero_pow hm.ne'])
  rw [zpow_add₀ hμ0, zpow_natCast, hJ μ hμ]
  ring

/-- A sum of integer powers of roots of unity, with natural multiplicities, is integral over
`ℤ`. -/
theorem isIntegral_sum_zpow {J : Finset k} {f : k → ℕ} {M : ℕ} (hM : 0 < M)
    (hJ : ∀ μ ∈ J, μ ^ M = 1) (l : ℤ) : IsIntegral ℤ (∑ μ ∈ J, (f μ : k) * μ ^ l) := by
  refine IsIntegral.sum _ fun μ hμ => IsIntegral.mul (isIntegral_natCast _) ?_
  refine IsIntegral.of_pow hM ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hJ μ hμ, one_zpow]
  exact isIntegral_one

/-- For a root of unity `μ` of order dividing `M`, integer powers of `μ` depend on the exponent
modulo `M` only. -/
theorem zpow_eq_pow_of_modEq {μ : k} {M : ℕ} (hM : 0 < M) (hμ : μ ^ M = 1) {a : ℤ} {a' : ℕ}
    (h : (a' : ℤ) ≡ a [ZMOD M]) : μ ^ a = μ ^ a' := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne'] at hμ
    exact zero_ne_one hμ
  obtain ⟨t, ht⟩ := h.dvd
  have e : a = a' + M * t := by rw [← ht]; ring
  rw [e, zpow_add₀ hμ0, zpow_mul, zpow_natCast, zpow_natCast, hμ, one_zpow, mul_one]

end CharacterSums

/-- An integer prime to `N > 0` is congruent modulo `N` to a natural number prime to `N`. -/
theorem exists_nat_coprime_modEq {N : ℕ} (hN : 0 < N) {a : ℤ} (ha : IsCoprime a (N : ℤ)) :
    ∃ a' : ℕ, a'.Coprime N ∧ (a' : ℤ) ≡ a [ZMOD N] := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨(a % N).toNat, ?_, ?_⟩
  · have h : IsCoprime (((a % N).toNat : ℤ)) (N : ℤ) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg a hN')]
      have e : a % N = a + (N : ℤ) * (-(a / N)) := by rw [Int.emod_def]; ring
      rw [e]
      exact ha.add_mul_left_left _
    exact Nat.isCoprime_iff_coprime.1 h
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg a hN')]
    exact Int.mod_modEq a N

section Cyclotomic

open IntermediateField Polynomial

variable {k : Type*} [Field k] [CharZero k] {N : ℕ} {ζ : k}

/-- A root of unity is algebraic over `ℚ`. -/
theorem isAlgebraic_of_pow_eq_one (hN : 0 < N) (hζ : ζ ^ N = 1) : IsAlgebraic ℚ ζ :=
  (IsIntegral.of_pow hN (by rw [hζ]; exact isIntegral_one)).isAlgebraic

/-- The subfield `ℚ(ζ)` generated by a primitive `N`-th root of unity is a cyclotomic extension
of `ℚ`. -/
theorem isCyclotomicExtension_adjoin (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) :
    IsCyclotomicExtension {N} ℚ ℚ⟮ζ⟯ := by
  have : NeZero N := ⟨hN.ne'⟩
  change IsCyclotomicExtension {N} ℚ ℚ⟮ζ⟯.toSubalgebra
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (isAlgebraic_of_pow_eq_one hN hζ.pow_eq_one)]
  exact hζ.adjoin_isCyclotomicExtension ℚ

/-- The generator of `ℚ(ζ)` is a primitive root of unity there. -/
theorem isPrimitiveRoot_gen (hζ : IsPrimitiveRoot ζ N) :
    IsPrimitiveRoot (AdjoinSimple.gen ℚ ζ) N :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 (by rwa [AdjoinSimple.coe_gen])

/-- Every element of `ℚ(ζ)` is a polynomial in the generator. -/
theorem exists_aeval_gen_eq (hN : 0 < N) (hζ : ζ ^ N = 1) (x : ℚ⟮ζ⟯) :
    ∃ p : ℚ[X], aeval (AdjoinSimple.gen ℚ ζ) p = x := by
  have hx : (x : k) ∈ ℚ⟮ζ⟯.toSubalgebra := x.2
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (isAlgebraic_of_pow_eq_one hN hζ),
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  refine ⟨p, Subtype.ext ?_⟩
  have h := aeval_algHom_apply ℚ⟮ζ⟯.val (AdjoinSimple.gen ℚ ζ) p
  rw [IntermediateField.coe_val] at h
  rw [← hp]
  simpa using h.symm

/-- The elements of `ℚ(ζ)` that are integral over `ℤ` lie in `ℤ[ζ]`, for a primitive `N`-th root
of unity `ζ`. -/
theorem mem_adjoin_int_of_isIntegral (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {x : k}
    (hx : x ∈ ℚ⟮ζ⟯) (hint : IsIntegral ℤ x) : x ∈ Algebra.adjoin ℤ {ζ} := by
  have : NeZero N := ⟨hN.ne'⟩
  have := isCyclotomicExtension_adjoin hN hζ
  have hcl := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (K := ℚ⟮ζ⟯)
    (isPrimitiveRoot_gen hζ)
  have hy : IsIntegral ℤ (⟨x, hx⟩ : ℚ⟮ζ⟯) :=
    (isIntegral_algebraMap_iff (B := k) (FaithfulSMul.algebraMap_injective ℚ⟮ζ⟯ k)).1 hint
  obtain ⟨w, hw⟩ := hcl.isIntegral_iff.1 hy
  have key : ∀ y ∈ Algebra.adjoin ℤ {AdjoinSimple.gen ℚ ζ}, ((y : ℚ⟮ζ⟯) : k) ∈
      Algebra.adjoin ℤ {ζ} := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy, AdjoinSimple.coe_gen]
      exact Algebra.self_mem_adjoin_singleton ℤ ζ
    | algebraMap r => simp
    | add y z _ _ hy hz => simpa using Subalgebra.add_mem _ hy hz
    | mul y z _ _ hy hz => simpa using Subalgebra.mul_mem _ hy hz
  have h := key w w.2
  rwa [show ((w : ℚ⟮ζ⟯) : k) = x from congrArg Subtype.val hw] at h

/-- An automorphism of `ℚ(ζ)` that raises the generator to the power `a` sends a polynomial in
`ζ` to the same polynomial in `ζ ^ a`. -/
theorem coe_algEquiv_aeval_gen {a : ℤ} {σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯}
    (hσ : σ (AdjoinSimple.gen ℚ ζ) = AdjoinSimple.gen ℚ ζ ^ a) (p : ℚ[X]) :
    ((σ (aeval (AdjoinSimple.gen ℚ ζ) p) : ℚ⟮ζ⟯) : k) = aeval (ζ ^ a) p := by
  have h1 := aeval_algHom_apply (σ : ℚ⟮ζ⟯ →ₐ[ℚ] ℚ⟮ζ⟯) (AdjoinSimple.gen ℚ ζ) p
  have h2 := aeval_algHom_apply ℚ⟮ζ⟯.val (AdjoinSimple.gen ℚ ζ ^ a) p
  rw [AlgEquiv.coe_toAlgHom, hσ] at h1
  have e : ℚ⟮ζ⟯.val (AdjoinSimple.gen ℚ ζ ^ a) = ζ ^ a := by
    rw [map_zpow₀]
    simp
  rw [e] at h2
  rw [← h1]
  exact h2.symm

/-- For `a` prime to `N` the field `ℚ(ζ)`, with `ζ` a primitive `N`-th root of unity, has an
automorphism that raises the generator to the power `a`. -/
theorem exists_algEquiv_gen_zpow (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {a : ℤ}
    (ha : IsCoprime a (N : ℤ)) :
    ∃ σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, σ (AdjoinSimple.gen ℚ ζ) = AdjoinSimple.gen ℚ ζ ^ a := by
  have : NeZero N := ⟨hN.ne'⟩
  have := isCyclotomicExtension_adjoin hN hζ
  have hirr : Irreducible (cyclotomic N ℚ) := cyclotomic.irreducible_rat hN
  have hz := IsCyclotomicExtension.zeta_spec N ℚ ℚ⟮ζ⟯
  have hg := isPrimitiveRoot_gen hζ
  obtain ⟨a', hcop, ha'⟩ := exists_nat_coprime_modEq hN ha
  refine ⟨IsCyclotomicExtension.fromZetaAut (hz.pow_of_coprime _ hcop) hirr, ?_⟩
  have hspec := IsCyclotomicExtension.fromZetaAut_spec (hz.pow_of_coprime _ hcop) hirr
  obtain ⟨j, -, hj⟩ := hz.eq_pow_of_pow_eq_one hg.pow_eq_one
  rw [zpow_eq_pow_of_modEq hN hg.pow_eq_one ha', ← hj, map_pow, hspec, ← pow_mul, ← pow_mul,
    mul_comm]

/-- Galois action on sums of roots of unity, with the cyclotomic field `ℚ(μ_M)` given as an
abstract cyclotomic extension `L` of `ℚ`. -/
theorem coe_algEquiv_eq_sum_zpow_of_isCyclotomicExtension (L : Type*) [Field L] [Algebra ℚ L]
    {M : ℕ} [NeZero M] [IsCyclotomicExtension {M} ℚ L] (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N)
    {a : ℤ}
    {σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯} (hσ : σ (AdjoinSimple.gen ℚ ζ) = AdjoinSimple.gen ℚ ζ ^ a)
    (hNM : N ∣ M) (haM : IsCoprime a (M : ℤ)) {ω : k}
    (hω : IsPrimitiveRoot ω M) {J : Finset k} {f : k → ℕ} (hJ : ∀ μ ∈ J, μ ^ M = 1) (l : ℤ)
    {x : ℚ⟮ζ⟯} (hx : (x : k) = ∑ μ ∈ J, (f μ : k) * μ ^ l) :
    ((σ x : ℚ⟮ζ⟯) : k) = ∑ μ ∈ J, (f μ : k) * μ ^ (a * l) := by
  have hM : 0 < M := NeZero.pos M
  have hζM : ζ ^ M = 1 := by
    obtain ⟨t, rfl⟩ := hNM
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  -- the abstract cyclotomic field, its embedding and its automorphism
  have hirr : Irreducible (cyclotomic M ℚ) := cyclotomic.irreducible_rat hM
  have hz : IsPrimitiveRoot (IsCyclotomicExtension.zeta M ℚ (L)) M :=
    IsCyclotomicExtension.zeta_spec M ℚ (L)
  obtain ⟨φ, hφ⟩ : ∃ φ : L →ₐ[ℚ] k,
      φ (IsCyclotomicExtension.zeta M ℚ (L)) = ω := by
    have hω' : ω ∈ primitiveRoots M k := (mem_primitiveRoots hM).2 hω
    refine ⟨(hz.embeddingsEquivPrimitiveRoots k hirr).symm ⟨ω, hω'⟩, ?_⟩
    have h := hz.embeddingsEquivPrimitiveRoots_apply_coe k hirr
      ((hz.embeddingsEquivPrimitiveRoots k hirr).symm ⟨ω, hω'⟩)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  obtain ⟨a', hcop, ha'⟩ := exists_nat_coprime_modEq hM haM
  obtain ⟨τ, hτ⟩ : ∃ τ : L ≃ₐ[ℚ] L,
      τ (IsCyclotomicExtension.zeta M ℚ (L)) =
        IsCyclotomicExtension.zeta M ℚ (L) ^ a' :=
    ⟨IsCyclotomicExtension.fromZetaAut (hz.pow_of_coprime a' hcop) hirr,
      IsCyclotomicExtension.fromZetaAut_spec _ hirr⟩
  generalize IsCyclotomicExtension.zeta M ℚ (L) = z at hz hφ hτ
  have hφinj : Function.Injective φ := φ.toRingHom.injective
  -- `x` as a polynomial in `ζ`, and `ζ` as a power of `ω`
  obtain ⟨p, rfl⟩ := exists_aeval_gen_eq hN hζ.pow_eq_one x
  obtain ⟨j, -, hj⟩ := hω.eq_pow_of_pow_eq_one hζM
  have hφy : φ (aeval (z ^ j) p) = aeval ζ p := by
    rw [← aeval_algHom_apply, map_pow, hφ, hj]
  have hx' : aeval ζ p = ∑ μ ∈ J, (f μ : k) * μ ^ l := by
    rw [← hx]
    have h := aeval_algHom_apply ℚ⟮ζ⟯.val (AdjoinSimple.gen ℚ ζ) p
    simpa using h
  have hσx : ((σ (aeval (AdjoinSimple.gen ℚ ζ) p) : ℚ⟮ζ⟯) : k) = φ (τ (aeval (z ^ j) p)) := by
    rw [coe_algEquiv_aeval_gen hσ, ← AlgEquiv.coe_toAlgHom, ← aeval_algHom_apply,
      ← aeval_algHom_apply, AlgEquiv.coe_toAlgHom, map_pow, hτ, map_pow, map_pow, hφ,
      zpow_eq_pow_of_modEq hM hζM ha', ← hj, ← pow_mul, ← pow_mul, mul_comm]
  -- the sum of roots of unity, lifted to the cyclotomic field
  choose! i hi using fun μ (hμ : μ ∈ J) => hω.eq_pow_of_pow_eq_one (hJ μ hμ)
  have hφy' : φ (∑ μ ∈ J, (f μ : L) * (z ^ i μ) ^ l) = aeval ζ p := by
    rw [hx', map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [map_mul, map_natCast, map_zpow₀, map_pow, hφ, (hi μ hμ).2]
  rw [hσx, hφinj (hφy.trans hφy'.symm), map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [map_mul, map_natCast, map_mul, map_natCast, map_zpow₀, map_zpow₀, map_pow, map_pow, hτ,
    map_pow, hφ, ← pow_mul, mul_comm a' (i μ), pow_mul, (hi μ hμ).2, zpow_mul,
    zpow_eq_pow_of_modEq hM (hJ μ hμ) ha']

/-- **Galois action on sums of roots of unity.**  Let `ζ` be a primitive `N`-th root of unity
in a field of characteristic zero that also contains a primitive `M`-th root of unity, where
`N ∣ M`, and let `σ` be an automorphism of `ℚ(ζ)` raising the generator to the power `a`, with
`a` prime to `M`.  If an element `x` of `ℚ(ζ)` is a sum `∑ μ ∈ J, f μ * μ ^ l` of powers of
`M`-th roots of unity with natural multiplicities, then `σ x = ∑ μ ∈ J, f μ * μ ^ (a * l)`. -/
theorem coe_algEquiv_eq_sum_zpow (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {a : ℤ}
    {σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯} (hσ : σ (AdjoinSimple.gen ℚ ζ) = AdjoinSimple.gen ℚ ζ ^ a)
    {M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (haM : IsCoprime a (M : ℤ)) {ω : k}
    (hω : IsPrimitiveRoot ω M) {J : Finset k} {f : k → ℕ} (hJ : ∀ μ ∈ J, μ ^ M = 1) (l : ℤ)
    {x : ℚ⟮ζ⟯} (hx : (x : k) = ∑ μ ∈ J, (f μ : k) * μ ^ l) :
    ((σ x : ℚ⟮ζ⟯) : k) = ∑ μ ∈ J, (f μ : k) * μ ^ (a * l) := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero ((M : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 hM.ne'⟩
  let _ : Algebra ℚ (CyclotomicField M ℚ) := CyclotomicField.algebra M ℚ
  have : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  exact coe_algEquiv_eq_sum_zpow_of_isCyclotomicExtension (CyclotomicField M ℚ) hN hζ hσ hNM haM
    hω hJ l hx

end Cyclotomic

section Trace

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {W : Type*} [AddCommGroup W]
  [Module k W] [FiniteDimensional k W]

/-- **Traces of the integer powers of an endomorphism with a scalar power.**  Let `E` be an
endomorphism of a finite-dimensional space over an algebraically closed field of characteristic
zero with `E ^ m = c • 1`, where `m > 0` and `c ≠ 0`, and let `E'` be a right inverse of `E`.
Then there are finitely many `m`-th roots `μ` of `c`, with natural multiplicities `f μ`, such
that the trace of `E ^ l` is `∑ μ, f μ * μ ^ l` and the trace of `E' ^ l` is
`∑ μ, f μ * μ ^ (-l)`, for every natural number `l`. -/
theorem exists_finset_trace_pow {E E' : Module.End k W} (hEE' : E * E' = 1) {m : ℕ}
    (hm : 0 < m) {c : k} (hc : c ≠ 0) (hE : E ^ m = c • (1 : Module.End k W)) :
    ∃ (J : Finset k) (f : k → ℕ), (∀ μ ∈ J, μ ^ m = c) ∧
      ∀ l : ℕ, LinearMap.trace k W (E ^ l) = ∑ μ ∈ J, (f μ : k) * μ ^ (l : ℤ) ∧
        LinearMap.trace k W (E' ^ l) = ∑ μ ∈ J, (f μ : k) * μ ^ (-(l : ℤ)) := by
  classical
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq c hm
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hc₀, zero_pow hm.ne'])
  have : NeZero ((m : ℕ) : k) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k m
  -- the rescaled endomorphism has order dividing `m`
  have hE₀ : (c₀⁻¹ • E) ^ m = 1 := by
    rw [smul_pow, hE, smul_smul, inv_pow, hc₀, inv_mul_cancel₀ hc, one_smul]
  have hEpow : ∀ l : ℕ, E ^ l = c₀ ^ l • (c₀⁻¹ • E) ^ l := by
    intro l
    rw [smul_pow, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero l hc₀0), one_smul]
  have hinj : ∀ x ∈ Finset.range m, ∀ y ∈ Finset.range m, c₀ * ζ ^ x = c₀ * ζ ^ y → x = y := by
    intro x hx y hy h
    exact hζ.pow_inj (Finset.mem_range.1 hx) (Finset.mem_range.1 hy) (mul_left_cancel₀ hc₀0 h)
  have hJ : ∀ μ ∈ (Finset.range m).image (fun i => c₀ * ζ ^ i), μ ^ m = c := by
    intro μ hμ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hμ
    rw [mul_pow, hc₀, ← pow_mul, mul_comm i m, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have htr : ∀ l : ℕ, LinearMap.trace k W (E ^ l) = ∑ μ ∈ (Finset.range m).image
      (fun i => c₀ * ζ ^ i), (Module.finrank k ((c₀⁻¹ • E).eigenspace (c₀⁻¹ * μ)) : k) * μ ^ l := by
    intro l
    rw [Finset.sum_image hinj, hEpow l, map_smul,
      Module.End.trace_pow_eq_sum_of_pow_eq_one hm hζ hE₀ l, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inv_mul_cancel_left₀ hc₀0, mul_pow, ← pow_mul]
    ring
  -- the right inverse is a multiple of a power of `E`
  have hE' : E' = c⁻¹ • E ^ (m - 1) := by
    have h1 : (c⁻¹ • E ^ (m - 1)) * E = 1 := by
      rw [smul_mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, hE, smul_smul, inv_mul_cancel₀ hc,
        one_smul]
    calc E' = ((c⁻¹ • E ^ (m - 1)) * E) * E' := by rw [h1, one_mul]
      _ = c⁻¹ • E ^ (m - 1) := by rw [mul_assoc, hEE', mul_one]
  refine ⟨_, _, hJ, fun l => ⟨by simpa using htr l, ?_⟩⟩
  rw [hE', smul_pow, map_smul, ← pow_mul, htr, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hJ 0 hμ, zero_pow hm.ne'])
  have h2 : μ ^ (m - 1) = c * μ⁻¹ := by
    rw [← hJ μ hμ, eq_mul_inv_iff_mul_eq₀ hμ0, ← pow_succ, Nat.sub_add_cancel hm]
  rw [pow_mul, h2, mul_pow, zpow_neg, zpow_natCast, inv_pow, inv_pow]
  field_simp

end Trace

section Main

open IntermediateField Polynomial ComplexConjugate

variable {I : Type*} [Fintype I] {N : ℕ} {ζ : ℂ}

/-- Complex conjugation preserves the subfield generated by a root of unity. -/
theorem conj_mem_adjoin (hN : 0 < N) (hζ : ζ ^ N = 1) {x : ℂ} (hx : x ∈ ℚ⟮ζ⟯) :
    conj x ∈ ℚ⟮ζ⟯ := by
  have h : ℚ⟮ζ⟯.map (starRingEnd ℂ).toRatAlgHom ≤ ℚ⟮ζ⟯ := by
    rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
    change conj ζ ∈ ℚ⟮ζ⟯
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ hN.ne')]
    exact inv_mem (mem_adjoin_simple_self ℚ ζ)
  exact h ⟨x, hx, rfl⟩

/-- **Cyclotomic integrality and Galois action from the Euclidean descent.**  Let `ζ` be a
primitive `N`-th root of unity in `ℂ`, and let `ν m l X` be complex numbers indexed by a natural
number `m`, an integer `l` and an element `X` of a finite set with a surjection `star` onto
itself, such that

* `∑ Y, s X Y * ν m (-l) Y = d * ν l m (star X)` for all natural numbers `m` and `l`, where the
  matrix `s` and the number `d ≠ 0` have their entries in `ℚ(ζ)`;
* for `m > 0` the `ν m l X` are the traces of the integer powers `E ^ l` of an invertible
  endomorphism `E` of a finite-dimensional space with `E ^ m = (θ X)⁻¹`, where `θ X ^ N = 1`;
* `ν 0 0 X` lies in `ℚ(ζ)`, every `ν 0 l X` is an algebraic integer, and the complex conjugate
  of `ν 0 l X` is `ν 0 (-l) X`.

Then every `ν m l X` lies in `ℤ[ζ]`, and an automorphism of `ℚ(ζ)` that raises `ζ` to a power
`a` prime to `N` sends `ν m l X` to `ν m (a * l) X` whenever `a` is also prime to `m`. -/
theorem mem_adjoin_and_galois_of_descent.{v} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N)
    {s : Matrix I I ℂ} {d : ℂ} {θ : I → ℂ} {ν : ℕ → ℤ → I → ℂ} {star : I → I}
    (hstar : Function.Surjective star)
    (hs : ∀ X Y, s X Y ∈ ℚ⟮ζ⟯) (hd : d ≠ 0) (hdK : d ∈ ℚ⟮ζ⟯) (hθ : ∀ X, θ X ^ N = 1)
    (hS : ∀ (m l : ℕ) (X : I), ∑ Y, s X Y * ν m (-(l : ℤ)) Y = d * ν l m (star X))
    (hE : ∀ m : ℕ, 0 < m → ∀ X : I, ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module ℂ W)
      (_ : Module.Finite ℂ W) (E E' : Module.End ℂ W), E * E' = 1 ∧
        E ^ m = (θ X)⁻¹ • (1 : Module.End ℂ W) ∧
        ∀ l : ℕ, ν m l X = LinearMap.trace ℂ W (E ^ l) ∧
          ν m (-(l : ℤ)) X = LinearMap.trace ℂ W (E' ^ l))
    (h00 : ∀ X, ν 0 0 X ∈ ℚ⟮ζ⟯) (h0 : ∀ (l : ℤ) (X : I), IsIntegral ℤ (ν 0 l X))
    (hconj : ∀ (l : ℤ) (X : I), conj (ν 0 l X) = ν 0 (-l) X) :
    (∀ (m : ℕ) (l : ℤ) (X : I), ν m l X ∈ Algebra.adjoin ℤ {ζ}) ∧
      ∀ (a : ℤ) (σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯), IsCoprime a (N : ℤ) →
        σ (AdjoinSimple.gen ℚ ζ) = AdjoinSimple.gen ℚ ζ ^ a →
        ∀ (m : ℕ) (l : ℤ) (X : I), IsCoprime a (m : ℤ) →
          ∃ x : ℚ⟮ζ⟯, (x : ℂ) = ν m l X ∧ ((σ x : ℚ⟮ζ⟯) : ℂ) = ν m (a * l) X := by
  have hθ0 : ∀ X, θ X ≠ 0 := by
    intro X h
    have h1 := hθ X
    rw [h, zero_pow hN.ne'] at h1
    exact zero_ne_one h1
  have hθK : ∀ X, θ X ∈ ℚ⟮ζ⟯ := by
    intro X
    have : NeZero N := ⟨hN.ne'⟩
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (hθ X)
    rw [← hi]
    exact pow_mem (mem_adjoin_simple_self ℚ ζ) i
  -- the traces as sums of powers of roots of unity
  have hχ : ∀ m : ℕ, 0 < m → ∀ X : I, ∃ (J : Finset ℂ) (f : ℂ → ℕ),
      (∀ μ ∈ J, μ ^ m = (θ X)⁻¹) ∧ ∀ l : ℤ, ν m l X = ∑ μ ∈ J, (f μ : ℂ) * μ ^ l := by
    intro m hm X
    obtain ⟨W, _, _, _, E, E', hEE', hEm, hν⟩ := hE m hm X
    obtain ⟨J, f, hJ, htr⟩ := exists_finset_trace_pow hEE' hm (inv_ne_zero (hθ0 X)) hEm
    refine ⟨J, f, hJ, fun l => ?_⟩
    obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
    · rw [(hν n).1, (htr n).1]
    · rw [(hν n).2, (htr n).2]
  have hroot : ∀ m : ℕ, ∀ X : I, ∀ μ : ℂ, μ ^ m = (θ X)⁻¹ → μ ^ (m * N) = 1 := by
    intro m X μ hμ
    rw [pow_mul, hμ, inv_pow, hθ X, inv_one]
  -- membership in the cyclotomic field
  have hT : ∀ m : ℕ, 0 < m → ∀ (l : ℤ) (X : I), ν m (l + m) X = (θ X)⁻¹ * ν m l X := by
    intro m hm l X
    obtain ⟨J, f, hJ, hν⟩ := hχ m hm X
    rw [hν, hν, sum_zpow_add_eq_mul hm (inv_ne_zero (hθ0 X)) hJ]
  have hzero : ∀ (m : ℕ) (X : I), ν m 0 X ∈ ℚ⟮ζ⟯ := by
    intro m X
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact h00 X
    · obtain ⟨J, f, -, hν⟩ := hχ m hm X
      rw [hν]
      exact sum_mem fun μ _ => mul_mem (_root_.natCast_mem _ _) (by simp)
  have hpos : ∀ m : ℕ, 0 < m → ∀ (l : ℤ) (X : I), ν m l X ∈ ℚ⟮ζ⟯ :=
    mem_of_descent ℚ⟮ζ⟯.toSubfield hstar hs hd hdK hθ0 hθK hS hT hzero
  have hK : ∀ (m : ℕ) (l : ℤ) (X : I), ν m l X ∈ ℚ⟮ζ⟯ := by
    intro m l X
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hnat : ∀ n : ℕ, ν 0 n X ∈ ℚ⟮ζ⟯ :=
        fun n => mem_of_descent_zero ℚ⟮ζ⟯.toSubfield hstar hs hd hdK hS hzero n X
      obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
      · exact hnat n
      · have h := conj_mem_adjoin hN hζ.pow_eq_one (hnat n)
        rwa [hconj] at h
    · exact hpos m hm l X
  refine ⟨fun m l X => mem_adjoin_int_of_isIntegral hN hζ (hK m l X) ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact h0 l X
    · obtain ⟨J, f, hJ, hν⟩ := hχ m hm X
      rw [hν]
      exact isIntegral_sum_zpow (Nat.mul_pos hm hN) (fun μ hμ => hroot m X μ (hJ μ hμ)) l
  · intro a σ haN hσ m l X ham
    refine ⟨⟨ν m l X, hK m l X⟩, rfl, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨p, hp⟩ := exists_aeval_gen_eq hN hζ.pow_eq_one (⟨ν 0 l X, hK 0 l X⟩ : ℚ⟮ζ⟯)
      have hp' : aeval ζ p = ν 0 l X := by
        have h := aeval_algHom_apply ℚ⟮ζ⟯.val (AdjoinSimple.gen ℚ ζ) p
        rw [hp] at h
        simpa using h
      rw [← hp, coe_algEquiv_aeval_gen hσ]
      rw [Nat.cast_zero, isCoprime_zero_right, Int.isUnit_iff] at ham
      rcases ham with rfl | rfl
      · rw [zpow_one, one_mul, hp']
      · have h := aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom ζ p
        have e : (starRingEnd ℂ).toRatAlgHom ζ = ζ ^ (-1 : ℤ) := by
          rw [zpow_neg_one, Complex.inv_eq_conj
            (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN.ne')]
          rfl
        rw [e, hp'] at h
        rw [h, neg_one_mul, ← hconj]
        rfl
    · obtain ⟨J, f, hJ, hν⟩ := hχ m hm X
      have hM : 0 < m * N := Nat.mul_pos hm hN
      have hcop : IsCoprime a ((m * N : ℕ) : ℤ) := by
        rw [Nat.cast_mul]
        exact ham.mul_right haN
      rw [hν (a * l)]
      exact coe_algEquiv_eq_sum_zpow hN hζ hσ hM (Dvd.intro_left m rfl) hcop
        (Complex.isPrimitiveRoot_exp (m * N) hM.ne') (fun μ hμ => hroot m X μ (hJ μ hμ)) l
        (hν l)

/-- The Galois statement of `mem_adjoin_and_galois_of_descent` passes to combinations with
natural coefficients: if each `u X` is an element of a subfield `K` of `ℂ` that the automorphism
`σ` sends to `v X`, then `∑ X, c X * u X` is an element of `K` that `σ` sends to
`∑ X, c X * v X`. -/
theorem exists_coe_eq_sum_natCast_mul {K : IntermediateField ℚ ℂ} (σ : K ≃ₐ[ℚ] K) (c : I → ℕ)
    {u v : I → ℂ} (h : ∀ X, ∃ x : K, (x : ℂ) = u X ∧ ((σ x : K) : ℂ) = v X) :
    ∃ x : K, (x : ℂ) = ∑ X, (c X : ℂ) * u X ∧ ((σ x : K) : ℂ) = ∑ X, (c X : ℂ) * v X := by
  choose x hx hσx using h
  refine ⟨∑ X, (c X : K) * x X, ?_, ?_⟩
  · simp [hx]
  · simp [hσx]

end Main

end FrobeniusSchur
