/-
Finiteness for the local rings of a function field of one variable over any field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Finiteness
import Canon.Lemmas.Links3.FunctionField.Order
import Canon.Published3.FunctionField.LocalRing

/-!
# Finiteness for the local rings of a function field

Let `K` be a function field of one variable over any field `k`.  The functions without poles form a
finite extension of `k`.  For a transcendental element `t`, the functions whose poles are poles of
`t` and the functions that are regular at the poles of `t` span `K` up to finite dimension.

## Main results

* `Published3.FunctionField.isCurveField`: a function field is a curve field.
* `Published3.FunctionField.finite_poles`: an element has finitely many poles.
* `Published3.FunctionField.finiteDimensional_globalSections_localRing`: the space of the functions
  without poles.
* `Published3.FunctionField.cofg_iInf_localRing_sup`: the functions at the poles of `t` and the
  functions elsewhere.
-/

open AlgebraicSet CurveField IntermediateField Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Published3.FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A curve field is a function field of one variable. -/
theorem isFunctionField [IsCurveField k K] : IsFunctionField k K :=
  isFunctionField_iff_trdeg.2 ⟨inferInstance, IsCurveField.trdeg_eq_one⟩

variable [IsFunctionField k K]

/-- A function field of one variable is a curve field. -/
instance isCurveField : IsCurveField k K :=
  { (isFunctionField_iff_trdeg.1 ‹IsFunctionField k K›).1 with
    trdeg_eq_one := (isFunctionField_iff_trdeg.1 ‹IsFunctionField k K›).2 }

/-- An element has finitely many poles. -/
theorem finite_poles (f : K) : {x : Place k K | f ∉ x.ring}.Finite :=
  (finite_support_ord f).subset fun x hx h => hx (x.ord_nonneg_iff.1 (Eq.ge h))

/-- The functions without poles form a space of finite dimension over the constants. -/
theorem finiteDimensional_globalSections_localRing :
    FiniteDimensional k (globalSections (localRing : Place k K → Submodule k K)) := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x, hx⟩ := exists_notMem_ring (k := k) ht
  have hx' := (x.ring.mem_or_inv_mem t).resolve_left hx
  have ht0 : t ≠ 0 := fun h => hx (h ▸ zero_mem _)
  have := finiteDimensional_localRing_quotient x (inv_ne_zero ht0) hx'
  set N := ((localRing x).map (LinearMap.mulLeft k t⁻¹)).submoduleOf (localRing x)
  refine Module.Finite.of_injective (N.mkQ ∘ₗ Submodule.inclusion (iInf_le localRing x))
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun ⟨f, hf⟩ hfx => Subtype.ext ?_))
  refine by_contra fun hf0 : f ≠ 0 => hx ?_
  obtain ⟨a, ha, rfl : t⁻¹ * a = f⟩ := (Submodule.Quotient.mk_eq_zero _).1 hfx
  -- an element without poles is algebraic, and so is its inverse
  have halg : IsAlgebraic k (t⁻¹ * a) := by_contra fun h => by
    obtain ⟨y, hy⟩ := exists_notMem_ring (k := k) h
    exact hy ((Submodule.mem_iInf _).1 hf y)
  have := mul_mem (S := ValuationSubring K) (mem_ring_of_isAlgebraic x halg.inv) ha
  rwa [mul_inv, inv_inv, inv_mul_cancel_right₀ (right_ne_zero_of_mul hf0)] at this

/-- Up to finite dimension, every element is the sum of one that is regular at the places where `t`
is finite and of one that is regular at the poles of `t`. -/
theorem cofg_iInf_localRing_sup {t : K} (ht : Transcendental k t) :
    ((⨅ (x : Place k K) (_ : t ∈ x.ring), localRing x) ⊔
      ⨅ (x : Place k K) (_ : t ∉ x.ring), localRing x).CoFG := by
  classical
  have := finiteDimensional_adjoin (k := k) ht
  obtain ⟨x₀, hx₀⟩ := exists_notMem_ring (k := k) ht
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (Algebra.adjoin k {t}) k⟮t⟯ K
  have hb' (i) (x : Place k K) (hx : t ∈ x.ring) : b i ∈ x.ring := by
    have hle : (Algebra.adjoin k {t}).toSubring ≤ x.ring.toSubring := fun z hz => by
      obtain ⟨p, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval k t).le hz
      exact aeval_mem_ring x hx p
    have hi : IsIntegral x.ring (b i) := RingHom.IsIntegralElem.of_comp
      (f := Subring.inclusion hle) (g := algebraMap x.ring K) (hb i)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    exact hy ▸ y.2
  have hfin : {x : Place k K | t ∉ x.ring}.Finite := finite_poles t
  obtain ⟨M, hM⟩ := ((hfin.toFinset ×ˢ Finset.univ).image
    fun p : Place k K × s => (ord p.1 (b p.2)).natAbs).exists_le
  refine (Submodule.fg_span (((Finset.range M) ×ˢ Finset.univ).image
    fun p : ℕ × s => t⁻¹ ^ p.1 * b p.2).finite_toSet).cofg_of_codisjoint
    (codisjoint_iff_le_sup.2 fun f _ => ?_)
  rw [← b.sum_repr f]
  refine sum_mem fun i _ => ?_
  obtain ⟨p, a, -, h⟩ := exists_expansion ht (ord_neg_of_notMem x₀ hx₀) M (b.repr f i).2
  set σ := ∑ j ∈ Finset.range M, algebraMap k K (a j) * t⁻¹ ^ j
  have hsplit : b.repr f i • b i = σ * b i + (aeval t p * b i +
      ((b.repr f i : K) - aeval t p - σ) * b i) := by
    rw [Algebra.smul_def, ← add_mul, ← add_mul]
    congr 1
    change (b.repr f i : K) = _
    ring
  rw [hsplit]
  refine Submodule.add_mem_sup ?_ (Submodule.add_mem_sup ?_ ?_)
  · rw [Finset.sum_mul]
    refine sum_mem fun j hj => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.2
      ⟨(j, i), Finset.mem_product.2 ⟨hj, Finset.mem_univ i⟩, rfl⟩))
  · simp only [Submodule.mem_iInf]
    exact fun x hx => mul_mem (S := ValuationSubring K) (aeval_mem_ring x hx p) (hb' i x hx)
  · simp only [Submodule.mem_iInf]
    intro x hx
    have hxt := ord_neg_of_notMem x hx
    have ht0 : t ≠ 0 := fun h => hx (h ▸ zero_mem _)
    have h1 : t⁻¹ ^ M * b i ∈ x.ring := by
      refine mem_ring_of_ord_nonneg x ?_
      rw [ord_mul x (pow_ne_zero _ (inv_ne_zero ht0)) (b.ne_zero i), ord_pow, ord_inv]
      have h2 : (ord x (b i)).natAbs ≤ M := hM _ (Finset.mem_image_of_mem _ (a := (x, i))
        (Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hx, Finset.mem_univ i⟩))
      have h3 : (M : ℤ) ≤ M * -ord x t := le_mul_of_one_le_right (by omega) (by omega)
      omega
    have h2 := mul_mem (S := ValuationSubring K) (h x hxt) h1
    rwa [mul_mul_mul_comm, inv_pow, mul_inv_cancel₀ (pow_ne_zero M ht0), one_mul] at h2

end Published3.FunctionField
