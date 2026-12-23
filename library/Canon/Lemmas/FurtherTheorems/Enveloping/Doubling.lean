/-
The powers of the elements of a Lie algebra as eigenvectors.
-/
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Lie.EnvelopingPowerSpan
import Canon.Lemmas.FurtherTheorems.Enveloping.PBW
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The powers of the elements of a Lie algebra as eigenvectors

In characteristic zero the powers `x ^ n` of the elements of a Lie algebra span its enveloping
algebra, and the comultiplication followed by the multiplication sends `x ^ n` to `2 ^ n x ^ n`.
There is a projection onto the Lie algebra that kills the powers with `n ≠ 1`.  An endomorphism for
which eigenvectors with nonzero eigenvalues span is bijective.

## Main results

* `FurtherTheorems.Enveloping.exists_projection`: the projection onto the Lie algebra.
* `FurtherTheorems.Enveloping.mul_comul_ι_pow`: the values `2 ^ n x ^ n`.
* `FurtherTheorems.Enveloping.bijective_of_eigenvectors`.
-/

open scoped TensorProduct

namespace FurtherTheorems.Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra (ι)

/-- There is a linear projection of the enveloping algebra onto the Lie algebra that kills the
powers `x ^ n` with `n ≠ 1`. -/
theorem exists_projection (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [Algebra ℚ R] :
    ∃ p : UniversalEnvelopingAlgebra R L →ₗ[R] L,
      ∀ (n : ℕ) (x : L), p (ι R x ^ n) = if n = 1 then x else 0 := by
  let q : ∀ n, Form R L L n
    | 1 => MultilinearMap.ofSubsingleton R L L (0 : Fin 1) LinearMap.id
    | _ => 0
  have hq : ∀ (n : ℕ) (x : L), q n (fun _ => x) = if n = 1 then x else 0
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  obtain ⟨φ, hφ, hφ'⟩ := exists_forms q fun n τ => by
    match n with
    | 0 => rfl
    | 1 =>
      have : Subsingleton (Fin 1) := inferInstance
      rw [Subsingleton.elim τ 1]
      rfl
    | n + 2 => rfl
  refine ⟨evalEnveloping ⟨φ, hφ⟩, fun n x => ?_⟩
  have h1 : ι R x ^ n = (List.ofFn fun _ : Fin n => ι R x).prod := by
    rw [List.ofFn_const, List.prod_replicate]
  have h2 : mean (φ n) (fun _ => x) = φ n fun _ => x := by
    simp only [mean, _root_.smul_apply, _root_.sum_apply, MultilinearMap.domDomCongr_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), map_one, one_smul]
  rw [h1, evalEnveloping_prod, ← h2, hφ', hq]

/-- The comultiplication on a power of an element of the Lie algebra. -/
theorem comul_ι_pow (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (n : ℕ) (x : L) :
    UniversalEnvelopingAlgebra.hopfAlgebra.comul R L (ι R x ^ n) =
      ∑ m ∈ Finset.range (n + 1), n.choose m • ((ι R x ^ m) ⊗ₜ[R] (ι R x ^ (n - m))) := by
  have h : Commute (ι R x ⊗ₜ[R] (1 : UniversalEnvelopingAlgebra R L))
      ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R] ι R x) := by
    simp [Commute, SemiconjBy]
  rw [map_pow, UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι, h.add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul, nsmul_eq_mul,
    (Nat.cast_commute _ _).eq]

/-- The comultiplication followed by the multiplication sends `x ^ n` to `2 ^ n x ^ n`. -/
theorem mul_comul_ι_pow (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (n : ℕ) (x : L) :
    LinearMap.mul' R _ (UniversalEnvelopingAlgebra.hopfAlgebra.comul R L (ι R x ^ n)) =
      (2 : R) ^ n • ι R x ^ n := by
  rw [comul_ι_pow, map_sum, Finset.sum_congr rfl fun m hm => by
    rw [map_nsmul, LinearMap.mul'_apply, ← pow_add,
      Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))],
    ← Finset.sum_smul, Nat.sum_range_choose, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow,
    Nat.cast_ofNat]

/-- The counit on a power of an element of the Lie algebra. -/
theorem counit_ι_pow (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (n : ℕ) (x : L) :
    UniversalEnvelopingAlgebra.hopfAlgebra.counit R L (ι R x ^ n) = if n = 0 then 1 else 0 := by
  rw [map_pow, UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι]
  split_ifs with h
  · rw [h, pow_zero]
  · exact zero_pow h

/-- An endomorphism of a vector space for which eigenvectors with nonzero eigenvalues span is
bijective. -/
theorem bijective_of_eigenvectors {k M I : Type*} [Field k] [AddCommGroup M] [Module k M]
    (A : Module.End k M) {v : I → M} (h : Submodule.span k (Set.range v) = ⊤)
    (hv : ∀ i, ∃ c : k, c ≠ 0 ∧ A (v i) = c • v i) : Function.Bijective A := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← Module.End.eigenspace_zero, ← disjoint_top]
    refine (A.eigenspaces_iSupIndep 0).mono_right (h ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc, hc'⟩ := hv i
    exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc
      (Module.End.mem_eigenspace_iff.mpr hc'))
  · rw [← LinearMap.range_eq_top, ← top_le_iff, ← h, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc, hc'⟩ := hv i
    exact ⟨c⁻¹ • v i, by rw [map_smul, hc', smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

end FurtherTheorems.Enveloping
