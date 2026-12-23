import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Extension
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Ideals of polynomials and points over an extension field

Let `Ω` be an extension field of `k`. An ideal of polynomials over `k` can be read off from the
ideal that it generates over `Ω`. If `k` is algebraically closed and the ideal is prime, then it
stays prime over `Ω`. The ideal of a point with coordinates in `k` generates the ideal of this point
over `Ω`. If `Ω` is algebraically closed and large enough, then every algebra over `k` without zero
divisors embeds in `Ω`.
-/

namespace Published3.CharacterVariety

open MvPolynomial TensorProduct

universe u v w

variable {k : Type u} {Ω : Type v} [Field k] [Field Ω] [Algebra k Ω]

/-- An ideal of polynomials over a field consists of the polynomials over this field in the ideal
that it generates over an extension field. -/
theorem comap_map_algebraMap {σ : Type*} (P : Ideal (MvPolynomial σ k)) :
    (P.map (MvPolynomial.map (algebraMap k Ω))).comap (MvPolynomial.map (algebraMap k Ω)) = P := by
  let := algebraMvPolynomial (R := k) (S := Ω) (σ := σ)
  have := (Algebra.IsPushout.out (R := k) (S := MvPolynomial σ k) (R' := Ω)
    (S' := MvPolynomial σ Ω)).free
  exact P.comap_map_eq_self_of_faithfullyFlat

/-- A prime ideal of polynomials over an algebraically closed field generates a prime ideal of
polynomials over every extension field. -/
theorem isPrime_map_of_isAlgClosed {σ : Type*} [IsAlgClosed k] (P : Ideal (MvPolynomial σ k))
    [P.IsPrime] : (P.map (MvPolynomial.map (algebraMap k Ω))).IsPrime := by
  have := CurveField.Descent.isDomain_tensorProduct k (FractionRing (MvPolynomial σ k ⧸ P)) Ω
  have hg : Function.Injective (Algebra.TensorProduct.map (AlgHom.id Ω Ω)
      (IsScalarTower.toAlgHom k (MvPolynomial σ k ⧸ P) (FractionRing (MvPolynomial σ k ⧸ P)))) :=
    Module.Flat.lTensor_preserves_injective_linearMap (IsScalarTower.toAlgHom k _ _).toLinearMap
      (IsFractionRing.injective _ _)
  have := hg.isDomain (Algebra.TensorProduct.map (AlgHom.id Ω Ω) (IsScalarTower.toAlgHom k
    (MvPolynomial σ k ⧸ P) (FractionRing (MvPolynomial σ k ⧸ P)))).toRingHom
  have h : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k Ω) (Ideal.Quotient.mkₐ k P)) =
      P.map (Algebra.TensorProduct.includeRight : MvPolynomial σ k →ₐ[k] Ω ⊗[k] _) := by
    rw [Algebra.TensorProduct.lTensor_ker _ (Ideal.Quotient.mkₐ_surjective k P)]
    exact congrArg _ (Ideal.mk_ker (I := P))
  have : (P.map (Algebra.TensorProduct.includeRight :
      MvPolynomial σ k →ₐ[k] Ω ⊗[k] _)).IsPrime := h ▸ RingHom.ker_isPrime _
  have h2 := Ideal.map_isPrime_of_equiv (algebraTensorAlgEquiv k Ω (σ := σ))
    (I := P.map (Algebra.TensorProduct.includeRight : MvPolynomial σ k →ₐ[k] Ω ⊗[k] _))
  have h3 : (MvPolynomial.map (algebraMap k Ω) : MvPolynomial σ k →+* _) =
      (algebraTensorAlgEquiv k Ω (σ := σ)).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight : MvPolynomial σ k →ₐ[k] Ω ⊗[k] _).toRingHom := by
    ext <;> simp
  rw [h3, ← Ideal.map_map]
  exact h2

/-- A polynomial differs from its value at a point `a` by an element of each ideal that contains all
`X i - a i`. -/
theorem sub_C_eval_mem {R σ : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)} {a : σ → R}
    (h : ∀ i, X i - C (a i) ∈ I) (f : MvPolynomial σ R) : f - C (eval a f) ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    rw [map_add, C_add, add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    have h1 : p * X i - C (eval a (p * X i)) =
        X i * (p - C (eval a p)) + C (eval a p) * (X i - C (a i)) := by
      rw [map_mul, eval_X, C_mul]
      ring
    exact h1 ▸ I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ (h i))

/-- The polynomials over `k` that vanish at a point with coordinates in `k` generate, over an
extension field, the ideal of all polynomials that vanish at this point. -/
theorem map_ker_eval {σ : Type*} (a : σ → k) :
    (RingHom.ker (eval a)).map (MvPolynomial.map (algebraMap k Ω)) =
      RingHom.ker (eval fun i => algebraMap k Ω (a i)) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun f hf => ?_) fun f hf => ?_
  · rw [Ideal.mem_comap, RingHom.mem_ker, eval_map, ← aeval_def]
    exact (aeval_algebraMap_apply Ω a f).trans
      ((congrArg (algebraMap k Ω) (RingHom.mem_ker.1 hf)).trans (map_zero _))
  · have h2 := sub_C_eval_mem (I := (RingHom.ker (eval a)).map
      (MvPolynomial.map (algebraMap k Ω))) (a := fun i => algebraMap k Ω (a i)) (fun i => ?_) f
    · rwa [RingHom.mem_ker.1 hf, C_0, sub_zero] at h2
    · have h3 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k Ω))
        (show X i - C (a i) ∈ RingHom.ker (eval a) by simp)
      rwa [map_sub, map_X, map_C] at h3

/-- An algebra without zero divisors over a field embeds in every algebraically closed extension
field of at least the same transcendence degree. -/
theorem exists_algHom_injective {A : Type w} [CommRing A] [IsDomain A] [Algebra k A] [IsAlgClosed Ω]
    (h : Cardinal.lift.{v} (Algebra.trdeg k A) ≤ Cardinal.lift.{w} (Algebra.trdeg k Ω)) :
    ∃ φ : A →ₐ[k] Ω, Function.Injective φ := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k A
  obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' k Ω
  rw [← hx.cardinalMk_eq_trdeg, ← hy.cardinalMk_eq_trdeg, Cardinal.lift_mk_le'] at h
  obtain ⟨e⟩ := h
  let f : Algebra.adjoin k (Set.range x) →ₐ[k] Ω :=
    (aeval (y ∘ e)).comp hx.1.aevalEquiv.symm.toAlgHom
  have hf : Function.Injective f :=
    (show Function.Injective (aeval (R := k) (y ∘ e)) from hy.1.comp e e.injective).comp
      hx.1.aevalEquiv.symm.injective
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k (Algebra.adjoin k (Set.range x)) Ω :=
    .of_algebraMap_eq' f.comp_algebraMap.symm
  have : FaithfulSMul (Algebra.adjoin k (Set.range x)) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hf
  have := hx.isAlgebraic
  let φ : A →ₐ[Algebra.adjoin k (Set.range x)] Ω := IsAlgClosed.lift
  refine ⟨φ.restrictScalars k, (injective_iff_map_eq_zero φ).2 fun a ha => ?_⟩
  by_contra h0
  obtain ⟨r, hr, hra⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range x))
    a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h0)
  have h1 := map_dvd φ hra
  rw [ha, zero_dvd_iff, φ.commutes] at h1
  exact hr (hf (h1.trans f.map_zero.symm))

end Published3.CharacterVariety
