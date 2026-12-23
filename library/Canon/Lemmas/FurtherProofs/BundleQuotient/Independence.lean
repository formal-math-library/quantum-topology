/-
Algebraic independence, derivations and common points of algebras of finite type.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Algebraic independence and derivations

In characteristic zero elements of a domain are algebraically independent if and only if some
derivations have an invertible matrix of values at them.

## Main results

* `BundleQuotient.algebraicIndependent_of_det_ne_zero`: the Jacobian criterion.
* `BundleQuotient.exists_derivation_apply_eq`: derivations with prescribed values.
* `BundleQuotient.algebraicIndependent_option_elim`: the transcendence degree drops under a map with
  a kernel.
* `BundleQuotient.exists_algHom_comp_eq`: two dominant maps have a common value.
-/

open KaehlerDifferential TensorProduct

namespace BundleQuotient

variable {k : Type*} [Field k] {ι : Type*}

/-- The chain rule for the value of a polynomial. -/
theorem derivation_aeval [Fintype ι] {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M] (D : Derivation k A M) (a : ι → A)
    (p : MvPolynomial ι k) :
    D (MvPolynomial.aeval a p) = ∑ i, MvPolynomial.aeval a (MvPolynomial.pderiv i p) • D (a i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add,
      MvPolynomial.pderiv_X, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    congr 1
    rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]

section CharZero

variable [CharZero k]

/-- A set of polynomials without nonzero constants that is stable under partial derivatives has no
nonzero polynomial. -/
theorem eq_zero_of_forall_pderiv_mem {S : Set (MvPolynomial ι k)}
    (hC : ∀ c : k, MvPolynomial.C c ∈ S → c = 0) (hS : ∀ p ∈ S, ∀ i, MvPolynomial.pderiv i p ∈ S)
    {p : MvPolynomial ι k} (hp : p ∈ S) : p = 0 := by
  classical
  have key (n : ℕ) : ∀ m : ι →₀ ℕ, m.degree = n → ∀ p ∈ S, (∀ m', m < m' → p.coeff m' = 0) →
      p.coeff m = 0 := by
    induction n with
    | zero =>
      intro m hm p hp h
      obtain rfl := (Finsupp.degree_eq_zero_iff m).1 hm
      refine hC _ ?_
      convert hp
      ext m
      by_cases hm : m = 0
      · simp [hm]
      · rw [h m (pos_iff_ne_zero.2 hm), MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    | succ n ih =>
      intro m hm p hp h
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra! h0
        simp [show m = 0 from Finsupp.ext h0] at hm
      have hle : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
      have h1 := ih (m - Finsupp.single i 1) (by
        have := congrArg Finsupp.degree hle
        rw [map_add, hm, Finsupp.degree_single] at this
        omega) _ (hS p hp i) fun m' hm' ↦ by
          rw [MvPolynomial.coeff_pderiv, h _ (hle ▸ add_lt_add_left hm' _), zero_mul]
      rw [MvPolynomial.coeff_pderiv, hle] at h1
      exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_add_one_ne_zero _)
  by_contra hne
  obtain ⟨m, hm⟩ := p.support.exists_maximal (MvPolynomial.support_nonempty.2 hne)
  refine MvPolynomial.mem_support_iff.1 hm.prop (key _ m rfl p hp fun m' hm' ↦ ?_)
  by_contra h0
  exact hm.not_gt (MvPolynomial.mem_support_iff.2 h0) hm'

/-- Elements with an invertible Jacobian are algebraically independent. -/
theorem algebraicIndependent_of_det_ne_zero [Fintype ι] [DecidableEq ι] {A A' : Type*} [CommRing A]
    [Algebra k A] [CommRing A'] [IsDomain A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
    [FaithfulSMul A A'] {D : ι → Derivation k A A'} {a : ι → A}
    (h : (Matrix.of fun i j ↦ D i (a j)).det ≠ 0) : AlgebraicIndependent k a := by
  have hi := FaithfulSMul.algebraMap_injective A A'
  refine algebraicIndependent_iff.2 fun p hp ↦
    eq_zero_of_forall_pderiv_mem (S := {p | MvPolynomial.aeval a p = 0})
      (fun c hc ↦ (algebraMap k A').injective ?_) (fun p hp i ↦ hi ?_) hp
  · rw [map_zero, IsScalarTower.algebraMap_apply k A A', ← MvPolynomial.aeval_C a c]
    exact (congrArg _ hc).trans (map_zero _)
  · rw [map_zero]
    refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero h (v := fun i ↦
      algebraMap A A' (MvPolynomial.aeval a (MvPolynomial.pderiv i p))) (funext fun j ↦ ?_)) i
    have h1 := derivation_aeval (D j) a p
    rw [show MvPolynomial.aeval a p = 0 from hp, map_zero] at h1
    rw [Pi.zero_apply, h1]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_comm _ _).trans (Algebra.smul_def _ _).symm

/-- Derivations with prescribed values at algebraically independent elements. -/
theorem exists_derivation_apply_eq {L : Type*} [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    {a : ι → L} (ha : AlgebraicIndependent k a) (v : ι → L) :
    ∃ D : Derivation k L L, ∀ i, D (a i) = v i := by
  let R := MvPolynomial ι k
  let _ : Algebra R L := (MvPolynomial.aeval a : R →ₐ[k] L).toRingHom.toAlgebra
  have : IsScalarTower k R L := .of_algebraMap_eq fun c ↦ ((MvPolynomial.aeval a).commutes c).symm
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 ha
  let F := FractionRing R
  let _ : Algebra F L := FractionRing.liftAlgebra R L
  have : IsScalarTower k F L := .to₁₃₄ k R F L
  have : Algebra.EssFiniteType F L := .of_comp k F L
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.FormallySmooth R F := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth R L := .comp R F L
  have hinj : Function.Injective (mapBaseChange k R L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k R L x).mp hx
    rw [Subsingleton.elim x 0, map_zero]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hinj)
  let φ : L ⊗[R] Ω[R⁄k] →ₗ[L] L :=
    (MvPolynomial.mkDerivation k v).liftKaehlerDifferential.liftBaseChange L
  refine ⟨(φ ∘ₗ g).compDer (D k L), fun i ↦ ?_⟩
  have h : D k L (a i) = mapBaseChange k R L (1 ⊗ₜ D k R (MvPolynomial.X i)) := by
    rw [mapBaseChange_tmul, one_smul, map_D]
    exact congrArg _ (MvPolynomial.aeval_X a i).symm
  change φ (g (D k L (a i))) = _
  rw [h]
  refine (congrArg φ (LinearMap.congr_fun hg _)).trans ?_
  refine (LinearMap.liftBaseChange_tmul ..).trans ?_
  rw [one_smul, Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.mkDerivation_X]

end CharZero

section Kernel

variable {B A A' : Type*} [CommRing B] [Algebra k B] [CommRing A] [IsDomain A] [Algebra k A]
  [CommRing A'] [Algebra k A'] {θ : B →ₐ[k] A} {θ' : B →ₐ[k] A'}

/-- Let the map `θ'` vanish on the kernel of `θ`.  Elements with algebraically independent images
under `θ'` and an element that only `θ'` kills have algebraically independent images under `θ`. -/
theorem algebraicIndependent_option_elim (hle : ∀ b, θ b = 0 → θ' b = 0) {b : ι → B}
    (hb : AlgebraicIndependent k fun i ↦ θ' (b i)) {c : B} (hc : θ c ≠ 0) (hc' : θ' c = 0) :
    AlgebraicIndependent k fun o : Option ι ↦ θ (o.elim c b) := by
  let E : Polynomial (MvPolynomial ι k) →ₐ[k] B := Polynomial.aevalTower (MvPolynomial.aeval b) c
  have key (p) : θ (E p) = 0 → p = 0 := by
    induction p using Polynomial.recOnHorner with
    | M0 => exact fun _ ↦ rfl
    | MC p a hp ha _ =>
      intro h
      obtain ⟨p, rfl⟩ := Polynomial.X_dvd_iff.2 hp
      refine absurd (hb.eq_zero_of_aeval_eq_zero a ?_) ha
      have := hle _ h
      simpa [E, hc', MvPolynomial.comp_aeval_apply] using this
    | MX p hp ih =>
      intro h
      rw [map_mul, map_mul] at h
      rw [ih ((mul_eq_zero.1 h).resolve_right (by simpa [E] using hc)), zero_mul]
  refine (algebraicIndependent_iff).2 fun p hp ↦ ?_
  have : MvPolynomial.aeval (fun o : Option ι ↦ θ (o.elim c b)) =
      (θ.comp E).comp (MvPolynomial.optionEquivLeft k ι).toAlgHom := by
    ext o
    cases o <;> simp [E]
  rw [this] at hp
  simpa using key _ hp

/-- Two maps from one algebra to domains of finite type with the same kernel agree at suitable
points. -/
theorem exists_algHom_comp_eq [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A']
    [Algebra.FiniteType k A'] (h : RingHom.ker θ = RingHom.ker θ') :
    ∃ (g : A →ₐ[k] k) (g' : A' →ₐ[k] k), g.comp θ = g'.comp θ' := by
  let C := B ⧸ RingHom.ker θ
  let φ : C →ₐ[k] A := Ideal.Quotient.liftₐ _ θ fun _ ↦ id
  let φ' : C →ₐ[k] A' := Ideal.Quotient.liftₐ _ θ' fun b hb ↦ by rwa [h] at hb
  let _ : Algebra C A := φ.toRingHom.toAlgebra
  let _ : Algebra C A' := φ'.toRingHom.toAlgebra
  have : IsScalarTower k C A := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : IsScalarTower k C A' := .of_algebraMap_eq fun c ↦ (φ'.commutes c).symm
  have : Nontrivial (A ⊗[C] A') := by
    refine Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain C A A' ?_ ?_
    · exact RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
    · exact RingHom.lift_injective_of_ker_le_ideal _ _ h.ge
  have : Algebra.FiniteType C A' := .of_restrictScalars_finiteType k C A'
  have : Algebra.FiniteType k (A ⊗[C] A') := .trans (S := A) ‹_› inferInstance
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (A ⊗[C] A')
  let _ : Field ((A ⊗[C] A') ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType k ((A ⊗[C] A') ⧸ M) :=
    .of_surjective (Ideal.Quotient.mkₐ k M) (Ideal.Quotient.mkₐ_surjective k M)
  have : Module.Finite k ((A ⊗[C] A') ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  let e : k ≃ₐ[k] ((A ⊗[C] A') ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ψ : A ⊗[C] A' →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M)
  refine ⟨ψ.comp (Algebra.TensorProduct.includeLeft (R := C) (S := k)),
    ψ.comp ((Algebra.TensorProduct.includeRight (R := C)).restrictScalars k),
    AlgHom.ext fun b ↦ congrArg ψ ?_⟩
  exact (Algebra.TensorProduct.algebraMap_apply (R := C) (Ideal.Quotient.mk _ b)).symm.trans
    (Algebra.TensorProduct.algebraMap_apply' _)

end Kernel

end BundleQuotient
