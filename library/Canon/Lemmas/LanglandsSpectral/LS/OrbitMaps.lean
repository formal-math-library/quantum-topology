import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Dominant maps to affine space

A map of an integral variety in characteristic zero to affine space is dominant as soon as at one
point some vector fields have images spanning the tangent space. Two dominant maps from integral
varieties to affine space over an algebraically closed field have points with the same image. For
orbit maps this says that two orbits that are both infinitesimally open meet, hence coincide.

## Main results

* `LanglandsSpectral.injective_aeval_of_derivations`: the criterion of dominance.
* `LanglandsSpectral.exists_common_point`: the two points with the same image.
-/

open MvPolynomial TensorProduct

namespace LanglandsSpectral

variable {k : Type*} [Field k] {σ : Type*}

/-- A partial derivative has smaller degree, unless it is zero. -/
theorem totalDegree_pderiv_lt {i : σ} {f : MvPolynomial σ k} (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨s, hs, hsd⟩ := Finset.exists_mem_eq_sup (pderiv i f).support
    (support_nonempty.2 h) fun s => s.sum fun _ e => e
  rw [mem_support_iff, coeff_pderiv] at hs
  have hs' : s + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul hs)
  have := le_totalDegree hs'
  rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_single_index rfl] at this
  change (pderiv i f).support.sup (fun s => s.sum fun _ e => e) < f.totalDegree
  rw [hsd]
  omega

/-- A polynomial all of whose partial derivatives vanish is constant. -/
theorem eq_C_of_forall_pderiv_eq_zero [CharZero k] {f : MvPolynomial σ k}
    (h : ∀ i, pderiv i f = 0) : f = C (coeff 0 f) := by
  classical
  ext s
  rw [coeff_C]
  split_ifs with hs
  · rw [← hs]
  · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra! hcon
      exact hs (Finsupp.ext fun i => by simp [hcon i])
    have := coeff_pderiv (i := i) f (s - Finsupp.single i 1)
    rw [h i, coeff_zero, Finsupp.sub_add_single_one_cancel hi] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (Nat.cast_add_one_ne_zero _)

/-- The chain rule for a derivation of the target. -/
theorem derivation_aeval_eq_sum {A : Type*} [CommRing A] [Algebra k A] [Fintype σ]
    (δ : Derivation k A A) (a : σ → A) (f : MvPolynomial σ k) :
    δ (aeval a f) = ∑ i, aeval a (pderiv i f) * δ (a i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, map_add,
      pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite (aeval a),
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ j, if_pos (Finset.mem_univ j)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm)

/-- **Dominance from one tangent space.** A map from the spectrum of a domain to affine space is
dominant if at one point derivations of the domain have images spanning the tangent space. -/
theorem injective_aeval_of_derivations [CharZero k] [Fintype σ] [DecidableEq σ] {A : Type*}
    [CommRing A]
    [IsDomain A] [Algebra k A] (a : σ → A) (δ : σ → Derivation k A A) (ε : A →ₐ[k] k)
    (h : IsUnit (Matrix.det (Matrix.of fun i j => ε (δ j (a i))) (R := k))) :
    Function.Injective (aeval a : MvPolynomial σ k →ₐ[k] A) := by
  let M : Matrix σ σ A := Matrix.of fun i j => δ j (a i)
  have hM : M.det ≠ 0 := fun h0 => by
    have := congrArg ε h0
    rw [map_zero, AlgHom.map_det] at this
    exact h.ne_zero this
  rw [injective_iff_map_eq_zero]
  intro f
  induction hd : f.totalDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    intro hf
    have hpd : ∀ i, aeval a (pderiv i f) = 0 := by
      have hv : Matrix.vecMul (fun i => aeval a (pderiv i f)) M = 0 := funext fun j => by
        have := derivation_aeval_eq_sum (δ j) a f
        rw [hf, map_zero] at this
        exact this.symm
      by_contra hne
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      exact hM (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, fun h0 => hi (congrFun h0 i), hv⟩)
    have hzero : ∀ i, pderiv i f = 0 := fun i => by
      by_contra hne
      exact hne (ih _ (hd ▸ totalDegree_pderiv_lt hne) _ rfl (hpd i))
    rw [eq_C_of_forall_pderiv_eq_zero hzero] at hf ⊢
    rw [aeval_C, map_eq_zero_iff _ (algebraMap k A).injective] at hf
    rw [hf, map_zero]

universe v

/-- **Two dominant maps meet.** Two maps from integral affine varieties to affine space that are
dominant have points with the same image, the ground field being algebraically closed. -/
theorem exists_common_point [IsAlgClosed k] {A A' : Type v} [CommRing A] [IsDomain A]
    [CommRing A'] [IsDomain A'] [Algebra k A] [Algebra k A'] [Algebra.FiniteType k A]
    [Algebra.FiniteType k A'] {a : σ → A} {a' : σ → A'}
    (ha : Function.Injective (aeval a : MvPolynomial σ k →ₐ[k] A))
    (ha' : Function.Injective (aeval a' : MvPolynomial σ k →ₐ[k] A')) :
    ∃ (g : A →ₐ[k] k) (g' : A' →ₐ[k] k), ∀ i, g (a i) = g' (a' i) := by
  let P := MvPolynomial σ k
  let : Algebra P A := (aeval a : P →ₐ[k] A).toRingHom.toAlgebra
  let : Algebra P A' := (aeval a' : P →ₐ[k] A').toRingHom.toAlgebra
  have : IsScalarTower k P A :=
    IsScalarTower.of_algebraMap_eq' (aeval a : P →ₐ[k] A).comp_algebraMap.symm
  have : IsScalarTower k P A' :=
    IsScalarTower.of_algebraMap_eq' (aeval a' : P →ₐ[k] A').comp_algebraMap.symm
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 ha
  have : FaithfulSMul P A' := (faithfulSMul_iff_algebraMap_injective P A').2 ha'
  -- the product over affine space is not empty, as its generic fibre is not
  let K := FractionRing P
  let L := FractionRing A
  let L' := FractionRing A'
  have : FaithfulSMul P L := FaithfulSMul.trans P A L
  have : FaithfulSMul P L' := FaithfulSMul.trans P A' L'
  let : Algebra K L := FractionRing.liftAlgebra P L
  let : Algebra K L' := FractionRing.liftAlgebra P L'
  have : Nontrivial (L ⊗[K] L') :=
    ((Module.Free.chooseBasis K L).tensorProduct (Module.Free.chooseBasis K L')).repr.toEquiv
      |>.nontrivial
  let l : A →ₐ[P] L ⊗[K] L' :=
    ((Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] L').restrictScalars P).comp
      (IsScalarTower.toAlgHom P A L)
  let r : A' →ₐ[P] L ⊗[K] L' :=
    ((Algebra.TensorProduct.includeRight : L' →ₐ[K] L ⊗[K] L').restrictScalars P).comp
      (IsScalarTower.toAlgHom P A' L')
  have : Nontrivial (A ⊗[P] A') :=
    RingHom.domain_nontrivial (Algebra.TensorProduct.lift l r fun _ _ => Commute.all _ _).toRingHom
  have : Algebra.FiniteType P A' := Algebra.FiniteType.of_restrictScalars_finiteType k P A'
  have : Algebra.FiniteType A (A ⊗[P] A') := Algebra.FiniteType.baseChange A
  have : Algebra.FiniteType k (A ⊗[P] A') := Algebra.FiniteType.trans (S := A) inferInstance this
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (A ⊗[P] A')
  obtain ⟨χ⟩ : Nonempty ((A ⊗[P] A') →ₐ[k] k) := by
    let := Ideal.Quotient.field m
    have : Module.Finite k ((A ⊗[P] A') ⧸ m) :=
      finite_of_finite_type_of_isJacobsonRing k _
    have := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := (A ⊗[P] A') ⧸ m)
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k _) this).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ k m)⟩
  refine ⟨χ.comp Algebra.TensorProduct.includeLeft,
    χ.comp ((Algebra.TensorProduct.includeRight : A' →ₐ[P] A ⊗[P] A').restrictScalars k),
    fun i => ?_⟩
  change χ (a i ⊗ₜ[P] 1) = χ (1 ⊗ₜ[P] a' i)
  have h₁ : algebraMap P A (X i) = a i := aeval_X a i
  have h₂ : algebraMap P A' (X i) = a' i := aeval_X a' i
  rw [← h₁, ← h₂, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

end LanglandsSpectral
