/-
Ultraproducts of functions on an affine curve whose divisors are divisible by an integer.
-/
import Canon.Lemmas.GeometricCanonicalBasis.PointOrder
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ultraproducts of divisor classes

Let `A` be a Dedekind domain that is étale over a line over an algebraically closed field `K`. The
base change of `A` to an ultrapower of `K` is again of this kind, and embeds in the ultrapower of
`A`. Its points are sequences of points of `A`, and orders at them can be computed point by point.

## Main results

* `GeometricCanonicalBasis.Ultrapower.isAlgClosed_germ`: an ultrapower of an algebraically closed
  field is algebraically closed.
* `GeometricCanonicalBasis.Ultrapower.exists_pow_eq_span_of_germ`: if the divisors of almost all
  members of a sequence of functions are divisible by `N`, so is the divisor of their ultraproduct.
* `GeometricCanonicalBasis.exists_ultraproduct_class`: infinitely many functions in a space of
  finite dimension whose divisors are divisible by `N` give one over a larger field.
-/

universe u

open Filter Polynomial TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Germs of functions with values in an algebra are an algebra. -/
local instance {ι : Type*} {φ : Ultrafilter ι} {K A : Type*} [Field K] [CommRing A] [Algebra K A] :
    Algebra K (Germ (φ : Filter ι) A) where
  algebraMap := (Germ.coeRingHom (φ : Filter ι)).comp (algebraMap K (ι → A))
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by
    induction x using Germ.inductionOn with
    | _ x => exact congrArg (Germ.ofFun (l := (φ : Filter ι))) (Algebra.smul_def c x)

namespace Ultrapower

variable {ι : Type*} {φ : Ultrafilter ι} {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Germs of functions with values in an algebra are an algebra over germs of scalars. -/
local instance : Algebra (Germ (φ : Filter ι) K) (Germ (φ : Filter ι) A) :=
  .ofModule (fun r x y => by
    induction r using Germ.inductionOn
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    simp only [← Germ.coe_smul', ← Germ.coe_mul, smul_mul_assoc]) fun r x y => by
    induction r using Germ.inductionOn
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    simp only [← Germ.coe_smul', ← Germ.coe_mul, mul_smul_comm]

local instance : IsScalarTower K (Germ (φ : Filter ι) K) (Germ (φ : Filter ι) A) :=
  ⟨fun c x y => by
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    simp only [← Germ.coe_smul', ← Germ.coe_smul, smul_assoc]⟩

/-- Every element of an ultrapower is the class of a sequence. -/
lemma exists_coe_eq {R : Type*} (z : Germ (φ : Filter ι) R) : ∃ y : ι → R, y = z :=
  Quotient.mk''_surjective z

/-- Two sequences with different classes in an ultrapower differ at almost every index. -/
lemma eventually_ne {R : Type*} {x y : ι → R} (h : (x : Germ (φ : Filter ι) R) ≠ y) :
    ∀ᶠ i in (φ : Filter ι), x i ≠ y i :=
  Ultrafilter.eventually_not.2 fun h' => h (Germ.coe_eq.2 h')

variable (φ) in
/-- An ultrapower of an algebraically closed field is algebraically closed. -/
theorem isAlgClosed_germ [IsAlgClosed K] : IsAlgClosed (Germ (φ : Filter ι) K) := by
  refine .of_exists_root _ fun p hp hirr => ?_
  let π : (ι → K) →+* Germ (φ : Filter ι) K := Germ.coeRingHom (φ : Filter ι)
  obtain ⟨q, hq, hdeg, hmon⟩ := lifts_and_natDegree_eq_and_monic (f := π)
    ((mem_lifts _).2 (map_surjective π exists_coe_eq p)) hp
  choose x hx using fun i => IsAlgClosed.exists_root (q.map (Pi.evalRingHom (fun _ => K) i))
    (degree_ne_of_natDegree_ne (by
      rw [hmon.natDegree_map, hdeg]
      exact hirr.natDegree_pos.ne'))
  have h : q.eval x = 0 := funext fun i => by
    rw [← Pi.evalRingHom_apply (fun _ => K) i (q.eval x), ← eval_map_apply]
    exact hx i
  exact ⟨π x, by rw [← hq, eval_map_apply, h, map_zero]⟩

variable (φ A) in
/-- An ultrapower of a domain is a domain. -/
theorem isDomain_germ [IsDomain A] : IsDomain (Germ (φ : Filter ι) A) :=
  have : NoZeroDivisors (Germ (φ : Filter ι) A) := ⟨fun {x y} h => by
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    exact (Ultrafilter.eventually_or.1 ((Germ.coe_eq.1 h).mono fun _ hi => mul_eq_zero.1 hi)).imp
      (fun h => Germ.coe_eq.2 h) fun h => Germ.coe_eq.2 h⟩
  NoZeroDivisors.to_isDomain _

variable (φ K A) in
/-- Passing to germs is a homomorphism of algebras. -/
abbrev germ : (ι → A) →ₐ[K] Germ (φ : Filter ι) A :=
  { Germ.coeRingHom (φ : Filter ι) with commutes' := fun _ => rfl }

/-- A homomorphism from an algebra of finite type to an ultrapower of a field is a sequence of
homomorphisms to the field. -/
theorem exists_algHom_germ [Algebra.FiniteType K A] (p : A →ₐ[K] Germ (φ : Filter ι) K) :
    ∃ ψ : ι → A →ₐ[K] K, ∀ a, p a = ((fun i => ψ i a : ι → K) : Germ (φ : Filter ι) K) := by
  obtain ⟨n, f, hf, s, hs⟩ := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType K A›
  choose x hx using fun j => exists_coe_eq (p (f (.X j)))
  let ev (i : ι) : MvPolynomial (Fin n) K →ₐ[K] K := MvPolynomial.aeval (x · i)
  have hev : p.comp f = (germ φ K K).comp (AlgHom.pi ev) := MvPolynomial.algHom_ext fun j => by
    refine (hx j).symm.trans (congrArg Germ.ofFun (funext fun i => ?_))
    exact (MvPolynomial.aeval_X (x · i) j).symm
  have h : ∀ᶠ i in (φ : Filter ι), RingHom.ker f.toRingHom ≤ RingHom.ker (ev i) := by
    simp only [← hs, Ideal.span_le]
    refine (Filter.eventually_all_finset s).2 fun q hq => Germ.coe_eq.1 ?_
    have h0 : f q = 0 := (hs ▸ Ideal.subset_span hq : q ∈ RingHom.ker f.toRingHom)
    exact (DFunLike.congr_fun hev q).symm.trans ((congrArg p h0).trans (map_zero p))
  obtain ⟨i₀, h₀⟩ := h.exists
  choose ψ hψ using fun i => show ∃ ψ : A →ₐ[K] K,
      RingHom.ker f.toRingHom ≤ RingHom.ker (ev i) → ψ.comp f = ev i by
    by_cases hi : RingHom.ker f.toRingHom ≤ RingHom.ker (ev i)
    · exact ⟨.liftOfSurjective f hf (ev i) hi, fun _ => AlgHom.liftOfSurjective_comp ..⟩
    · exact ⟨.liftOfSurjective f hf (ev i₀) h₀, fun h => absurd h hi⟩
  refine ⟨ψ, fun a => ?_⟩
  obtain ⟨q, rfl⟩ := hf a
  exact (DFunLike.congr_fun hev q).trans
    (Germ.coe_eq.2 (h.mono fun i hi => (DFunLike.congr_fun (hψ i hi) q).symm))

variable (φ K A) in
/-- Elements of the base change to an ultrapower are germs of functions. -/
noncomputable def tensorGerm :
    Germ (φ : Filter ι) K ⊗[K] A →ₐ[Germ (φ : Filter ι) K] Germ (φ : Filter ι) A :=
  Algebra.TensorProduct.lift (Algebra.ofId (Germ (φ : Filter ι) K) (Germ (φ : Filter ι) A))
    ((germ φ K A).comp (Pi.constAlgHom K ι A)) fun _ _ => .all _ _

/-- The value of `tensorGerm` on a pure tensor: the class of the sequence of scalar multiples. -/
lemma tensorGerm_tmul (c : ι → K) (a : A) :
    tensorGerm φ K A ((c : Germ (φ : Filter ι) K) ⊗ₜ a) =
      ((fun i => c i • a : ι → A) : Germ (φ : Filter ι) A) := by
  refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
  rw [Algebra.ofId_apply, ← Algebra.smul_def]
  rfl

/-- The map `tensorGerm` takes an element of `A` to the class of the constant sequence. -/
lemma tensorGerm_one_tmul (a : A) :
    tensorGerm φ K A (1 ⊗ₜ a) = ((fun _ => a : ι → A) : Germ (φ : Filter ι) A) :=
  (tensorGerm_tmul 1 a).trans (by simp)

/-- The value of `tensorGerm` on a sum of pure tensors, computed index by index. -/
lemma tensorGerm_sum {κ : Type*} (s : Finset κ) (c : κ → ι → K) (a : κ → A) :
    tensorGerm φ K A (∑ j ∈ s, (c j : Germ (φ : Filter ι) K) ⊗ₜ a j) =
      ((fun i => ∑ j ∈ s, c j i • a j : ι → A) : Germ (φ : Filter ι) A) := by
  have h : (fun i => ∑ j ∈ s, c j i • a j) = ∑ j ∈ s, fun i => c j i • a j := by
    ext i
    simp
  simp only [h, map_sum, tensorGerm_tmul]
  exact (map_sum (germ φ K A) _ _).symm

/-- The ultrapower of a vector space contains its base change to the ultrapower of the field. -/
lemma tensorGerm_injective : Function.Injective (tensorGerm φ K A) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  let b := Module.Basis.ofVectorSpace K A
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b z
  choose x hx using fun j => exists_coe_eq (c j)
  have h : ∀ᶠ i in (φ : Filter ι), ∀ j ∈ c.support, x j i = 0 := by
    simp only [Finsupp.sum, ← hx] at hz
    exact (Germ.coe_eq.1 ((tensorGerm_sum c.support x b).symm.trans hz)).mono fun i =>
      linearIndependent_iff'.1 b.linearIndependent _ _
  refine Finset.sum_eq_zero fun j hj => ?_
  have h0 : (x j : Germ (φ : Filter ι) K) = 0 := Germ.coe_eq.2 (h.mono fun i hi => hi j hj)
  rw [← hx, h0]
  exact zero_tmul ..

/-- A point of the base change to an ultrapower is a sequence of points. -/
theorem exists_apply_eq [Algebra.FiniteType K A]
    (p : Germ (φ : Filter ι) K ⊗[K] A →ₐ[Germ (φ : Filter ι) K] Germ (φ : Filter ι) K) :
    ∃ ψ : ι → A →ₐ[K] K, ∀ z y, tensorGerm φ K A z = (y : ι → A) →
      p z = ((fun i => ψ i (y i) : ι → K) : Germ (φ : Filter ι) K) := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_germ
    ((p.restrictScalars K).comp Algebra.TensorProduct.includeRight)
  refine ⟨ψ, fun z y hy => ?_⟩
  let Ψ := Germ.map₂ (fun (f : A →ₐ[K] K) a => f a) (ψ : Germ (φ : Filter ι) (A →ₐ[K] K))
  suffices p z = Ψ (tensorGerm φ K A z) from this.trans (congrArg Ψ hy)
  clear hy
  induction z with
  | zero =>
    rw [map_zero, map_zero]
    exact Germ.coe_eq.2 (.of_forall fun i => (map_zero (ψ i)).symm)
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    induction tensorGerm φ K A x using Germ.inductionOn
    induction tensorGerm φ K A y using Germ.inductionOn
    exact Germ.coe_eq.2 (.of_forall fun i => (map_add (ψ i) _ _).symm)
  | tmul c a =>
    induction c using Germ.inductionOn with | _ c
    rw [tensorGerm_tmul, ← mul_one (c : Germ (φ : Filter ι) K), ← smul_eq_mul,
      ← TensorProduct.smul_tmul', map_smul]
    exact (congrArg _ (hψ a)).trans (Germ.coe_eq.2 (.of_forall fun i => (map_smul (ψ i) _ _).symm))

/-- If the divisors of almost all members of a sequence of functions on an étale curve over the line
are divisible by `N`, then so is the divisor of their ultraproduct. -/
theorem exists_pow_eq_span_of_germ [IsAlgClosed K] [IsDedekindDomain A] [Algebra K[X] A]
    [IsScalarTower K K[X] A] [Algebra.Etale K[X] A] {N : ℕ} {f : Germ (φ : Filter ι) K ⊗[K] A}
    (hf : f ≠ 0) {y : ι → A} (hy : tensorGerm φ K A f = y)
    (hI : ∀ᶠ i in (φ : Filter ι), ∃ I : Ideal A, I ^ N = Ideal.span {y i}) :
    ∃ I : Ideal (Germ (φ : Filter ι) K ⊗[K] A), I ^ N = Ideal.span {f} := by
  let K' := Germ (φ : Filter ι) K
  have : IsAlgClosed K' := isAlgClosed_germ φ
  have := isDomain_germ φ A
  have : IsDomain (K' ⊗[K] A) := tensorGerm_injective.isDomain (tensorGerm φ K A).toRingHom
  obtain ⟨_, _, _, _, hX⟩ := exists_etale_tensorProduct K K' A
  have : Algebra.FiniteType K A := .trans (S := K[X]) inferInstance inferInstance
  refine exists_pow_eq_span_singleton (K := K') hf fun p m g h hg hh hgh => ?_
  obtain ⟨ψ, hψ⟩ := exists_apply_eq p
  obtain ⟨g', hg'⟩ := exists_coe_eq (tensorGerm φ K A g)
  obtain ⟨h', hh'⟩ := exists_coe_eq (tensorGerm φ K A h)
  rw [hψ g g' hg'.symm] at hg
  rw [hψ h h' hh'.symm] at hh
  have h1 : ∀ᶠ i in (φ : Filter ι), y i * g' i =
      h' i * (algebraMap K[X] A X - algebraMap K A (ψ i (algebraMap K[X] A X))) ^ m := by
    refine Germ.coe_eq.1 ?_
    have h2 := congrArg (tensorGerm φ K A) hgh
    rw [map_mul, map_mul, map_pow, map_sub, hX, tensorGerm_one_tmul, AlgHom.commutes,
      hψ _ _ (tensorGerm_one_tmul _), hy, ← hg', ← hh',
      Algebra.algebraMap_eq_smul_one (A := Germ (φ : Filter ι) A)] at h2
    simp only [Algebra.algebraMap_eq_smul_one (R := K)]
    exact h2
  obtain ⟨i, hg, hh, h1, I, hI⟩ :=
    ((eventually_ne (y := 0) hg).and ((eventually_ne (y := 0) hh).and (h1.and hI))).exists
  exact dvd_of_pow_eq_span_singleton hg hh h1 hI

end Ultrapower

open Ultrapower

variable {K A : Type u} [Field K] [IsAlgClosed K] [CommRing A] [IsDedekindDomain A] [Algebra K A]
  [Algebra K[X] A] [IsScalarTower K K[X] A] [Algebra.Etale K[X] A]

/-- **Ultraproducts of divisor classes.** Take a sequence of functions on an étale curve over the
line that lie in a space of finite dimension and have divisors divisible by `N`. Over a larger
algebraically closed field there is a function `f` with a divisor divisible by `N` such that, if `f`
is an `N`-th power times a function `f₀` of the given curve, so are infinitely many of the given
functions. -/
theorem exists_ultraproduct_class (N : ℕ) {n : ℕ} (v : Fin n → A) (c : ℕ → Fin n → K)
    (hc : ∀ i, ∑ j, c i j • v j ≠ 0)
    (hI : ∀ i, ∃ I : Ideal A, I ^ N = Ideal.span {∑ j, c i j • v j}) :
    ∃ (K' : Type u) (_ : Field K') (_ : IsAlgClosed K') (_ : Algebra K K') (f : K' ⊗[K] A),
      f ≠ 0 ∧ (∃ I : Ideal (K' ⊗[K] A), I ^ N = Ideal.span {f}) ∧
      ∀ (f₀ : A) (g h : K' ⊗[K] A), g ≠ 0 → h ≠ 0 → f * g ^ N = (1 ⊗ₜ f₀) * h ^ N →
        {i | ∃ g h : A, g ≠ 0 ∧ h ≠ 0 ∧ (∑ j, c i j • v j) * g ^ N = f₀ * h ^ N}.Infinite := by
  let φ : Ultrafilter ℕ := hyperfilter ℕ
  let θ := tensorGerm φ K A
  have hθ {z} (hz : z ≠ 0) : θ z ≠ 0 := (map_ne_zero_iff θ tensorGerm_injective).2 hz
  let f : Germ (φ : Filter ℕ) K ⊗[K] A :=
    ∑ j, ((c · j : ℕ → K) : Germ (φ : Filter ℕ) K) ⊗ₜ v j
  have hf : θ f = ((fun i => ∑ j, c i j • v j : ℕ → A) : Germ (φ : Filter ℕ) A) :=
    tensorGerm_sum _ _ _
  have hf0 : f ≠ 0 := fun h => by
    rw [h, map_zero] at hf
    obtain ⟨i, hi⟩ := (Germ.coe_eq.1 hf).exists
    exact hc i hi.symm
  refine ⟨Germ (φ : Filter ℕ) K, inferInstance, isAlgClosed_germ φ, inferInstance, f, hf0,
    exists_pow_eq_span_of_germ hf0 hf (.of_forall hI), fun f₀ g h hg hh hgh hfin => ?_⟩
  obtain ⟨g', hg'⟩ := exists_coe_eq (θ g)
  obtain ⟨h', hh'⟩ := exists_coe_eq (θ h)
  have h3 := congrArg θ hgh
  rw [map_mul, map_mul, map_pow, map_pow, hf, ← hg', ← hh', tensorGerm_one_tmul] at h3
  refine hfin.notMem_hyperfilter ?_
  filter_upwards [eventually_ne (hg'.trans_ne (hθ hg)), eventually_ne (hh'.trans_ne (hθ hh)),
    Germ.coe_eq.1 h3] with i h1 h2 h3 using ⟨g' i, h' i, h1, h2, h3⟩

end ComparisonTheorems.GeometricCanonicalBasis
