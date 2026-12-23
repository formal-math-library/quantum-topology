/-
Separable algebras: semisimplicity, permanence properties, and the classical characterisation
over a field.
-/
import Canon.Lemmas.Frobenius.TensorSquare
import Canon.Frobenius.Separable
import Canon.Lemmas.Frobenius.SeparableFinite
import Mathlib.Algebra.Algebra.Pi
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Separable algebras: semisimplicity, permanence, classical separability

Consequences of the existence of a separability element for an algebra over a commutative ring.

* Over a field a separable algebra is a semisimple ring:
  `Frobenius.IsSeparableAlgebra.isSemisimpleRing`.
* Separability passes to quotients, isomorphic algebras, finite products and base changes, and it
  descends along base ring extensions whose unit splits off.
* Over a field `F`, an algebra `R` is separable exactly when it is finite-dimensional and
  `K ⊗[F] R` is semisimple for every field extension `K` of `F`:
  `Frobenius.IsSeparableAlgebra.iff_finite_and_forall_isSemisimpleRing`.
* Over a perfect field the separable algebras are exactly the finite-dimensional semisimple
  algebras: `Frobenius.IsSeparableAlgebra.iff_finite_and_isSemisimpleRing_of_perfectField`.
-/

open scoped TensorProduct
universe u v

namespace Frobenius

/-!
## Separable algebras over a field are semisimple

Let `A` be a separable algebra over a commutative ring `k`.  Averaging with a separability
element turns a `k`-linear retraction onto an `A`-submodule into an `A`-linear one.  Over a field
every subspace has a linear retraction, so every `A`-module is semisimple and `A` is a semisimple
ring.
-/

/-- Over a separable `k`-algebra `A`, an `A`-submodule `N` of `M` that is the image of a
`k`-linear projection of `M` has an `A`-linear retraction `M → N`. -/
theorem IsSeparableAlgebra.exists_linear_retraction {k A M : Type*} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (h : IsSeparableAlgebra k A) (N : Submodule A M) (p : Module.End k M)
    (hpN : ∀ m, p m ∈ N) (hp : ∀ n ∈ N, p n = n) :
    ∃ f : M →ₗ[A] N, ∀ n : N, f n = n := by
  obtain ⟨u, hu, h1⟩ := h
  exact Frobenius.exists_linear_retraction hu h1 N p hpN hp

/-- Every module over a separable algebra over a field is semisimple. -/
theorem IsSeparableAlgebra.isSemisimpleModule {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (h : IsSeparableAlgebra k A) (M : Type*) [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] : IsSemisimpleModule A M := by
  obtain ⟨u, hu, h1⟩ := h
  exact isSemisimpleModule_of_central hu h1

/-- A separable algebra over a field is a semisimple ring. -/
theorem IsSeparableAlgebra.isSemisimpleRing {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (h : IsSeparableAlgebra k A) : IsSemisimpleRing A :=
  h.isSemisimpleModule A

/-!
## Permanence properties of separable algebras

Separability of an algebra over a commutative ring passes to quotient algebras and to
isomorphic algebras, to finite products, and to the base change `K ⊗[k] A` along any commutative
`k`-algebra `K`.  Conversely it descends from `K ⊗[k] A` to `A` when the unit of `K` splits off
as a `k`-module, for instance along a field extension.
-/

namespace IsSeparableAlgebra

section Tower

variable {k K A B : Type*} [CommRing k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A]
  [Ring B] [Algebra k B] [Algebra K B] [IsScalarTower k K B]

/-- Separability passes along an algebra map `φ : A → B` to an algebra `B` over a commutative
`k`-algebra `K`, provided `B` is spanned over `K` by the image of `φ`. -/
theorem of_span_range_eq_top (φ : A →ₐ[k] B) (hφ : Submodule.span K (Set.range φ) = ⊤)
    (h : IsSeparableAlgebra k A) : IsSeparableAlgebra K B := by
  obtain ⟨e, hc, he⟩ := h
  exact ⟨tensorTower K φ e, tensorTower_central K φ hφ hc, by
    rw [mul'_tensorTower, he, map_one]⟩

end Tower

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- Separability is preserved by base change: if `A` is separable over `k`, then `K ⊗[k] A` is
separable over `K`, for every commutative `k`-algebra `K`. -/
theorem baseChange (K : Type*) [CommRing K] [Algebra k K] (h : IsSeparableAlgebra k A) :
    IsSeparableAlgebra K (K ⊗[k] A) :=
  h.of_span_range_eq_top Algebra.TensorProduct.includeRight (span_range_includeRight K)

/-- A quotient algebra of a separable algebra is separable. -/
theorem of_surjective {B : Type*} [Ring B] [Algebra k B] (f : A →ₐ[k] B)
    (hf : Function.Surjective f) (h : IsSeparableAlgebra k A) : IsSeparableAlgebra k B :=
  h.of_span_range_eq_top f (by rw [hf.range_eq, Submodule.span_univ])

/-- Separability is invariant under isomorphism of algebras. -/
theorem of_algEquiv {B : Type*} [Ring B] [Algebra k B] (f : A ≃ₐ[k] B)
    (h : IsSeparableAlgebra k A) : IsSeparableAlgebra k B :=
  h.of_surjective f.toAlgHom f.surjective

/-- A finite product of separable algebras is separable. -/
theorem pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra k (A i)]
    (h : ∀ i, IsSeparableAlgebra k (A i)) : IsSeparableAlgebra k (Π i, A i) := by
  classical
  cases nonempty_fintype ι
  choose e hc he using h
  exact ⟨piTensor e, piTensor_central hc, mul'_piTensor he⟩

/-- Descent of separability: if `K ⊗[k] A` is separable over `K` and the unit of the
`k`-algebra `K` splits off, by a `k`-linear map `ρ : K → k` with `ρ 1 = 1`, then `A` is
separable over `k`. -/
theorem of_baseChange {K : Type*} [CommRing K] [Algebra k K] (ρ : K →ₗ[k] k) (hρ : ρ 1 = 1)
    (h : IsSeparableAlgebra K (K ⊗[k] A)) : IsSeparableAlgebra k A := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨descend ρ u, descend_central ρ hc, mul'_descend_eq_one ρ hρ hu⟩

end IsSeparableAlgebra

/-!
## Separable algebras over a field

Over an algebraically closed field the finite-dimensional separable algebras are the
finite-dimensional semisimple algebras, by the Wedderburn–Artin theorem.  Over an arbitrary
field `F`, an algebra `R` is separable exactly when it is finite-dimensional and `K ⊗[F] R` is
semisimple for every field extension `K` of `F`: one direction is base change, the other is
descent from the algebraic closure.
-/

namespace IsSeparableAlgebra

/-- Over an algebraically closed field, every finite-dimensional semisimple algebra is
separable: it is a finite product of matrix algebras. -/
theorem of_isSemisimpleRing_of_isAlgClosed (F R : Type*) [Field F] [IsAlgClosed F] [Ring R]
    [Algebra F R] [IsSemisimpleRing R] [FiniteDimensional F R] : IsSeparableAlgebra F R := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F R
  refine of_algEquiv e.symm (pi fun i => ?_)
  have : NeZero (d i) := hd i
  exact ⟨MatrixWitness.sepElement F (Fin (d i)) 0, MatrixWitness.sepElement_central 0,
    MatrixWitness.mul'_sepElement 0⟩

/-- Over an algebraically closed field, a finite-dimensional algebra is separable exactly when
it is a semisimple ring. -/
theorem iff_isSemisimpleRing_of_isAlgClosed {F R : Type*} [Field F] [IsAlgClosed F] [Ring R]
    [Algebra F R] [FiniteDimensional F R] : IsSeparableAlgebra F R ↔ IsSemisimpleRing R :=
  ⟨fun h => h.isSemisimpleRing, fun _ => of_isSemisimpleRing_of_isAlgClosed F R⟩

/-- Over a field `F`, an algebra `R` is separable exactly when it is finite-dimensional and
`K ⊗[F] R` is a semisimple ring for every field extension `K` of `F`. -/
theorem iff_finite_and_forall_isSemisimpleRing {F : Type u} {R : Type v} [Field F] [Ring R]
    [Algebra F R] :
    IsSeparableAlgebra F R ↔
      Module.Finite F R ∧
        ∀ (K : Type u) [Field K] [Algebra F K], IsSemisimpleRing (K ⊗[F] R) := by
  constructor
  · intro h
    exact ⟨h.finite_of_projective, fun K _ _ => (h.baseChange K).isSemisimpleRing⟩
  · rintro ⟨hfin, hK⟩
    have hss : IsSemisimpleRing (AlgebraicClosure F ⊗[F] R) := hK (AlgebraicClosure F)
    have hsep : IsSeparableAlgebra (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] R) :=
      of_isSemisimpleRing_of_isAlgClosed _ _
    obtain ⟨ρ, hρ⟩ := (Algebra.linearMap F (AlgebraicClosure F)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap F (AlgebraicClosure F)).injective)
    exact of_baseChange ρ (by simpa using LinearMap.congr_fun hρ 1) hsep

end IsSeparableAlgebra

/-!
## Separable algebras over a perfect field

Over a perfect field every finite-dimensional semisimple algebra is separable.  The proof is by
Galois descent of the Jacobson radical.  For a Galois extension `K / k` and a `k`-vector space
`V`, a nonzero `K`-subspace of `K ⊗[k] V` that is stable under the Galois group contains a
nonzero vector `1 ⊗ v`: take a nonzero vector with the fewest nonzero coordinates and one
coordinate equal to `1`; it differs from each of its Galois conjugates by a vector with fewer
nonzero coordinates, so it is fixed and its coordinates lie in `k`.  Applied to the Jacobson
radical of `K ⊗[k] A`, for a finite-dimensional semisimple algebra `A`, this gives an element
`a ≠ 0` of `A` generating a nil left ideal, which is impossible.  So `K ⊗[k] A` is semisimple;
for `K` the algebraic closure of a perfect field `k` it is then separable, and separability
descends to `A`.
-/

section GaloisDescent

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]

/-- The coordinates of `(σ ⊗ id) w` in a base-changed basis are the images under `σ` of the
coordinates of `w`. -/
theorem basis_repr_map_algEquiv {ι : Type*} (b : Module.Basis ι k V) (σ : K ≃ₐ[k] K)
    (w : K ⊗[k] V) (i : ι) :
    (Algebra.TensorProduct.basis K b).repr (TensorProduct.map σ.toLinearMap LinearMap.id w) i =
      σ ((Algebra.TensorProduct.basis K b).repr w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => simp [Algebra.TensorProduct.basis_repr_tmul]
  | add x y hx hy => simp [hx, hy]

/-- Galois descent for subspaces, in the form of the minimal support argument: a nonzero
`K`-subspace of `K ⊗[k] V` stable under the Galois group of a Galois extension `K / k` contains
a nonzero vector `1 ⊗ v`. -/
theorem exists_ne_zero_one_tmul_mem_of_galois_stable [IsGalois k K] (W : Submodule K (K ⊗[k] V))
    (hW : ∀ (σ : K ≃ₐ[k] K), ∀ w ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id w ∈ W)
    (hne : W ≠ ⊥) : ∃ v : V, v ≠ 0 ∧ (1 : K) ⊗ₜ[k] v ∈ W := by
  classical
  let b := Module.Free.chooseBasis k V
  set B := Algebra.TensorProduct.basis K b with hB
  have key : ∀ n : ℕ, ∀ w ∈ W, w ≠ 0 → (B.repr w).support.card ≤ n →
      ∃ v : V, v ≠ 0 ∧ (1 : K) ⊗ₜ[k] v ∈ W := by
    intro n
    induction n with
    | zero =>
      intro w _ hw0 hcard
      refine absurd ?_ hw0
      have h1 : (B.repr w).support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      exact B.repr.map_eq_zero_iff.mp (Finsupp.support_eq_empty.mp h1)
    | succ n ih =>
      intro w hw hw0 hcard
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, B.repr w i₀ ≠ 0 := by
        by_contra h
        exact hw0 (B.repr.map_eq_zero_iff.mp
          (Finsupp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩))
      have hw'W : (B.repr w i₀)⁻¹ • w ∈ W := W.smul_mem _ hw
      have hrepr' : ∀ i, B.repr ((B.repr w i₀)⁻¹ • w) i = (B.repr w i₀)⁻¹ * B.repr w i := by
        intro i
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h1 : B.repr ((B.repr w i₀)⁻¹ • w) i₀ = 1 := by
        rw [hrepr', inv_mul_cancel₀ hi₀]
      have hw'0 : (B.repr w i₀)⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero hi₀) hw0
      generalize (B.repr w i₀)⁻¹ • w = w' at hw'W hrepr' h1 hw'0
      by_cases hfix : ∀ σ : K ≃ₐ[k] K, TensorProduct.map σ.toLinearMap LinearMap.id w' = w'
      · have hcoef : ∀ i, ∃ d : k, algebraMap k K d = B.repr w' i := fun i =>
          (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.repr w' i)).mpr fun σ => by
            rw [← basis_repr_map_algEquiv b σ w' i, hfix σ]
        choose d hd using hcoef
        have hv : (1 : K) ⊗ₜ[k] (∑ i ∈ (B.repr w').support, d i • b i) = w' := by
          conv_rhs => rw [← B.linearCombination_repr w', Finsupp.linearCombination_apply,
            Finsupp.sum]
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hd i, hB, Algebra.TensorProduct.basis_apply, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul', Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one]
        refine ⟨_, ?_, hv ▸ hw'W⟩
        intro h0
        rw [h0, TensorProduct.tmul_zero] at hv
        exact hw'0 hv.symm
      · obtain ⟨σ, hσ⟩ := not_forall.mp hfix
        have hui : ∀ i, B.repr (TensorProduct.map σ.toLinearMap LinearMap.id w' - w') i =
            σ (B.repr w' i) - B.repr w' i := by
          intro i
          rw [map_sub, Finsupp.sub_apply, basis_repr_map_algEquiv]
        refine ih _ (W.sub_mem (hW σ w' hw'W) hw'W) (sub_ne_zero.mpr hσ) ?_
        have hsub : (B.repr (TensorProduct.map σ.toLinearMap LinearMap.id w' - w')).support ⊆
            (B.repr w).support.erase i₀ := by
          intro i hi
          rw [Finsupp.mem_support_iff, hui] at hi
          rw [Finset.mem_erase, Finsupp.mem_support_iff]
          refine ⟨?_, fun h0 => hi ?_⟩
          · rintro rfl
            exact hi (by rw [h1, map_one, sub_self])
          · rw [hrepr', h0, mul_zero, map_zero, sub_self]
        calc _ ≤ ((B.repr w).support.erase i₀).card := Finset.card_le_card hsub
          _ = (B.repr w).support.card - 1 :=
            Finset.card_erase_of_mem (Finsupp.mem_support_iff.mpr hi₀)
          _ ≤ n := by omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hne
  exact key _ w hw hw0 le_rfl

end GaloisDescent

section Semisimple

variable (k K A : Type*) [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]

/-- A finite-dimensional semisimple algebra over a field `k` stays semisimple after base change
along a Galois extension `K / k`: the Jacobson radical of `K ⊗[k] A` is stable under the Galois
group, so if nonzero it would contain a nonzero `1 ⊗ a`, and such an `a` generates a nil left
ideal of `A`. -/
theorem isSemisimpleRing_tensorProduct_of_isGalois [IsGalois k K] [Module.Finite k A]
    [IsSemisimpleRing A] : IsSemisimpleRing (K ⊗[k] A) := by
  have : IsArtinianRing (K ⊗[k] A) := IsArtinianRing.of_finite K _
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  by_contra hJ
  obtain ⟨a, ha0, haJ⟩ := exists_ne_zero_one_tmul_mem_of_galois_stable
    ((Ring.jacobson (K ⊗[k] A)).restrictScalars K) (fun σ w hw => by
      have hmap := Ring.map_jacobson_le
        (f := ((Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[k] A)).toRingEquiv :
          K ⊗[k] A →+* K ⊗[k] A))
      exact hmap (Submodule.mem_map_of_mem hw)) (fun h => hJ (by
      rw [eq_bot_iff] at h ⊢
      exact h))
  replace haJ : (1 : K) ⊗ₜ[k] a ∈ Ring.jacobson (K ⊗[k] A) := haJ
  refine ha0 ((Submodule.mem_bot A).mp (IsSemisimpleRing.jacobson_eq_bot A ▸ ?_))
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro m hm
  by_contra ham
  obtain ⟨y, x, hx, hyx⟩ := Ideal.IsMaximal.exists_inv hm ham
  have hnil : IsNilpotent (y * a) := by
    obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson (K ⊗[k] A)))
    refine ⟨n, ?_⟩
    have h1 : (1 : K) ⊗ₜ[k] (y * a) ∈ Ring.jacobson (K ⊗[k] A) := by
      have h : (1 : K) ⊗ₜ[k] (y * a) = ((1 : K) ⊗ₜ[k] y) * ((1 : K) ⊗ₜ[k] a) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [h]
      exact Ideal.mul_mem_left _ _ haJ
    have h2 := Ideal.pow_mem_pow h1 n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot, Algebra.TensorProduct.tmul_pow, one_pow] at h2
    exact Algebra.TensorProduct.includeRight_injective (R := k) (A := K) (B := A)
      (algebraMap k K).injective (by simpa using h2)
  have hunit : IsUnit x := by
    rw [← eq_sub_iff_add_eq'] at hyx
    rw [hyx]
    exact hnil.isUnit_one_sub
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hunit)

end Semisimple

namespace IsSeparableAlgebra

/-- Over a perfect field, every finite-dimensional semisimple algebra is separable: the
algebraic closure is a Galois extension, the base change to it is semisimple, hence separable,
and separability descends. -/
theorem of_isSemisimpleRing_of_perfectField (F R : Type*) [Field F] [PerfectField F] [Ring R]
    [Algebra F R] [IsSemisimpleRing R] [FiniteDimensional F R] : IsSeparableAlgebra F R := by
  have hss : IsSemisimpleRing (AlgebraicClosure F ⊗[F] R) :=
    isSemisimpleRing_tensorProduct_of_isGalois F (AlgebraicClosure F) R
  have hsep : IsSeparableAlgebra (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] R) :=
    of_isSemisimpleRing_of_isAlgClosed _ _
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap F (AlgebraicClosure F)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F (AlgebraicClosure F)).injective)
  exact of_baseChange ρ (by simpa using LinearMap.congr_fun hρ 1) hsep

/-- Over a perfect field, the separable algebras are exactly the finite-dimensional semisimple
algebras. -/
theorem iff_finite_and_isSemisimpleRing_of_perfectField {F R : Type*} [Field F] [PerfectField F]
    [Ring R] [Algebra F R] : IsSeparableAlgebra F R ↔ Module.Finite F R ∧ IsSemisimpleRing R :=
  ⟨fun h => ⟨h.finite_of_projective, h.isSemisimpleRing⟩,
    fun ⟨_, _⟩ => of_isSemisimpleRing_of_perfectField F R⟩

end IsSeparableAlgebra

end Frobenius
