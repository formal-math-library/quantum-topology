/-
The homomorphism whose graph is a subalgebra of a product.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Prod

/-!
# Homomorphisms from their graphs

A subalgebra of `A × C` whose elements are determined by their first entries is the graph of a
homomorphism from its image in `A` to `C`.

## Main results

* `FurtherNotions.RankOneDAHA.exists_algHom_of_injOn_fst`
* `FurtherNotions.RankOneDAHA.prod_symmetrised_mem`
-/

namespace FurtherNotions.RankOneDAHA

variable {R A C : Type*} [CommSemiring R] [Semiring A] [Semiring C] [Algebra R A] [Algebra R C]

/-- A subalgebra of a product on which the first projection is injective is the graph of a
homomorphism. -/
theorem exists_algHom_of_injOn_fst (K : Subalgebra R (A × C))
    (h : Set.InjOn (AlgHom.fst R A C) K) :
    ∃ Φ : K.map (AlgHom.fst R A C) →ₐ[R] C, ∀ k, ∀ hk : k ∈ K, Φ ⟨k.1, k, hk, rfl⟩ = k.2 := by
  let f : K →ₐ[R] K.map (AlgHom.fst R A C) :=
    ((AlgHom.fst R A C).comp K.val).codRestrict _ fun k => ⟨k, k.2, rfl⟩
  have hf : Function.Bijective f :=
    ⟨fun x y e => Subtype.ext (h x.2 y.2 (congrArg Subtype.val e)), by
      rintro ⟨_, k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩⟩
  refine ⟨((AlgHom.snd R A C).comp K.val).comp (AlgEquiv.ofBijective f hf).symm.toAlgHom,
    fun k hk => ?_⟩
  have e : (AlgEquiv.ofBijective f hf).symm ⟨k.1, k, hk, rfl⟩ = ⟨k, hk⟩ :=
    (AlgEquiv.symm_apply_eq _).2 rfl
  show ((AlgEquiv.ofBijective f hf).symm ⟨k.1, k, hk, rfl⟩).1.2 = k.2
  rw [e]

/-- A quadratic relation of Hecke type in two algebras, over a map of their coefficient rings, holds
in their product. -/
theorem hecke_relation_prod {R S A C : Type*} [CommRing R] [CommRing S] [Ring A] [Ring C]
    [Algebra R A] [Algebra S C] [Algebra R C] {φ : R →+* S}
    (hφ : ∀ r, algebraMap R C r = algebraMap S C (φ r)) {a : A} {c : C} (t : Rˣ)
    (ha : (a - algebraMap R A (t : R)) * (a + algebraMap R A ((t⁻¹ : Rˣ) : R)) = 0)
    (hc : (c - algebraMap S C ((Units.map φ t : Sˣ) : S)) *
      (c + algebraMap S C (((Units.map φ t)⁻¹ : Sˣ) : S)) = 0) :
    ((a, c) - algebraMap R (A × C) (t : R)) *
      ((a, c) + algebraMap R (A × C) ((t⁻¹ : Rˣ) : R)) = 0 :=
  Prod.ext ha (by
    show (c - algebraMap R C (t : R)) * (c + algebraMap R C ((t⁻¹ : Rˣ) : R)) = 0
    rw [hφ, hφ]
    exact hc)

/-- A pair `(x, x')` lies in a subalgebra of a product with `(T, T')` and
`(q T⁻¹ x, q' T'⁻¹ x')`. -/
theorem prod_mem_of_smul_mem {R S A C : Type*} [CommRing R] [CommRing S] [Ring A] [Ring C]
    [Algebra R A] [Algebra S C] [Algebra R C] {φ : R →+* S}
    (hφ : ∀ r, algebraMap R C r = algebraMap S C (φ r)) (q : Rˣ) {K : Subalgebra R (A × C)}
    {T u x : A} {T' u' x' : C} (hT : T * u = 1) (hT' : T' * u' = 1) (h₀ : (T, T') ∈ K)
    (h : ((q : R) • (u * x), ((Units.map φ q : Sˣ) : S) • (u' * x')) ∈ K) : (x, x') ∈ K := by
  have h1 := K.smul_mem (mul_mem h₀ h) ((q⁻¹ : Rˣ) : R)
  have hs : ∀ (r : R) (c : C), r • c = φ r • c := fun r c => by
    rw [Algebra.smul_def, Algebra.smul_def, hφ]
  rwa [Prod.mk_mul_mk, Prod.smul_mk, hs, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
    q.inv_mul, one_smul, ← mul_assoc, ← mul_assoc, hT, hT', one_mul, one_mul,
    show φ ((q⁻¹ : Rˣ) : R) * ((Units.map φ q : Sˣ) : S) = 1 from
      (Units.map (φ : R →* S) q).inv_mul,
    one_smul] at h1

/-- A pair `(x, x')` lies in a subalgebra of a product with `(T, T')` and `(x T⁻¹, x' T'⁻¹)`. -/
theorem prod_mem_of_mul_mem {R A C : Type*} [CommRing R] [Ring A] [Ring C] [Algebra R A]
    [Algebra R C] {K : Subalgebra R (A × C)} {T u x : A} {T' u' x' : C} (hT : u * T = 1)
    (hT' : u' * T' = 1) (h₀ : (T, T') ∈ K) (h : (x * u, x' * u') ∈ K) : (x, x') ∈ K := by
  have h1 := mul_mem h h₀
  rwa [Prod.mk_mul_mk, mul_assoc, mul_assoc, hT, hT', mul_one, mul_one] at h1

/-- Powers of a pair of units lie in a subalgebra of a product with the pair and its inverse. -/
theorem prod_zpow_mem {R A C : Type*} [CommRing R] [Ring A] [Ring C] [Algebra R A] [Algebra R C]
    {K : Subalgebra R (A × C)} {u : Aˣ} {u' : Cˣ} (h : ((u : A), (u' : C)) ∈ K)
    (h' : ((↑u⁻¹ : A), (↑u'⁻¹ : C)) ∈ K) (m : ℤ) :
    (((u ^ m : Aˣ) : A), ((u' ^ m : Cˣ) : C)) ∈ K := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero]; exact K.one_mem
  | succ i ih => rw [zpow_add_one, zpow_add_one]; exact mul_mem ih h
  | pred i ih => rw [zpow_sub_one, zpow_sub_one]; exact mul_mem ih h'

/-- The same formula in two pairs of units gives a pair in the subalgebra. -/
theorem prod_symmetrised_mem {R S A C : Type*} [CommRing R] [CommRing S] [Ring A] [Ring C]
    [Algebra R A] [Algebra S C] [Algebra R C] {φ : R →+* S}
    (hφ : ∀ r, algebraMap R C r = algebraMap S C (φ r)) {K : Subalgebra R (A × C)}
    {x y : Aˣ} {x' y' : Cˣ} {e : A} {e' : C} (hx : ∀ m : ℤ, (((x ^ m : Aˣ) : A), ↑(x' ^ m)) ∈ K)
    (hy : ∀ m : ℤ, (((y ^ m : Aˣ) : A), ↑(y' ^ m)) ∈ K) (he : (e, e') ∈ K) (c : R) (m l : ℤ) :
    (e * (c • (((x ^ m : Aˣ) : A) * ↑(y ^ l) + ((x ^ (-m) : Aˣ) : A) * ↑(y ^ (-l)))) * e,
      e' * (φ c • (((x' ^ m : Cˣ) : C) * ↑(y' ^ l) + ((x' ^ (-m) : Cˣ) : C) * ↑(y' ^ (-l)))) * e') ∈
        K := by
  have hs : ∀ (r : R) (c : C), r • c = φ r • c := fun r c => by
    rw [Algebra.smul_def, Algebra.smul_def, hφ]
  have h := mul_mem (mul_mem he (K.smul_mem (add_mem (mul_mem (hx m) (hy l))
    (mul_mem (hx (-m)) (hy (-l)))) c)) he
  simpa only [Prod.mk_mul_mk, Prod.mk_add_mk, Prod.smul_mk, hs] using h

/-- Products of pairs along a list lie in the subalgebra. -/
theorem prod_list_mem {R A C ι : Type*} [CommRing R] [Ring A] [Ring C] [Algebra R A] [Algebra R C]
    {K : Subalgebra R (A × C)} {f : ι → A} {g : ι → C} (h : ∀ i, (f i, g i) ∈ K) (l : List ι) :
    ((l.map f).prod, (l.map g).prod) ∈ K := by
  induction l with
  | nil => exact K.one_mem
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact mul_mem (h i) ih

end FurtherNotions.RankOneDAHA
