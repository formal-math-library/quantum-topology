/-
Common zeros of homogeneous polynomial functions as algebraic sets.
-/
import Canon.Lemmas.AlgebraicSet.Dimension
import Canon.Lemmas.InvariantTheory.Restriction.Dimension
import Canon.Lemmas.InvariantTheory.Restriction.PolynomialFunctions
import Mathlib.RingTheory.Nullstellensatz

/-!
# Zero loci of polynomial functions on a vector space

A finite-dimensional vector space over an algebraically closed field with its algebra of
polynomial functions is an affine algebraic set.  A Zariski closed subset with prime ideal in
coordinates is irreducible, and the common zeros of as many homogeneous functions of positive
degree as the dimension of a subspace that they meet only in the origin have the complementary
dimension.

## Main results

* `Module.Basis.isIrreducible_of_isPrime_vanishingIdeal`: irreducibility.
* `Module.dim_commonZeros_add_finrank`: the dimension.
-/

noncomputable section

open MvPolynomial Topology

namespace Module

namespace Basis

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι] (b : Basis ι k V)

/-- The polynomial functions are the polynomials in the coordinates. -/
def polynomialFunctionEquiv [Infinite k] : MvPolynomial ι k ≃ₐ[k] polynomialFunctions k V :=
  AlgEquiv.ofBijective (b.polynomialFunctionHom.codRestrict _ b.polynomialFunctionHom_mem)
    ⟨fun F G h => b.polynomialFunctionHom_injective (congrArg Subtype.val h), fun f => by
      obtain ⟨F, hF⟩ := b.exists_polynomialFunctionHom_eq f.2
      exact ⟨F, Subtype.ext hF⟩⟩

/-- The values of the equivalence. -/
theorem polynomialFunctionEquiv_apply [Infinite k] (F : MvPolynomial ι k) :
    ((b.polynomialFunctionEquiv F : polynomialFunctions k V) : V → k) = b.polynomialFunctionHom F :=
  rfl

include b in
/-- The algebra of polynomial functions is of finite type. -/
theorem finiteType_polynomialFunctions [Infinite k] :
    Algebra.FiniteType k (polynomialFunctions k V) :=
  Algebra.FiniteType.equiv inferInstance b.polynomialFunctionEquiv

include b in
/-- Each character of the polynomial functions is the evaluation at a vector. -/
theorem exists_eq_eval_polynomialFunctions [Infinite k]
    (φ : polynomialFunctions k V →ₐ[k] k) :
    ∃ x : V, ∀ f : polynomialFunctions k V, φ f = (f : V → k) x := by
  refine ⟨b.equivFun.symm fun i => φ (b.polynomialFunctionEquiv (X i)), fun f => ?_⟩
  obtain ⟨F, rfl⟩ := b.polynomialFunctionEquiv.surjective f
  rw [polynomialFunctionEquiv_apply, polynomialFunctionHom_apply, LinearEquiv.apply_symm_apply,
    ← aeval_eq_eval]
  exact DFunLike.congr_fun (aeval_unique (φ.comp b.polynomialFunctionEquiv.toAlgHom)) F

/-- The ideal of a set of vectors, in coordinates. -/
theorem comap_polynomialFunctionEquiv_vanishingIdeal [Infinite k] (Z : Set V) :
    (AlgebraicSet.vanishingIdeal (polynomialFunctions k V) Z).comap
      b.polynomialFunctionEquiv.toRingEquiv.toRingHom =
      MvPolynomial.vanishingIdeal k (b.equivFun '' Z) := by
  ext F
  rw [Ideal.mem_comap, AlgebraicSet.mem_vanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
  simp only [Set.forall_mem_image, aeval_eq_eval]
  exact forall₂_congr fun x _ => by
    rw [show ((b.polynomialFunctionEquiv.toRingEquiv.toRingHom F : polynomialFunctions k V) :
      V → k) x = b.polynomialFunctionHom F x from rfl, polynomialFunctionHom_apply]

/-- A closed set with prime ideal is irreducible. -/
theorem isIrreducible_of_isPrime_vanishingIdeal [IsAlgClosed k] {Z : Set V}
    (hZ : IsClosed[AlgebraicSet.zariskiTopology (polynomialFunctions k V)] Z)
    (hp : (MvPolynomial.vanishingIdeal k (b.equivFun '' Z)).IsPrime) :
    @IsIrreducible V (AlgebraicSet.zariskiTopology (polynomialFunctions k V)) Z := by
  have := b.finiteType_polynomialFunctions
  have hprime : (AlgebraicSet.vanishingIdeal (polynomialFunctions k V) Z).IsPrime := by
    have h : (AlgebraicSet.vanishingIdeal (polynomialFunctions k V) Z) =
        (MvPolynomial.vanishingIdeal k (b.equivFun '' Z)).comap
          b.polynomialFunctionEquiv.symm.toRingEquiv.toRingHom := by
      rw [← b.comap_polynomialFunctionEquiv_vanishingIdeal, Ideal.comap_comap]
      ext f
      simp
    rw [h]
    exact Ideal.comap_isPrime _ _
  rw [← AlgebraicSet.zeroLocus_vanishingIdeal_of_isClosed _ hZ]
  exact AlgebraicSet.isIrreducible_zeroLocus_of_isPrime _ b.exists_eq_eval_polynomialFunctions _

end Basis

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Common zeros of polynomial functions are closed. -/
theorem isClosed_commonZeros {S : Set (V → k)} (hS : S ⊆ polynomialFunctions k V) :
    IsClosed[AlgebraicSet.zariskiTopology (polynomialFunctions k V)] {x | ∀ f ∈ S, f x = 0} :=
  (AlgebraicSet.isClosed_iff _ _).2 ⟨{f | (f : V → k) ∈ S}, Set.ext fun _ =>
    ⟨fun h _ hf => h _ hf, fun h g hg => h ⟨g, hS hg⟩ hg⟩⟩

variable [IsAlgClosed k] [FiniteDimensional k V]

/-- The common zeros of as many homogeneous functions of positive degree as the dimension of a
subspace that they meet only in the origin have the complementary dimension. -/
theorem dim_commonZeros_add_finrank (c : Submodule k V) {α : Type*} [Finite α]
    (f : α → V → k) (d : α → ℕ) (hd : ∀ a, 0 < d a)
    (hf : ∀ a, f a ∈ homogeneousPolynomialFunctions k V (d a))
    (hc : ∀ x ∈ c, (∀ a, f a x = 0) → x = 0) (hcard : Nat.card α = finrank k c) :
    AlgebraicSet.dim (polynomialFunctions k V) {x | ∀ a, f a x = 0} +
      (finrank k c : WithBot ℕ∞) = (finrank k V : WithBot ℕ∞) := by
  let b := Module.finBasis k V
  have := b.finiteType_polynomialFunctions
  choose F hF hFf using fun a => b.exists_isHomogeneous_polynomialFunctionHom_eq (hf a)
  obtain ⟨c', hc'⟩ := exists_isCompl c
  let bc' := Module.finBasis k c'
  -- the coordinates on a complement
  let y : Fin (finrank k c') → MvPolynomial (Fin (finrank k V)) k := fun j =>
    ∑ i, C (bc'.coord j (c'.projectionOnto c hc'.symm (b i))) * X i
  have hy : ∀ j v, eval (b.equivFun v) (y j) =
      bc'.coord j (c'.projectionOnto c hc'.symm v) := fun j v => by
    conv_rhs => rw [← b.sum_equivFun v]
    simp only [y, map_sum, map_mul, eval_C, eval_X, map_smul, smul_eq_mul, mul_comm]
  have hfe : ∀ a v, eval (b.equivFun v) (F a) = f a v := fun a v => by
    rw [← b.polynomialFunctionHom_apply, hFf]
  have hdim := MvPolynomial.ringKrullDim_quotient_radical_span F y
    (Sum.elim d fun _ => 1) (Sum.rec hd fun _ => one_pos) (fun a => ?_) (fun v h₁ h₂ => ?_) ?_
  rotate_left
  · rcases a with a | j
    · exact hF a
    · exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X k i).C_mul _
  · obtain ⟨x, rfl⟩ := b.equivFun.surjective v
    have hx : x ∈ c := (Submodule.projectionOnto_apply_eq_zero_iff hc'.symm).1
      (bc'.ext_elem fun j => by
        rw [map_zero, Finsupp.zero_apply, ← Basis.coord_apply, ← hy]
        exact h₂ j)
    rw [hc x hx fun a => by rw [← hfe, h₁], map_zero]
  · rw [hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_fin, Submodule.finrank_add_eq_of_isCompl hc']
  set Z : Set V := {x | ∀ a, f a x = 0}
  have hZ : IsClosed[AlgebraicSet.zariskiTopology (polynomialFunctions k V)] Z := by
    have := isClosed_commonZeros (V := V) (S := Set.range f)
      (Set.range_subset_iff.2 fun a => (hf a).1)
    simpa only [Set.forall_mem_range] using this
  have hrad : MvPolynomial.vanishingIdeal k (b.equivFun '' Z) =
      (Ideal.span (Set.range F)).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), MvPolynomial.zeroLocus_span]
    congr 1
    ext v
    obtain ⟨x, rfl⟩ := b.equivFun.surjective v
    simp only [(b.equivFun.injective).mem_set_image, Z, Set.mem_ofPred_eq, Set.forall_mem_range,
      aeval_eq_eval, hfe]
  rw [AlgebraicSet.dim_eq_ringKrullDim_quotient _ b.exists_eq_eval_polynomialFunctions hZ,
    ← Submodule.finrank_add_eq_of_isCompl hc', Nat.cast_add, add_comm (finrank k c : WithBot ℕ∞)]
  congr 1
  have hmap : AlgebraicSet.vanishingIdeal (polynomialFunctions k V) Z =
      (MvPolynomial.vanishingIdeal k (b.equivFun '' Z)).map
        (b.polynomialFunctionEquiv.toRingEquiv : _ →+* _) := by
    rw [← b.comap_polynomialFunctionEquiv_vanishingIdeal]
    exact (Ideal.map_comap_of_surjective _ b.polynomialFunctionEquiv.surjective _).symm
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv (MvPolynomial.vanishingIdeal k (b.equivFun '' Z))
    (AlgebraicSet.vanishingIdeal (polynomialFunctions k V) Z) b.polynomialFunctionEquiv.toRingEquiv hmap).symm,
    hrad, hdim, Nat.card_eq_fintype_card, Fintype.card_fin]

end Module
