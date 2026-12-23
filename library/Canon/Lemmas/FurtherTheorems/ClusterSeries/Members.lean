/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StandardForms.ClusterType.Orientation
import Canon.Lemmas.StandardForms.ClusterType.Series
import Canon.StandardForms.ClusterType

/-!
# The members of two series of one exchange type

Mutations and renumberings act on exchange matrices and, once the matrix is fixed, bijectively on
coefficient tuples. So two series whose exchange matrices have one exchange type have their members
in bijection, and members that correspond are strongly isomorphic, in whatever ambient fields their
seeds are taken.

## Main results

* `FurtherTheorems.ClusterSeries.exists_equiv_isStronglyIsomorphic`: the bijection of the members of
  two series of one exchange type.
* `FurtherTheorems.ClusterSeries.exists_equiv_of_sameCartanKillingType`: the same for two matrices with
  Cartan counterparts of finite type and of one Cartan–Killing type.
-/

namespace FurtherTheorems.ClusterSeries

open Cluster ClusterAlgebra StandardForms.ClusterType

attribute [local instance] CoefficientSemifield.isDomain_groupRing

variable {P : Type*} [CoefficientSemifield P] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- An isomorphism of the ambient fields that carries one seed of a cluster algebra to a seed of
another, up to a renumbering of the labels, is a strong isomorphism. -/
theorem isStronglyIsomorphic_of_algEquiv {F F' : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    [Field F'] [Algebra (MonoidAlgebra ℤ P) F'] {φ : F ≃ₐ[MonoidAlgebra ℤ P] F'} {e : ι ≃ κ}
    {S : SemifieldSeed P F ι} {T U : SemifieldSeed P F' κ}
    (h : SemifieldSeed.Transports φ.toAlgHom e S T) (hU : U.Reachable T) :
    IsStronglyIsomorphic S U := by
  refine ⟨φ, fun S₁ hS₁ => ?_⟩
  obtain ⟨V, hV, hSV⟩ := h.exists_reachable hS₁
  refine ⟨V, hU.trans hV, e.symm, funext fun i => ?_, funext fun i => ?_, hSV.B_eq.symm⟩
  · simpa using (hSV.x_eq (e.symm i)).symm
  · simpa using (hSV.y_eq (e.symm i)).symm

/-- Along a sequence of mutations of the exchange matrix the coefficient tuples correspond
bijectively, in the same way for all seeds with that matrix. -/
theorem exists_equiv_reachable {B M : Matrix ι ι ℤ} (hB : B.IsSkewSymmetrizable)
    (hM : Quiv.Reach B M) : M.IsSkewSymmetrizable ∧ ∃ f : (ι → P) ≃ (ι → P),
      ∀ (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F ι),
        S.B = B → ∃ U, S.Reachable U ∧ U.B = M ∧ U.y = f S.y := by
  induction hM with
  | refl => exact ⟨hB, Equiv.refl _, fun F _ _ S hS => ⟨S, .refl S, hS, rfl⟩⟩
  | @tail M _ _ hstep ih =>
    obtain ⟨hM, f, hf⟩ := ih
    obtain ⟨k, rfl⟩ := hstep
    let g (N : Matrix ι ι ℤ) (y : ι → P) : ι → P := fun j =>
      if j = k then (y k)⁻¹ else y j * y k ^ max (N k j) 0 * (y k + 1) ^ (-N k j)
    have hg (N : Matrix ι ι ℤ) (hN : N.IsSkewSymmetrizable) (y : ι → P) :
        g (matrixMutation id N k) (g N y) = y := by
      obtain ⟨S, rfl, rfl⟩ := exists_seed y N hN
      exact congrArg SemifieldSeed.y (SemifieldSeed.mutate_mutate S k)
    have hk := isSkewSymmetrizable_matrixMutation hM k
    refine ⟨hk, f.trans ⟨g M, g (matrixMutation id M k), hg M hM, fun y => ?_⟩,
      fun F _ _ S hS => ?_⟩
    · simpa [matrixMutation_matrixMutation] using hg _ hk y
    · obtain ⟨U, hU, rfl, hUy⟩ := hf F S hS
      exact ⟨U.mutate k, hU.trans (U.reachable_mutate k), rfl, by
        simp [SemifieldSeed.mutate, g, ← hUy]⟩

/-- The members of two series whose exchange matrices have one exchange type are in bijection: a
bijection of coefficient tuples matches every member of the first series with a strongly isomorphic
member of the second. -/
theorem exists_equiv_isStronglyIsomorphic {B : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ}
    (hB : B.IsSkewSymmetrizable) (h : SameExchangeType B B') :
    ∃ f : (ι → P) ≃ (κ → P), ∀ (F F' : Type*) [Field F] [Algebra (MonoidAlgebra ℤ P) F] [Field F']
      [Algebra (MonoidAlgebra ℤ P) F'] (S : SemifieldSeed P F ι) (S' : SemifieldSeed P F' κ),
      S.B = B → S'.B = B' → S'.y = f S.y → IsStronglyIsomorphic S S' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd, hskew⟩ := hB
  obtain ⟨-, f, hf⟩ := exists_equiv_reachable (P := P)
    ⟨d ∘ e.symm, fun i => hd _, fun i j => hskew _ _⟩ he
  refine ⟨(e.arrowCongr (Equiv.refl P)).trans f, fun F F' _ _ _ _ S S' hS hS' hy => ?_⟩
  obtain ⟨T, hT⟩ := exists_transports_reindex S e
  obtain ⟨U, hU, hUB, hUy⟩ := hf F T (hT.B_eq ▸ hS ▸ rfl)
  obtain ⟨φ, hφ⟩ := SemifieldSeed.exists_algEquiv_x U S' (Equiv.refl κ)
  have hTy : T.y = e.arrowCongr (Equiv.refl P) S.y := funext fun i => by simp [hT.y_eq]
  have hUS' : SemifieldSeed.Transports φ.toAlgHom (Equiv.refl κ) U S' :=
    ⟨hφ, fun i => by simp [hUy, hy, hTy], by simp [hUB, hS']⟩
  obtain ⟨V, hV, hTV⟩ := hUS'.exists_reachable hU.symm
  refine isStronglyIsomorphic_of_algEquiv (φ := φ) (e := e) (T := V)
    ⟨fun i => ?_, fun i => (hT.y_eq i).trans (hTV.y_eq (e i)), ?_⟩ hV
  · exact (congrArg φ (hT.x_eq i)).trans (hTV.x_eq (e i))
  · rw [hT.B_eq, ← hTV.B_eq]
    simp

/-- The members of two series are in bijection, corresponding members being strongly isomorphic,
when the exchange matrices are sign-skew-symmetric with Cartan counterparts of finite type and of
one Cartan–Killing type. -/
theorem exists_equiv_of_sameCartanKillingType {B : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ}
    (hB : B.IsSkewSymmetrizable) (hB' : B'.IsSkewSymmetrizable)
    (hf : B.cartanCounterpart.IsFiniteTypeCartan)
    (h : B.cartanCounterpart.SameCartanKillingType B'.cartanCounterpart) :
    ∃ f : (ι → P) ≃ (κ → P), ∀ (F F' : Type*) [Field F] [Algebra (MonoidAlgebra ℤ P) F] [Field F']
      [Algebra (MonoidAlgebra ℤ P) F'] (S : SemifieldSeed P F ι) (S' : SemifieldSeed P F' κ),
      S.B = B → S'.B = B' → S'.y = f S.y → IsStronglyIsomorphic S S' :=
  exists_equiv_isStronglyIsomorphic hB (sameExchangeType_of_sameCartanKillingType hB hB' hf h)

end FurtherTheorems.ClusterSeries
