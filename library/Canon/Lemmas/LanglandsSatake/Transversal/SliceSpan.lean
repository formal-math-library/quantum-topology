/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Transversal.ExtOne
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.LanglandsStatement.Semipurity.SliceChart

/-!
# Vectors over a slice in the quotient by an orbit

On a chart that is a product of an orbit with derivatives `w` and a slice with operators `W`, the
vectors of classes in the quotient of all operators by the left ideal of the `w` that the `w` kill
are the vectors over `W`.

## Main results

* `LanglandsSatake.Transversal.exists_sliceVector_eq`: the killed vectors come from the slice.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite ClassicalLanglands Semipurity

namespace LanglandsSatake.Transversal

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

section Killed

variable {k R D N : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Ring D]
  [Algebra k D] [AddCommGroup N] [Module D N] {ψ : R →+* D} {d p : ℕ} {w : Fin d → D}
  {δ : Fin d → Derivation k R R} {z : Fin d → R} {σ : Fin p → R} {E : Fin p → D}
  {ε : Fin p → Derivation k R R}

/-- The killed vectors in the span of a group of killed vectors stable under the slice lie in
it, for a module with no chosen structure over the field. -/
theorem mem_of_killed_of_mem_span_addSubgroup
    (hk : ∀ c, ψ (algebraMap k R c) = algebraMap k D c)
    (hw : ∀ a f, w a * ψ f = ψ f * w a + ψ (δ a f))
    (hE : ∀ l f, E l * ψ f = ψ f * E l + ψ (ε l f))
    (hww : ∀ a b, Commute (w a) (w b)) (hwz : ∀ a b, δ a (z b) = if a = b then 1 else 0)
    (hR : Algebra.adjoin k (Set.range z ∪ Set.range σ) = ⊤)
    (hD : ∀ A : AddSubgroup N, (∀ f, ∀ m ∈ A, ψ f • m ∈ A) → (∀ a, ∀ m ∈ A, w a • m ∈ A) →
      (∀ l, ∀ m ∈ A, E l • m ∈ A) → ∀ (P : D), ∀ m ∈ A, P • m ∈ A)
    (hnil : ∀ a, ∀ m : N, ∃ n : ℕ, w a ^ n • m = 0) {K : AddSubgroup N}
    (hKk : ∀ c : k, ∀ x ∈ K, algebraMap k D c • x ∈ K) (hKw : ∀ x ∈ K, ∀ a, w a • x = 0)
    (hKσ : ∀ x ∈ K, ∀ l, ψ (σ l) • x ∈ K) (hKE : ∀ x ∈ K, ∀ l, E l • x ∈ K) {h : N}
    (hh : ∀ a, w a • h = 0) (hmem : h ∈ Submodule.span D (K : Set N)) : h ∈ K :=
  let : Module k N := Module.compHom N (algebraMap k D)
  have : IsScalarTower k D N := .of_algebraMap_smul fun _ _ => rfl
  mem_of_killed_of_mem_span (K := { K with smul_mem' := fun c x hx => hKk c x hx })
    hk hw hE hww hwz hR hD hnil hKw hKσ hKE hh hmem

end Killed

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {d p : ℕ}
  (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] Γ(X.left, U))

/-- The derivatives along the orbit. -/
abbrev orbitFields : Fin d → differentialOperatorsOn X U :=
  fun a => (sliceField e hU (Sum.inl a)).1

/-- The operators of the slice commute with the derivatives along the orbit. -/
theorem commute_slice (P : WeylAlgebra k (Fin p)) (a : Fin d) :
    Commute ((sliceWeylHom e hU : WeylAlgebra k (Fin p) →+* differentialOperatorsOn X U) P)
      (orbitFields hU e a) :=
  commute_sliceWeylHom e hU P a

/-- A vector over the slice as a vector of classes. -/
def sliceVector {N : ℕ} (P : Fin N → WeylAlgebra k (Fin p)) :
    Fin N → orbitQuotient (orbitFields hU e) :=
  fun a => Submodule.Quotient.mk (sliceWeylHom e hU (P a))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
-- Modules over the ring of operators are slow to find.
/-- The derivatives along the orbit kill the classes of the slice. -/
theorem orbitFields_smul_sliceVector {N : ℕ} (P : Fin N → WeylAlgebra k (Fin p)) (a : Fin d) :
    orbitFields hU e a • sliceVector hU e P = 0 := funext fun i => by
  change Submodule.Quotient.mk (orbitFields hU e a * sliceWeylHom e hU (P i)) = 0
  rw [← (commute_sliceWeylHom e hU (P i) a).eq]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
-- Modules over the ring of operators are slow to find.
/-- The classes of the coordinate vectors span. -/
theorem span_sliceVector_single (N : ℕ) :
    Submodule.span (differentialOperatorsOn X U)
      (Set.range fun a : Fin N => sliceVector hU e (Pi.single a 1)) = ⊤ := by
  classical
  refine eq_top_iff.2 fun y _ => ?_
  choose x hx using fun a => Submodule.Quotient.mk_surjective _ (y a)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, funext fun i => ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single i (fun b _ hb => ?_)
    (fun h => absurd (Finset.mem_univ i) h)]
  · rw [Pi.smul_apply, sliceVector, Pi.single_eq_same, map_one, ← Submodule.Quotient.mk_smul]
    exact (congrArg _ (mul_one (x i))).trans (hx i)
  · rw [Pi.smul_apply, sliceVector, Pi.single_eq_of_ne (Ne.symm hb), map_zero,
      Submodule.Quotient.mk_zero, smul_zero]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
-- Modules over the ring of operators are slow to find.
/-- A subgroup of vectors of classes stable under functions and derivatives is stable under all
operators. -/
theorem smul_mem_orbitPower (N : ℕ) (A : AddSubgroup (Fin N → orbitQuotient (orbitFields hU e)))
    (hf : ∀ f, ∀ m ∈ A, mulOn X U f • m ∈ A) (hw : ∀ a, ∀ m ∈ A, orbitFields hU e a • m ∈ A)
    (hE : ∀ l, ∀ m ∈ A, (sliceField e hU (Sum.inr l)).1 • m ∈ A)
    (Q : differentialOperatorsOn X U) (m : Fin N → orbitQuotient (orbitFields hU e)) (hm : m ∈ A) :
    Q • m ∈ A := by
  refine (differentialFrameOn X hU (sliceCoordinates e)).smul_mem_of_forall (fun f x hx => ?_)
    (fun i x hx => ?_) Q hm
  · rw [coe_differentialFrameOn_coeff]
    exact hf f x hx
  · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · exact hw j x hx
    · exact hE j x hx

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
-- Modules over the ring of operators are slow to find.
/-- **A killed vector of classes is a vector over the slice.** -/
theorem exists_sliceVector_eq {N : ℕ} {h : Fin N → orbitQuotient (orbitFields hU e)}
    (hh : ∀ a, orbitFields hU e a • h = 0) :
    ∃ P : Fin N → WeylAlgebra k (Fin p), sliceVector hU e P = h := by
  classical
  let B := Fin N → orbitQuotient (orbitFields hU e)
  have hD := smul_mem_orbitPower hU e N
  have hk := fun c => functionOperators_algebraMap (X := X) (U := U) c
  have hwz : ∀ a b, vectorFieldDerivation (sliceField e hU (Sum.inl a))
      (e (MvPolynomial.X (Sum.inl b))) = if a = b then 1 else 0 := fun a b =>
    (vectorFieldDerivation_sliceField_coord e hU _ _).trans
      (if_congr Sum.inl_injective.eq_iff rfl rfl)
  have hwσ : ∀ a l, vectorFieldDerivation (sliceField e hU (Sum.inl a))
      (e (MvPolynomial.X (Sum.inr l))) = 0 := fun a l =>
    (vectorFieldDerivation_sliceField_coord e hU _ _).trans (if_neg (by simp))
  have hnil := exists_pow_smul_eq_zero_of_killed (k := k) (D := differentialOperatorsOn X U) (N := B) (ψ := mulOn X U)
    (w := orbitFields hU e)
    (δ := fun a => vectorFieldDerivation (sliceField e hU (Sum.inl a)))
    (z := fun a => e (MvPolynomial.X (Sum.inl a))) (σ := fun l => e (MvPolynomial.X (Sum.inr l)))
    (E := fun l => (sliceField e hU (Sum.inr l)).1)
    hk (fun a => sliceField_mul_mulOn e hU (Sum.inl a)) (fun a b => sliceField_commute e hU _ _)
    (fun l a => sliceField_commute e hU _ _) hwz hwσ (adjoin_slice_eq_top e) hD
    (span_sliceVector_single hU e N) fun a i => orbitFields_smul_sliceVector hU e _ a
  have hsub : ∀ P Q : Fin N → WeylAlgebra k (Fin p),
      sliceVector hU e (P - Q) = sliceVector hU e P - sliceVector hU e Q := fun P Q =>
    funext fun a => by
      change Submodule.Quotient.mk (sliceWeylHom e hU (P a - Q a)) = _
      rw [map_sub]
      rfl
  let K : AddSubgroup B := AddSubgroup.ofSub (Set.range (sliceVector hU e))
    ⟨_, 0, rfl⟩ (by
      rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
      exact ⟨P - Q, (hsub P Q).trans (sub_eq_add_neg _ _)⟩)
  have hmul : ∀ (Q : WeylAlgebra k (Fin p)) (P : Fin N → WeylAlgebra k (Fin p)),
      sliceVector hU e (Q • P) = sliceWeylHom e hU Q • sliceVector hU e P := fun Q P =>
    funext fun a => by
      simp only [sliceVector, Pi.smul_apply, smul_eq_mul, map_mul, ← Submodule.Quotient.mk_smul]
      rfl
  refine mem_of_killed_of_mem_span_addSubgroup (N := B) (K := K)
    (σ := fun l => e (MvPolynomial.X (Sum.inr l)))
    (ε := fun l => vectorFieldDerivation (sliceField e hU (Sum.inr l)))
    (w := orbitFields hU e)
    (δ := fun a => vectorFieldDerivation (sliceField e hU (Sum.inl a)))
    (z := fun a => e (MvPolynomial.X (Sum.inl a))) (E := fun l => (sliceField e hU (Sum.inr l)).1)
    (ψ := mulOn X U)
    hk (fun a => sliceField_mul_mulOn e hU (Sum.inl a))
    (fun l f => sliceField_mul_mulOn e hU (Sum.inr l) f) (fun a b => sliceField_commute e hU _ _)
    hwz (adjoin_slice_eq_top e) hD hnil
    (by
      rintro c _ ⟨Q, rfl⟩
      exact ⟨algebraMap k (WeylAlgebra k (Fin p)) c • Q, by rw [hmul, AlgHom.commutes]⟩)
    (by rintro _ ⟨Q, rfl⟩ a; exact orbitFields_smul_sliceVector hU e Q a)
    (by
      rintro _ ⟨Q, rfl⟩ l
      exact ⟨(WeylAlgebra.X l : WeylAlgebra k (Fin p)) • Q, by rw [hmul, sliceWeylHom_X]⟩)
    (by
      rintro _ ⟨Q, rfl⟩ l
      exact ⟨(WeylAlgebra.D l : WeylAlgebra k (Fin p)) • Q, by rw [hmul, sliceWeylHom_D]⟩)
    hh ?_
  refine Submodule.span_mono ?_ ((span_sliceVector_single hU e N).ge (Submodule.mem_top (x := h)))
  rintro _ ⟨a, rfl⟩
  exact ⟨_, rfl⟩

end LanglandsSatake.Transversal
