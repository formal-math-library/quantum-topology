/-
Invariants of comodule algebras and the Reynolds identity.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Comodule algebras

A comodule algebra is an algebra whose coaction is an algebra map.  Its invariants form a
subalgebra over which the Reynolds operator is linear, so an ideal spanned by invariant
elements meets the invariants in the ideal that they span there.

## Main results

* `RightComodule.IsAlgebraCoaction.reynolds_mul`: `R (a b) = a R b` for an invariant `a`.
* `RightComodule.IsAlgebraCoaction.mem_span_invariants`: invariants of an ideal spanned by
  invariants.
* `RightComodule.isStable_ideal_span`: an ideal spanned by a stable submodule is stable.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

section Semiring

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A]

/-- A right `H`-comodule structure on an algebra `A` makes it an `H`-comodule algebra when the
coaction `A → A ⊗ H` is a map of unital algebras for the product algebra on `A ⊗ H`; neither `A`
nor `H` need be commutative. Equivalently, unit and multiplication are maps of comodules, for the
diagonal coaction on `A ⊗ A` (`RightComodule.isAlgebraCoaction_iff_mul_comp`).

See more: qi-hopfological-algebra p.7
Convention: `H` is any bialgebra over a commutative semiring, in the source a finite-dimensional Hopf algebra over a field. The coaction is on the right, as in the source; left comodule algebras are another notion, and for cocommutative `H` the two correspond by exchanging the factors. -/
structure IsAlgebraCoaction (P : RightComodule k H A) : Prop where
  /-- The coaction preserves one. -/
  coact_one : P.coact 1 = 1
  /-- The coaction preserves products. -/
  coact_mul : ∀ a b, P.coact (a * b) = P.coact a * P.coact b

end Semiring

variable {k H A B : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The comodule structure of a coassociative counital algebra map `A → A ⊗ H`. -/
def ofAlgHom (ρ : A →ₐ[k] A ⊗[k] H)
    (hassoc : TensorProduct.assoc k A H H ∘ₗ ρ.toLinearMap.rTensor H ∘ₗ ρ.toLinearMap =
      (comul (R := k) (A := H)).lTensor A ∘ₗ ρ.toLinearMap)
    (hcounit : TensorProduct.rid k A ∘ₗ (counit (R := k) (A := H)).lTensor A ∘ₗ ρ.toLinearMap =
      LinearMap.id) : RightComodule k H A where
  coact := ρ.toLinearMap
  coassoc := hassoc
  coact_counit := hcounit

/-- The comodule of an algebra map coaction is a comodule algebra. -/
theorem isAlgebraCoaction_ofAlgHom {ρ : A →ₐ[k] A ⊗[k] H} (hassoc hcounit) :
    (ofAlgHom ρ hassoc hcounit).IsAlgebraCoaction :=
  ⟨map_one ρ, map_mul ρ⟩

namespace IsAlgebraCoaction

variable {P : RightComodule k H A}

/-- The coaction as an algebra map. -/
def algHom (hP : P.IsAlgebraCoaction) : A →ₐ[k] A ⊗[k] H :=
  AlgHom.ofLinearMap P.coact hP.coact_one hP.coact_mul

/-- The algebra map of a comodule algebra is its coaction. -/
@[simp]
theorem algHom_apply (hP : P.IsAlgebraCoaction) (a : A) : hP.algHom a = P.coact a :=
  rfl

/-- The invariant subalgebra. -/
def invariantSubalgebra (hP : P.IsAlgebraCoaction) : Subalgebra k A :=
  AlgHom.equalizer hP.algHom Algebra.TensorProduct.includeLeft

/-- The invariant subalgebra consists of the invariants. -/
@[simp]
theorem mem_invariantSubalgebra (hP : P.IsAlgebraCoaction) {a : A} :
    a ∈ hP.invariantSubalgebra ↔ a ∈ P.invariants :=
  Iff.rfl

/-- Multiplication by an invariant is equivariant. -/
theorem isEquivariant_mulLeft (hP : P.IsAlgebraCoaction) {a : A} (ha : a ∈ P.invariants) :
    P.IsEquivariant P (LinearMap.mulLeft k a) := by
  refine LinearMap.ext fun b ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hP.coact_mul, mem_invariants.mp ha]
  induction P.coact b using TensorProduct.induction_on with
  | zero => simp
  | tmul x c => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- The Reynolds operator is linear over the invariants. -/
theorem reynolds_mul (hP : P.IsAlgebraCoaction) (μ : H →ₗ[k] k) {a : A} (ha : a ∈ P.invariants)
    (b : A) : P.reynolds μ (a * b) = a * P.reynolds μ b :=
  ((hP.isEquivariant_mulLeft ha).reynolds_apply μ b).symm

/-- An invariant element of an ideal spanned by invariants is a combination of those with
invariant coefficients. -/
theorem mem_span_invariants (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {s : Set A} (hs : ∀ x ∈ s, x ∈ P.invariants) {a : A}
    (ha : a ∈ P.invariants) (has : a ∈ Ideal.span s) :
    a ∈ Submodule.span hP.invariantSubalgebra s := by
  rw [← P.reynolds_of_mem hμ ha]
  have hall : ∀ c : A, P.reynolds μ (c * a) ∈ Submodule.span hP.invariantSubalgebra s := by
    clear ha
    induction has using Submodule.span_induction with
    | mem x hx =>
      intro c
      rw [mul_comm, hP.reynolds_mul μ (hs x hx), mul_comm]
      exact Submodule.smul_mem _
        (⟨_, P.reynolds_mem_invariants hμ c⟩ : hP.invariantSubalgebra)
        (Submodule.subset_span hx)
    | zero => intro c; rw [mul_zero, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => intro c; rw [mul_add, map_add]; exact add_mem (hx c) (hy c)
    | smul d x _ hx => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hx (c * d)
  simpa using hall 1

end IsAlgebraCoaction

/-- An equivariant algebra map carries the invariant subalgebra onto that of a quotient. -/
theorem IsEquivariant.map_invariantSubalgebra {P : RightComodule k H A}
    {Q : RightComodule k H B} (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction)
    {f : A →ₐ[k] B} (hf : P.IsEquivariant Q f.toLinearMap) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (hsurj : Function.Surjective f) :
    hP.invariantSubalgebra.map f = hQ.invariantSubalgebra := by
  refine le_antisymm ?_ fun b hb ↦ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact hf.map_mem_invariants ha
  · obtain ⟨a, ha, rfl⟩ := hf.exists_invariant_preimage hμ hsurj (n := b) hb
    exact ⟨a, ha, rfl⟩

/-- An ideal spanned by a stable submodule is stable. -/
theorem isStable_ideal_span {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)
    {V : Submodule k A} (hV : P.IsStable V) :
    P.IsStable ((Ideal.span (V : Set A)).restrictScalars k) := by
  set J := (Ideal.span (V : Set A)).restrictScalars k
  intro a ha
  rw [Submodule.restrictScalars_mem] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy⟩ := hV x hx
    refine ⟨(Submodule.inclusion (p' := J) fun v hv ↦ Ideal.subset_span hv).rTensor H y, ?_⟩
    rw [← hy, ← LinearMap.rTensor_comp_apply]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul d x _ hx =>
    rw [smul_eq_mul, hP.coact_mul]
    obtain ⟨y, hy⟩ := hx
    rw [← hy]
    clear hy
    induction P.coact d using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [add_mul]; exact add_mem hu hv
    | tmul u c =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
      | tmul p e =>
        exact ⟨⟨u * p, Ideal.mul_mem_left (Ideal.span (V : Set A)) u p.2⟩ ⊗ₜ (c * e),
          by simp⟩

end RightComodule
