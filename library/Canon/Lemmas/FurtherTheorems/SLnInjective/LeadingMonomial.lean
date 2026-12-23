/-
Leading monomials in a quantum torus over a commutative ring.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Order.Interval.Set.Basic

/-!
# Leading monomials

Let the exponents of a quantum torus form a partially ordered group.  An element has the leading
exponent `k` if it is an invertible multiple of the monomial `e k` plus monomials with smaller
exponents.  Leading exponents add under multiplication.

## Main definitions

* `FurtherTheorems.SLnInjective.exponentsIn A`: the elements with exponents in `A`.
* `FurtherTheorems.SLnInjective.HasLead k x`: `x` has the leading exponent `k`.

## Main results

* `FurtherTheorems.SLnInjective.HasLead.mul`: leading exponents add.
* `FurtherTheorems.SLnInjective.HasLead.isUnit_repr`, `FurtherTheorems.SLnInjective.repr_eq_zero`: the
  coefficients.
-/

open Set Skein
open scoped Pointwise

namespace FurtherTheorems.SLnInjective

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The elements of the quantum torus with exponents in `A`. -/
def exponentsIn (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (A : Set Λ) : Submodule R (QuantumTorus R q ω) :=
  Submodule.span R (QuantumTorus.e q ω '' A)

/-- A monomial has its exponent. -/
theorem e_mem_exponentsIn {A : Set Λ} {k : Λ} (h : k ∈ A) :
    QuantumTorus.e q ω k ∈ exponentsIn q ω A :=
  Submodule.subset_span ⟨k, h, rfl⟩

/-- More exponents are allowed in a larger set. -/
theorem exponentsIn_mono {A B : Set Λ} (h : A ⊆ B) : exponentsIn q ω A ≤ exponentsIn q ω B :=
  Submodule.span_mono (image_mono h)

/-- The exponents of a product are sums of exponents. -/
theorem mul_mem_exponentsIn {A B C : Set Λ} (h : A + B ⊆ C) {x y : QuantumTorus R q ω}
    (hx : x ∈ exponentsIn q ω A) (hy : y ∈ exponentsIn q ω B) : x * y ∈ exponentsIn q ω C := by
  have hxy : x * y ∈ exponentsIn q ω A * exponentsIn q ω B := Submodule.mul_mem_mul hx hy
  rw [exponentsIn, exponentsIn, Submodule.span_mul_span] at hxy
  refine Submodule.span_le.2 ?_ hxy
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  simp only [QuantumTorus.e_mul_e]
  exact Submodule.smul_mem _ _ (e_mem_exponentsIn (h (add_mem_add ha hb)))

/-- The coefficient of an element vanishes at exponents which it does not have. -/
theorem repr_eq_zero {A : Set Λ} {x : QuantumTorus R q ω} (hx : x ∈ exponentsIn q ω A) {l : Λ}
    (hl : l ∉ A) : (QuantumTorus.basis q ω).repr x l = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [← QuantumTorus.basis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    rintro rfl
    exact hl ha
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

variable [PartialOrder Λ]

/-- The element `x` has the leading exponent `k`: it is an invertible multiple of the monomial `e k`
plus monomials with smaller exponents. -/
def HasLead (k : Λ) (x : QuantumTorus R q ω) : Prop :=
  ∃ u : Rˣ, x - (u : R) • QuantumTorus.e q ω k ∈ exponentsIn q ω (Iio k)

/-- An invertible multiple of a monomial has the exponent of the monomial. -/
theorem hasLead_smul_e (u : Rˣ) (k : Λ) : HasLead k ((u : R) • QuantumTorus.e q ω k) :=
  ⟨u, by simp⟩

/-- A monomial has its exponent as leading exponent. -/
theorem hasLead_e (k : Λ) : HasLead k (QuantumTorus.e q ω k) :=
  ⟨1, by simp⟩

namespace HasLead

variable {k l : Λ} {x y : QuantumTorus R q ω}

/-- All exponents are at most the leading one. -/
theorem mem_exponentsIn (h : HasLead k x) : x ∈ exponentsIn q ω (Iic k) := by
  obtain ⟨u, hu⟩ := h
  rw [← sub_add_cancel x ((u : R) • QuantumTorus.e q ω k)]
  exact add_mem (exponentsIn_mono Iio_subset_Iic_self hu)
    (Submodule.smul_mem _ _ (e_mem_exponentsIn (mem_Iic.2 le_rfl)))

/-- Adding smaller monomials keeps the leading exponent. -/
theorem add (h : HasLead k x) (hy : y ∈ exponentsIn q ω (Iio k)) : HasLead k (x + y) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, by rw [add_sub_right_comm]; exact add_mem hu hy⟩

/-- Invertible multiples keep the leading exponent. -/
theorem smul (h : HasLead k x) (c : Rˣ) : HasLead k ((c : R) • x) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨c * u, ?_⟩
  rw [Units.val_mul, mul_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ hu

/-- The coefficient at the leading exponent is invertible. -/
theorem isUnit_repr (h : HasLead k x) : IsUnit ((QuantumTorus.basis q ω).repr x k) := by
  obtain ⟨u, hu⟩ := h
  have := repr_eq_zero hu (lt_irrefl k)
  rw [map_sub, map_smul, ← QuantumTorus.basis_apply, Module.Basis.repr_self, Finsupp.sub_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at this
  exact this ▸ u.isUnit

/-- The coefficients vanish at the exponents which are not below the leading one. -/
theorem le_of_repr_ne_zero (h : HasLead k x) (hl : (QuantumTorus.basis q ω).repr x l ≠ 0) :
    l ≤ k :=
  by_contra fun hk => hl (repr_eq_zero h.mem_exponentsIn hk)

variable [IsOrderedAddMonoid Λ]

/-- **Leading exponents add under multiplication.** -/
theorem mul (hx : HasLead k x) (hy : HasLead l y) : HasLead (k + l) (x * y) := by
  have hy' := hy.mem_exponentsIn
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨u * v * q ^ ω k l, ?_⟩
  have key : x * y - ((u * v * q ^ ω k l : Rˣ) : R) • QuantumTorus.e q ω (k + l) =
      (x - (u : R) • QuantumTorus.e q ω k) * y +
        (u : R) • (QuantumTorus.e q ω k * (y - (v : R) • QuantumTorus.e q ω l)) := by
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, QuantumTorus.e_mul_e,
      smul_smul, Units.val_mul, mul_assoc]
    abel
  rw [key]
  refine add_mem (mul_mem_exponentsIn ?_ hu hy') (Submodule.smul_mem _ _
    (mul_mem_exponentsIn ?_ (e_mem_exponentsIn (A := {k}) rfl) hv))
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_lt_add_of_lt_of_le ha hb
  · rintro _ ⟨a, rfl, b, hb, rfl⟩
    exact add_lt_add_right hb a

end HasLead

end FurtherTheorems.SLnInjective
