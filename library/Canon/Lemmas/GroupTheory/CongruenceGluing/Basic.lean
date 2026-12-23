/-
Finite quotients meeting peripheral subgroups in their p-th powers.
-/
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.End
import Mathlib.Data.Nat.Prime.Basic

/-!
# Finite quotients that cut peripheral subgroups in their `p`-th powers

For residual finiteness of a graph of groups one wants, vertex group by vertex group, finite
quotients that agree on the edge subgroups.  A group with a family of peripheral subgroups has
*power quotients* if for all large primes `p` there is a finite quotient whose kernel meets every
peripheral subgroup exactly in its `p`-th powers and which separates finitely many prescribed
elements from `1`, or from a peripheral subgroup.  The vertex groups of a graph of groups then
have compatible quotients at every large prime.

* `Group.HasPowerQuotients`: the property.
* `Group.HasPowerQuotients.conjugates`: it passes to all conjugates of the peripheral subgroups.
* `Group.HasPowerQuotients.comp`: it passes to a subfamily, or a reindexed one.
-/

namespace Group

variable {H : Type*} [Group H] {J : Type*}

/-- For all large primes `p` there are finite quotients of `H` whose kernels meet each `P j` in
the `p`-th powers of its elements and which separate prescribed elements from `1` and from the
`P j`. -/
def HasPowerQuotients (P : J → Subgroup H) : Prop :=
  ∀ (S : Finset H) (T : Finset (J × H)), 1 ∉ S → (∀ q ∈ T, q.2 ∉ P q.1) →
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ∃ K : Subgroup H, K.Normal ∧ K.FiniteIndex ∧
      (∀ j, ∀ x ∈ P j, x ∈ K ↔ ∃ y ∈ P j, y ^ p = x) ∧
      (∀ s ∈ S, s ∉ K) ∧ ∀ q ∈ T, q.2 ∉ K ⊔ P q.1

namespace HasPowerQuotients

variable {P : J → Subgroup H}

/-- Power quotients for a family are power quotients for every reindexed family. -/
theorem comp {J' : Type*} (h : HasPowerQuotients P) (σ : J' → J) :
    HasPowerQuotients (P ∘ σ) := by
  classical
  intro S T hS hT
  obtain ⟨N, hN⟩ := h S (T.image fun q => (σ q.1, q.2)) hS (by
    simp only [Finset.mem_image]
    rintro _ ⟨q, hq, rfl⟩
    exact hT q hq)
  refine ⟨N, fun p hp hNp => ?_⟩
  obtain ⟨K, hn, hf, hP, hKS, hKT⟩ := hN p hp hNp
  exact ⟨K, hn, hf, fun j => hP (σ j), hKS,
    fun q hq => hKT (σ q.1, q.2) (Finset.mem_image_of_mem _ hq)⟩

/-- Power quotients for a family are power quotients for all the conjugates of its members. -/
theorem conjugates (h : HasPowerQuotients P) :
    HasPowerQuotients fun q : J × H => (P q.1).map (MulAut.conj q.2).toMonoidHom := by
  classical
  intro S T hS hT
  obtain ⟨N, hN⟩ := h S (T.image fun q => (q.1.1, q.1.2⁻¹ * q.2 * q.1.2)) hS (by
    simp only [Finset.mem_image]
    rintro _ ⟨q, hq, rfl⟩ hmem
    exact hT q hq ⟨_, hmem, by simp [mul_assoc]⟩)
  refine ⟨N, fun p hp hNp => ?_⟩
  obtain ⟨K, hn, hf, hP, hKS, hKT⟩ := hN p hp hNp
  refine ⟨K, hn, hf, ?_, hKS, fun q hq hmem => ?_⟩
  · rintro ⟨j, g⟩ _ ⟨x, hx, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · intro hK
      obtain ⟨y, hy, hyx⟩ := (hP j x hx).1 (by simpa [mul_assoc] using hn.conj_mem _ hK g⁻¹)
      exact ⟨g * y * g⁻¹, ⟨y, hy, rfl⟩, by rw [conj_pow, hyx]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
      refine hn.conj_mem _ ((hP j x hx).2 ⟨y, hy, ?_⟩) g
      simpa [conj_pow] using hyx
  · obtain ⟨k, hk, _, ⟨y, hy, rfl⟩, hky⟩ := Subgroup.mem_sup_of_normal_left.1 hmem
    refine hKT (q.1.1, q.1.2⁻¹ * q.2 * q.1.2) (Finset.mem_image_of_mem _ hq)
      (Subgroup.mem_sup_of_normal_left.2
        ⟨q.1.2⁻¹ * k * q.1.2, by simpa using hn.conj_mem _ hk q.1.2⁻¹, y, hy, ?_⟩)
    simp [← hky, mul_assoc]

end HasPowerQuotients

end Group
