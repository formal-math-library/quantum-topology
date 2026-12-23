/-
Torsion in the quotient of a product of algebras by its twisted commutators.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Trace

/-!
# Twisted cocentres of products

Lemmas only: let `θ` be an endomorphism of an algebra `A` that is a product of blocks.  Up to twisted
commutators only the blocks count that `θ` keeps, and `A` has no torsion modulo twisted commutators
if these blocks have none.

## Main result

* `FurtherNotions.TorusCentre.mem_twistedCommutators_of_blocks`
-/

open StatementNotions.GenusOne

namespace FurtherNotions.TorusCentre

variable {S A ι : Type*} [CommRing S] [Ring A] [Algebra S A] {θ : A →+* A}

/-- Multiples of twisted commutators by a central element that `θ` fixes. -/
theorem mul_mem_twistedCommutators {e : A} (he : ∀ a, e * a = a * e) (hθ : θ e = e) {x : A}
    (hx : x ∈ twistedCommutators S θ) : e * x ∈ twistedCommutators S θ := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨⟨a, b⟩, rfl⟩ := h
    refine Submodule.subset_span ⟨(e * a, b), ?_⟩
    simp only [map_mul, hθ, mul_sub, mul_assoc]
    rw [← mul_assoc b, ← he, mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- **Torsion modulo twisted commutators can be tested on the blocks that `θ` keeps.** -/
theorem mem_twistedCommutators_of_blocks [Fintype ι] {e : ι → A} (he : ∀ i a, e i * a = a * e i)
    (he1 : ∑ i, e i = 1) {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Algebra S (B i)]
    (π : ∀ i, A →ₐ[S] B i) (hπ : ∀ i, Function.Surjective (π i))
    (hker : ∀ i a, π i a = 0 → e i * a = 0) {r : S}
    (h : ∀ i, (∃ f : A, (∀ a, f * a = a * f) ∧ θ f * e i = e i ∧ f * e i = 0) ∨
      θ (e i) = e i ∧ ∃ η : B i →+* B i, (∀ a, π i (θ a) = η (π i a)) ∧
        ∀ b, r • b ∈ twistedCommutators S η → b ∈ twistedCommutators S η) {x : A}
    (hx : r • x ∈ twistedCommutators S θ) : x ∈ twistedCommutators S θ := by
  have hsum : x = ∑ i, e i * x := by rw [← Finset.sum_mul, he1, one_mul]
  rw [hsum]
  refine sum_mem fun i _ => ?_
  obtain ⟨f, hf, h1, h0⟩ | ⟨hi, η, hη, hB⟩ := h i
  · refine Submodule.subset_span ⟨(f, e i * x), ?_⟩
    simp only
    rw [← mul_assoc, h1, ← hf, ← mul_assoc, h0, zero_mul, sub_zero]
  · have key : (twistedCommutators S θ).map (π i).toLinearMap = twistedCommutators S η := by
      refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
        (Submodule.span_le.2 ?_)
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        exact Submodule.subset_span ⟨(π i a, π i b), by simp [hη]⟩
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        obtain ⟨a, rfl⟩ := hπ i a
        obtain ⟨b, rfl⟩ := hπ i b
        exact ⟨_, Submodule.subset_span ⟨(a, b), rfl⟩, by simp [hη]⟩
    have hmem : π i x ∈ twistedCommutators S η := by
      refine hB _ ?_
      rw [← map_smul, ← key]
      exact ⟨_, hx, rfl⟩
    rw [← key] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    have h0 : e i * (x - y) = 0 := hker i _ (by rw [map_sub, sub_eq_zero]; exact hyx.symm)
    rw [mul_sub, sub_eq_zero] at h0
    rw [h0]
    exact mul_mem_twistedCommutators (he i) hi hy

end FurtherNotions.TorusCentre
