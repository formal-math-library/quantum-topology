/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KacMoody.TwoCategory
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The bubble parameters that are compatible with a matrix

The units `c lam i` of `KacMoody.IsBubbleCompatible` are determined by their values at one weight of
each class modulo the root lattice.  When the simple roots are linearly independent, these values
can be prescribed.

## Main result

* `KacMoody.existsUnique_isBubbleCompatible`.
-/

open Submodule (span)

namespace KacMoody

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- `KacMoody.IsBubbleCompatible` leaves exactly one choice for each class of weights modulo the
root lattice: for linearly independent simple roots and units `t_ij`, the values at representatives
`s q` of the classes can be prescribed, and determine all others. -/
theorem existsUnique_isBubbleCompatible (hα : LinearIndependent ℤ α)
    (hQ : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-h i (α j)).toNat)))
    {s : X ⧸ span ℤ (Set.range α) → X} (hs : ∀ q, Submodule.Quotient.mk (s q) = q)
    (a : X ⧸ span ℤ (Set.range α) → I → kˣ) :
    ∃! c : X → I → kˣ, IsBubbleCompatible α h Q c ∧ ∀ q, c (s q) = a q := by
  classical
  let t : I → I → kˣ := fun i j => if hij : i = j then 1 else (hQ i j hij).unit
  have ht : ∀ c : X → I → kˣ, IsBubbleCompatible α h Q c ↔
      ∀ mu i j, c (mu + α j) i = t i j * c mu i := fun c => by
    refine ⟨fun hc mu i j => ?_, fun hc => ⟨fun mu i => by simp [hc, t], fun mu i j hij => ?_⟩⟩
    · by_cases hij : i = j
      · subst hij
        simp [hc.1, t]
      · exact Units.ext ((hc.2 mu i j hij).trans (by simp [t, hij]))
    · simp [hc, t, hij]
  let ψ : I → span ℤ (Set.range α) →ₗ[ℤ] Additive kˣ := fun i =>
    Finsupp.linearCombination ℤ (fun j => Additive.ofMul (t i j)) ∘ₗ hα.repr
  have hψ : ∀ i j (hj : α j ∈ span ℤ (Set.range α)), ψ i ⟨α j, hj⟩ = Additive.ofMul (t i j) :=
    fun i j hj => by simp [ψ, hα.repr_eq_single j ⟨α j, hj⟩ rfl]
  have hr : ∀ mu, mu - s (Submodule.Quotient.mk mu) ∈ span ℤ (Set.range α) := fun mu =>
    (Submodule.Quotient.eq _).1 (hs _).symm
  have hj : ∀ j, α j ∈ span ℤ (Set.range α) := fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨fun mu i => (ψ i ⟨_, hr mu⟩).toMul * a (Submodule.Quotient.mk mu) i,
    ⟨(ht _).2 fun mu i j => ?_, fun q => funext fun i => ?_⟩, fun c ⟨hc, hca⟩ => ?_⟩
  · have hq : (Submodule.Quotient.mk (mu + α j) : X ⧸ span ℤ (Set.range α)) =
        Submodule.Quotient.mk mu := (Submodule.Quotient.eq _).2 (by simpa using hj j)
    have e : (⟨_, hr (mu + α j)⟩ : span ℤ (Set.range α)) = ⟨α j, hj j⟩ + ⟨_, hr mu⟩ :=
      Subtype.ext (by simp only [hq, Submodule.coe_add]; abel)
    rw [e, map_add, hψ, toMul_add, toMul_ofMul, hq, mul_assoc]
  · have e : (⟨_, hr (s q)⟩ : span ℤ (Set.range α)) = 0 := Subtype.ext (by simp [hs])
    beta_reduce
    rw [e, map_zero, toMul_zero, one_mul, hs]
  · have key : ∀ i, ∀ x ∈ AddSubgroup.closure (Set.range α), ∃ hx, ∀ mu,
        c (mu + x) i = (ψ i ⟨x, hx⟩).toMul * c mu i := fun i x hx => by
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact ⟨hj j, fun mu => by rw [(ht c).1 hc, hψ, toMul_ofMul]⟩
      | zero => exact ⟨zero_mem _, fun mu => by
          rw [add_zero, show (⟨0, zero_mem _⟩ : span ℤ (Set.range α)) = 0 from rfl, map_zero,
            toMul_zero, one_mul]⟩
      | add x y _ _ hx hy =>
        obtain ⟨hx, hx'⟩ := hx
        obtain ⟨hy, hy'⟩ := hy
        exact ⟨add_mem hx hy, fun mu => by
          rw [← add_assoc, hy', hx', show (⟨x + y, add_mem hx hy⟩ : span ℤ (Set.range α)) =
            ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, toMul_add, mul_left_comm, mul_assoc]⟩
      | neg x _ hx =>
        obtain ⟨hx, hx'⟩ := hx
        exact ⟨neg_mem hx, fun mu => by
          have := hx' (mu + -x)
          rw [neg_add_cancel_right] at this
          rw [this, show (⟨-x, neg_mem hx⟩ : span ℤ (Set.range α)) = -⟨x, hx⟩ from rfl, map_neg,
            toMul_neg, inv_mul_cancel_left]⟩
    refine funext fun mu => funext fun i => ?_
    obtain ⟨hx, h⟩ := key i _ (by simpa [← Submodule.span_int_eq_addSubgroupClosure] using hr mu)
    simpa [hca] using h (s (Submodule.Quotient.mk mu))

end KacMoody
