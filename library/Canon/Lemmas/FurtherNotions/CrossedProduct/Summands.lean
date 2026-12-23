/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Tensor
import Canon.Lemmas.FurtherNotions.CrossedProduct.InvariantFunctions
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Representations as summands of multiples of the translations

Every continuous matrix representation of a compact group is a direct summand of a multiple of
the translations of any invariant space of functions that contains its matrix entries: the
columns of the representation, as functions on the group, give the inclusion.

## Main results

* `FurtherNotions.CrossedProduct.InvariantSpace.exists_carries`: the entries of a representation lie
  in an invariant space.
* `FurtherNotions.CrossedProduct.InvariantSpace.exists_summand`: the representation is a summand.
-/

open MeasureTheory KTheory KTheory.AlgAction Matrix
open scoped ComplexConjugate Kronecker ComplexOrder

noncomputable section

namespace FurtherNotions.CrossedProduct.InvariantSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {μ : Type*} [Fintype μ]
  [DecidableEq μ]

/-- The entries of the representation are functions in the space. -/
def Carries (V : InvariantSpace G) (θ : G →* Matrix μ μ ℂ) : Prop :=
  ∀ a b, ∃ φ ∈ V.1, ∀ t, φ t = θ t a b

/-- A larger space contains the entries too. -/
theorem Carries.mono {V V' : InvariantSpace G} {θ : G →* Matrix μ μ ℂ} (h : V.Carries θ)
    (hV : V ≤ V') : V'.Carries θ := fun a b =>
  let ⟨φ, hφ, h⟩ := h a b
  ⟨φ, hV hφ, h⟩

/-- The entries of a continuous representation lie in an invariant space. -/
theorem exists_carries {θ : G →* Matrix μ μ ℂ} (hθ : Continuous θ) :
    ∃ V : InvariantSpace G, V.Carries θ := by
  let c : μ × μ → C(G, ℂ) := fun p => ⟨fun t => θ t p.1 p.2, hθ.matrix_elem p.1 p.2⟩
  refine ⟨⟨Submodule.span ℂ (Set.range c), FiniteDimensional.span_of_finite ℂ (Set.finite_range c),
    fun g φ hφ => ?_⟩, fun a b => ⟨c (a, b), Submodule.subset_span ⟨_, rfl⟩, fun t => rfl⟩⟩
  induction hφ using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨p, rfl⟩ := h
    have h : translate g (c p) = ∑ k, θ g k p.2 • c (p.1, k) := by
      ext t
      simp [c, map_mul, Matrix.mul_apply, mul_comm]
    rw [h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add φ ψ _ _ hφ hψ => exact Submodule.add_mem _ hφ hψ
  | smul z φ _ hφ => exact Submodule.smul_mem _ z hφ

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {V : InvariantSpace G}
  {θ : G →* Matrix μ μ ℂ}

/-- **A continuous representation is a direct summand** of a multiple of the translations of an
invariant space that contains its entries. -/
theorem exists_summand (h : V.Carries θ) :
    ∃ (i : Matrix (μ × Fin V.dim) μ ℂ) (q : Matrix μ (μ × Fin V.dim) ℂ), q * i = 1 ∧
      (∀ g, tensorRep (1 : G →* Matrix μ μ ℂ) V.rep g * i = i * θ g) ∧
        ∀ g, θ g * q = q * tensorRep (1 : G →* Matrix μ μ ℂ) V.rep g := by
  let i : Matrix (μ × Fin V.dim) μ ℂ :=
    Matrix.of fun x b => ∫ s, conj (V.basis x.2 s) * θ s x.1 b ∂probHaar G
  have hi : ∀ a b t, θ t a b = ∑ k, i (a, k) b * V.basis k t := fun a b t => by
    obtain ⟨φ, hφ, h⟩ := h a b
    have h' := V.apply_eq_sum hφ t
    simp only [h] at h'
    exact h'
  have hπ : ∀ g, tensorRep (1 : G →* Matrix μ μ ℂ) V.rep g * i = i * θ g := fun g => by
    ext ⟨a, k⟩ b
    have hl : ∀ k, (tensorRep (1 : G →* Matrix μ μ ℂ) V.rep g * i) (a, k) b =
        ∑ l, V.rep g k l * i (a, l) b := fun k => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a
        (fun c _ hc => Finset.sum_eq_zero fun l _ => by simp [hc.symm]) (by simp)]
      simp
    rw [hl]
    refine congrFun (V.eq_of_sum_basis (c := fun k => ∑ l, V.rep g k l * i (a, l) b)
      (d := fun k => (i * θ g) (a, k) b) fun t => ?_) k
    have h₁ : ∑ k, (∑ l, V.rep g k l * i (a, l) b) * V.basis k t = θ (t * g) a b := by
      rw [hi a b (t * g)]
      simp only [V.basis_mul_eq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h₂ : ∑ k, (i * θ g) (a, k) b * V.basis k t = θ (t * g) a b := by
      rw [map_mul, Matrix.mul_apply]
      simp only [hi a _ t, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h₁, h₂]
  have hinj : Function.Injective i.mulVec := by
    refine Function.LeftInverse.injective
      (g := (Matrix.of fun (b : μ) (x : μ × Fin V.dim) =>
        if b = x.1 then V.basis x.2 1 else 0 : Matrix μ (μ × Fin V.dim) ℂ).mulVec) fun v => ?_
    have h : (Matrix.of fun (b : μ) (x : μ × Fin V.dim) =>
        if b = x.1 then V.basis x.2 1 else 0 : Matrix μ (μ × Fin V.dim) ℂ) * i = 1 := by
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a
        (fun c _ hc => Finset.sum_eq_zero fun l _ => by simp [hc.symm]) (by simp)]
      rw [← map_one θ, hi a b 1]
      exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  obtain ⟨w, hw⟩ := (Matrix.PosDef.conjTranspose_mul_self i hinj).isUnit
  have hstar : ∀ g, (tensorRep (1 : G →* Matrix μ μ ℂ) V.rep g⁻¹)ᴴ =
      tensorRep (1 : G →* Matrix μ μ ℂ) V.rep g := fun g => by
    rw [tensorRep_apply, tensorRep_apply, conjTranspose_kronecker, V.rep_inv,
      conjTranspose_conjTranspose, MonoidHom.one_apply, MonoidHom.one_apply, conjTranspose_one]
  have h₁ : ∀ g, iᴴ * tensorRep (1 : G →* Matrix μ μ ℂ) V.rep g = (θ g⁻¹)ᴴ * iᴴ := fun g => by
    have h := congrArg conjTranspose (hπ g⁻¹)
    rwa [conjTranspose_mul, conjTranspose_mul, hstar] at h
  have h₂ : ∀ g, (w : Matrix μ μ ℂ) * θ g = (θ g⁻¹)ᴴ * w := fun g => by
    rw [hw, Matrix.mul_assoc, ← hπ, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc]
  refine ⟨i, (↑w⁻¹ : Matrix μ μ ℂ) * iᴴ, ?_, hπ, fun g => ?_⟩
  · rw [Matrix.mul_assoc, ← hw, Units.inv_mul]
  · rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    rw [← Units.mul_left_inj w, ← Units.mul_right_inj w]
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.mul_inv_cancel_left, h₂]

end FurtherNotions.CrossedProduct.InvariantSpace
