/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.SUnCentraliser
import Canon.Lemmas.FurtherProofs.TwistedModuli.AdjointSections
import Canon.Lemmas.FurtherProofs.TwistedModuli.TwistedBundles

/-!
# Frames of the homomorphisms between two flat bundles

The homomorphisms between two bundles with the same holonomy around a point are the sections of a
flat bundle on the closed surface, so they have frames with poles of bounded order in one orbit.

## Main results

* `TwistedModuli.exists_forall_isFlatHom`: the homomorphisms are sections of a flat bundle.
* `TwistedModuli.exists_isFlatHom_span_eq_top`: frames.
-/

noncomputable section

open Matrix UpperHalfPlane FlatConnection UnitaryBundles QuantumRep.SUn
open FurtherProofs.LaszloSection FurtherTheory.Faithful
open LowDimensionalTopology.TwistedHodge (RelatorGroup)
open scoped MatrixGroups Kronecker

namespace TwistedModuli

variable {g n : ℕ} [NeZero n]

/-- The central elements of `SU(n)` are scalar matrices. -/
theorem exists_eq_smul_one_of_mem_center {k : specialUnitaryGroup (Fin n) ℂ}
    (hk : k ∈ Subgroup.center (specialUnitaryGroup (Fin n) ℂ)) :
    ∃ c : ℂ, c * star c = 1 ∧ k.1 = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hn : 0 < n := Nat.pos_of_neZero n
  have h1 := eq_smul_one_of_commute_unitary hn (P := k.1) fun U hU => by
    obtain ⟨c, hc, hcU⟩ := exists_smul_mem_specialUnitaryGroup hn hU
    have h1 := congrArg Subtype.val (Subgroup.mem_center_iff.1 hk ⟨_, hcU⟩)
    rw [Submonoid.coe_mul, Submonoid.coe_mul, smul_mul_assoc, mul_smul_comm] at h1
    exact smul_right_injective _ hc h1
  refine ⟨_, ?_, h1⟩
  have h2 := mem_unitaryGroup_iff.1 k.2.1
  rw [h1, star_smul, star_one, smul_mul_smul_comm, mul_one] at h2
  simpa using congrFun (congrFun h2 ⟨0, hn⟩) ⟨0, hn⟩

variable {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {D : Set ℍ}

/-- The homomorphisms between two bundles are the sections of a flat bundle on the surface. -/
theorem exists_forall_isFlatHom (j : RelatorGroup g →* SL(2, ℝ))
    (ρ₀ ρ : centralHolonomyVariety g _ ζ) :
    ∃ σ : RelatorGroup g →* specialUnitaryGroup (Fin (n * n)) ℂ, ∀ (D : Set ℍ) k A,
      IsPolarFrame j D σ k A → ∀ l, IsFlatHom j ρ₀ ρ fun z : {z // z ∉ D} =>
        of fun a b => A z (finProdFinEquiv (a, b)) l := by
  obtain ⟨c, hc, hζ⟩ := exists_eq_smul_one_of_mem_center ζ.2
  obtain ⟨κ, hκ⟩ := exists_tensor_conj hζ hζ hc ρ ρ₀ finProdFinEquiv
  refine ⟨surfaceHom κ, fun D k A hA l => ⟨fun a b => ⟨k, hA.hasPoles _ l⟩, fun x z z' hz => ?_⟩⟩
  have h1 := hA.apply_smul (.of x) z
  rw [hz, surfaceHom_of, hκ] at h1
  rw [h1]
  refine (congrArg (· * (ρ₀.1 (some x)).1) (of_reindex_kronecker_mul _ _ _ _ _)).trans ?_
  rw [mul_assoc, mem_unitaryGroup_iff'.1 (ρ₀.1 (some x)).2.1, mul_one]

omit [NeZero n] in
/-- The columns of a matrix with determinant one are a basis of the matrices. -/
theorem span_eq_top_of_det_eq_one {A : Matrix (Fin (n * n)) (Fin (n * n)) ℂ} (hA : A.det = 1) :
    Submodule.span ℂ (Set.range fun l => of fun a b : Fin n => A (finProdFinEquiv (a, b)) l) =
      ⊤ := by
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Fin (n * n) → ℂ :=
    { toFun := fun M p => M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : (fun l => f (of fun a b => A (finProdFinEquiv (a, b)) l)) = A.col :=
    funext fun l => funext fun p => congrArg (A · l) (finProdFinEquiv.apply_symm_apply p)
  have h2 := linearIndependent_cols_of_det_ne_zero (hA.trans_ne one_ne_zero)
  rw [← h1] at h2
  exact (LinearIndependent.of_comp f h2).span_eq_top_of_card_eq_finrank'
    (by simp [Module.finrank_matrix])

/-- **Frames of the homomorphisms** between two bundles. -/
theorem exists_isFlatHom_span_eq_top (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hD : D.Nonempty)
    (hDh : ∀ γ z, mirrorHom h γ • z ∈ D ↔ z ∈ D) (ρ₀ ρ : centralHolonomyVariety g _ ζ) :
    ∃ f : Fin (n * n) → {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ,
      (∀ l, IsFlatHom (mirrorHom h) ρ₀ ρ (f l)) ∧
        ∀ z, Submodule.span ℂ (Set.range fun l => f l z) = ⊤ := by
  obtain ⟨σ, hσ⟩ := exists_forall_isFlatHom (mirrorHom h) ρ₀ ρ
  obtain ⟨k, A, hA, -⟩ := exists_isPolarFrame hg hh hD hDh σ
  exact ⟨_, hσ D k _ (hA σ), fun z => span_eq_top_of_det_eq_one ((hA σ).det_eq_one z z.2)⟩

end TwistedModuli
