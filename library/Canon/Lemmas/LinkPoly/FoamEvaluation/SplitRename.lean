/-
Isomorphisms of the state spaces of webs whose cuts are renamed into one another.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebSplitStep
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenameMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneRenamed

/-!
# Webs equal up to cuts and renaming

When cutting the segments of two webs gives webs renamed into each other, the state spaces of the
two are isomorphic: cut, rename and remove the cuts.  The isomorphism keeps the degrees and
commutes with the maps of membranes.

* `GlFoam.splitRenameEquiv`: the isomorphism.
* `GlFoam.map_part_splitRenameEquiv`: it keeps the degrees.
* `GlFoam.foamMap_membrane_splitRenameEquiv`: it commutes with membranes.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open StateSpace

variable {N : ℕ} {π : ℝ × ℝ ≃ ℝ × ℝ} {κ κ' : ℝ × ℝ → ℝ × ℝ → ℕ}

/-- The isomorphism of a renaming of cut webs, between the webs without the cuts. -/
noncomputable def splitRenameEquiv {Γ Δ : PlaneWeb} (hΓ : IsDualWeb N (Γ.split κ))
    (hΔ : IsDualWeb N (Δ.split κ')) (h : PlaneWeb.IsRenaming π (Γ.split κ) (Δ.split κ')) :
    StateSpace N ℤ Γ ≃ₗ[SymPoly N ℤ] StateSpace N ℤ Δ :=
  ((PlaneWeb.isSubdivision_split (Γ := Γ) (κ := κ)).stateSpaceEquiv (N := N) (k := ℤ)).trans
    ((renameEquiv hΓ hΔ h).trans
      ((PlaneWeb.isSubdivision_split (Γ := Δ) (κ := κ')).stateSpaceEquiv (N := N) (k := ℤ)).symm)

/-- The isomorphism keeps the degrees. -/
theorem map_part_splitRenameEquiv {Γ Δ : PlaneWeb} (hΓ : IsDualWeb N (Γ.split κ))
    (hΔ : IsDualWeb N (Δ.split κ')) (h : PlaneWeb.IsRenaming π (Γ.split κ) (Δ.split κ')) (j : ℤ) :
    (part N ℤ Γ j).map ((splitRenameEquiv hΓ hΔ h).toLinearMap.restrictScalars ℤ) =
      part N ℤ Δ j := by
  have key : ∀ x, splitRenameEquiv hΓ hΔ h x ∈ part N ℤ Δ j ↔ x ∈ part N ℤ Γ j := fun x => by
    rw [← (PlaneWeb.isSubdivision_split (Γ := Γ) (κ := κ)).stateSpaceEquiv_mem_part_iff x j,
      ← (PlaneWeb.isSubdivision_split (Γ := Δ) (κ := κ')).stateSpaceEquiv_mem_part_iff _ j,
      splitRenameEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, ← map_part_renameEquiv hΓ hΔ h j]
    exact ⟨fun ⟨y, hy, e⟩ => (renameEquiv hΓ hΔ h).injective e ▸ hy,
      fun hx => ⟨_, hx, rfl⟩⟩
  ext y
  obtain ⟨x, rfl⟩ := (splitRenameEquiv hΓ hΔ h).surjective y
  rw [key]
  exact ⟨fun ⟨z, hz, e⟩ => (splitRenameEquiv hΓ hΔ h).injective e ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩

/-- **Naturality.**  The isomorphisms commute with the membranes of steps round renamed
quadrilaterals whose sides are not cut. -/
theorem foamMap_membrane_splitRenameEquiv {Γ₀ Γ₁ Δ₀ Δ₁ : PlaneWeb} {P Q : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep Γ₀ Γ₁ P) (hs' : IsSquareStep Δ₀ Δ₁ Q)
    (hκ : ∀ j, κ (P j) (P (j + 1)) = 0 ∧ κ (P (j + 1)) (P j) = 0)
    (hκ' : ∀ j, κ' (Q j) (Q (j + 1)) = 0 ∧ κ' (Q (j + 1)) (Q j) = 0)
    (halong : ∃ k x, unionTail Γ₀ Γ₁ x = P k ∧ unionHead Γ₀ Γ₁ x = P (k + 1))
    (hagainst : ∃ k x, unionTail Γ₀ Γ₁ x = P (k + 1) ∧ unionHead Γ₀ Γ₁ x = P k)
    (halong' : ∃ k x, unionTail Δ₀ Δ₁ x = Q k ∧ unionHead Δ₀ Δ₁ x = Q (k + 1))
    (hagainst' : ∃ k x, unionTail Δ₀ Δ₁ x = Q (k + 1) ∧ unionHead Δ₀ Δ₁ x = Q k)
    (hΓ₀ : IsDualWeb N (Γ₀.split κ)) (hΔ₀ : IsDualWeb N (Δ₀.split κ'))
    (hΓ₁ : IsDualWeb N (Γ₁.split κ)) (hΔ₁ : IsDualWeb N (Δ₁.split κ'))
    (h₀ : PlaneWeb.IsRenaming π (Γ₀.split κ) (Δ₀.split κ'))
    (h₁ : PlaneWeb.IsRenaming π (Γ₁.split κ) (Δ₁.split κ'))
    (hQ : ∀ j, π (P j) = Q j) (hC : π (quadCentre P) = quadCentre Q)
    (hturn : ∀ j, 0 < det2 (P (j + 1) - P j) (quadCentre P - P j) ↔
      0 < det2 (Q (j + 1) - Q j) (quadCentre Q - Q j)) :
    (foamMap N ℤ (FoamBetween.membrane hs')).comp (splitRenameEquiv hΓ₀ hΔ₀ h₀).toLinearMap =
      (splitRenameEquiv hΓ₁ hΔ₁ h₁).toLinearMap.comp
        (foamMap N ℤ (FoamBetween.membrane hs)) := by
  have hP := (PlaneWeb.isSubdivision_split (Γ := Γ₀) (κ := κ)).foamMap_membrane_comm
    (N := N) (k := ℤ) (PlaneWeb.isSubdivision_split (Γ := Γ₁) (κ := κ)) hs (hs.split hκ)
    halong hagainst
  have hQ' := (PlaneWeb.isSubdivision_split (Γ := Δ₀) (κ := κ')).foamMap_membrane_comm
    (N := N) (k := ℤ) (PlaneWeb.isSubdivision_split (Γ := Δ₁) (κ := κ')) hs' (hs'.split hκ')
    halong' hagainst'
  have hR := foamMap_comp_renameEquiv hΓ₀ hΓ₁ hΔ₀ hΔ₁ h₀ h₁ _ _
    (isRenamed_membrane (hs.split hκ) (hs'.split hκ') h₀ h₁ hQ hC hturn)
  refine LinearMap.ext fun x => ?_
  have e₁ := LinearMap.congr_fun hP x
  have e₂ := LinearMap.congr_fun hR
    ((PlaneWeb.isSubdivision_split (Γ := Γ₀) (κ := κ)).stateSpaceEquiv (N := N) (k := ℤ) x)
  have e₃ := LinearMap.congr_fun hQ' (splitRenameEquiv hΓ₀ hΔ₀ h₀ x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, splitRenameEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at e₁ e₂ e₃ ⊢
  rw [← e₁, ← e₂, e₃, LinearEquiv.symm_apply_apply]

end GlFoam
