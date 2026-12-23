/-
Foams moved to webs with the same segments.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenameMap

/-!
# Foams between webs with the same segments

Two webs with the same directed segments and thicknesses differ in the numbering of their segments
alone, so they are renamings of one another along the identity of the plane, and a foam between
two such webs is a foam between the two others, with the same triangles and decorations.  Its map
is the map of the first foam conjugated by the renamings, and it is realised by the same pieces.

* `FloerLinks.Retarget.isRenaming_refl`: webs with the same segments.
* `FloerLinks.Retarget.retarget`: the foam between the other webs.
* `FloerLinks.Retarget.foamMap_retarget`: its map.
* `FloerLinks.Retarget.isRealizedBy_retarget`: its pieces.
-/

open GlFoam GlFoam.Triangulation FoamCat

namespace FloerLinks.Retarget

variable {Γ Γ' Δ Δ' : PlaneWeb}

/-- Webs with the same directed segments and thicknesses are renamed by the identity. -/
theorem isRenaming_refl
    (h : ∀ e, ∃ e', Δ.tail e' = Γ.tail e ∧ Δ.head e' = Γ.head e ∧
      Δ.thickness e' = Γ.thickness e)
    (h' : ∀ e', ∃ e, Δ.tail e' = Γ.tail e ∧ Δ.head e' = Γ.head e ∧
      Δ.thickness e' = Γ.thickness e) :
    PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ Δ where
  exists_image := h
  exists_preimage := h'
  middle _ := rfl
  order _ _ _ _ _ _ _ := Iff.rfl

/-- A web renamed by the identity has the same points. -/
theorem webSupport_eq (h : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ Δ) :
    webSupport Δ = webSupport Γ := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun e' => ?_) (Set.iUnion_subset fun e => ?_)
  · obtain ⟨e, ht, hh, -⟩ := h.exists_preimage e'
    rw [ht, hh]
    exact Set.subset_iUnion (fun e => segment ℝ (Γ.tail e) (Γ.head e)) e
  · obtain ⟨e', ht, hh, -⟩ := h.exists_image e
    rw [Equiv.refl_apply] at ht hh
    rw [← ht, ← hh]
    exact Set.subset_iUnion (fun e => segment ℝ (Δ.tail e) (Δ.head e)) e'

/-- A product near the lower plane is one of a web with the same segments. -/
theorem hasLowerCollar_congr {F : Foam ((ℝ × ℝ) × ℝ)} {ε : ℝ}
    (h : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ Δ) (hF : F.HasLowerCollar Γ ε) :
    F.HasLowerCollar Δ ε := by
  obtain ⟨fan, hfan, hcover⟩ := hF
  choose pre hpt hph hpth using h.exists_preimage
  simp only [Equiv.refl_apply] at hpt hph
  refine ⟨fun x => fan (pre x.1, x.2), fun e' j => ?_, fun t k hk => ?_⟩
  · obtain ⟨h₁, r, h₂⟩ := hfan (pre e') j
    exact ⟨h₁.trans (hpth e').symm, r, by rw [hpt, hph]; exact h₂⟩
  · obtain ⟨⟨e, j⟩, rfl⟩ := hcover t k hk
    obtain ⟨e', ht, hh, -⟩ := h.exists_image e
    refine ⟨(e', j), congrArg (fun e => fan (e, j)) (Γ.eq_of_ends ?_)⟩
    rw [← hpt, ← hph, ht, hh]
    rfl

/-- A product near the upper plane is one of a web with the same segments. -/
theorem hasUpperCollar_congr {F : Foam ((ℝ × ℝ) × ℝ)} {ε : ℝ}
    (h : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ Δ) (hF : F.HasUpperCollar Γ ε) :
    F.HasUpperCollar Δ ε := by
  obtain ⟨fan, hfan, hcover⟩ := hF
  choose pre hpt hph hpth using h.exists_preimage
  simp only [Equiv.refl_apply] at hpt hph
  refine ⟨fun x => fan (pre x.1, x.2), fun e' j => ?_, fun t k hk => ?_⟩
  · obtain ⟨h₁, r, h₂⟩ := hfan (pre e') j
    exact ⟨h₁.trans (hpth e').symm, r, by rw [hpt, hph]; exact h₂⟩
  · obtain ⟨⟨e, j⟩, rfl⟩ := hcover t k hk
    obtain ⟨e', ht, hh, -⟩ := h.exists_image e
    refine ⟨(e', j), congrArg (fun e => fan (e, j)) (Γ.eq_of_ends ?_)⟩
    rw [← hpt, ← hph, ht, hh]
    rfl

/-- The foam between webs with the same segments: the same triangles and decorations. -/
def retarget (W : FoamBetween Γ Γ') (h₀ : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ Δ)
    (h₁ : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ' Δ') : FoamBetween Δ Δ' where
  toDecoratedFoam := W.toDecoratedFoam
  embedded := W.embedded
  mem_slab := W.mem_slab
  lower_collar := W.lower_collar.imp fun _ h => ⟨h.1, hasLowerCollar_congr h₀ h.2⟩
  upper_collar := W.upper_collar.imp fun _ h => ⟨h.1, hasUpperCollar_congr h₁ h.2⟩
  boundary_mem_planes := W.boundary_mem_planes

/-- A decorated foam is renamed into itself by the identity. -/
theorem isRenamed_refl (X : DecoratedFoam ((ℝ × ℝ) × ℝ)) :
    IsRenamed (Equiv.refl (ℝ × ℝ)) X X := by
  let e : X.toFoam.Relabelling X.toFoam :=
    { tri := Equiv.refl _, point := planeMap (Equiv.refl (ℝ × ℝ)), shift := fun _ => 0
      injOn := (planeMap (Equiv.refl (ℝ × ℝ))).injective.injOn
      vertex_eq := fun t k => by simp
      next_eq := fun s => by simp
      thickness_eq := fun _ => rfl }
  refine ⟨e, rfl, fun N c => e.numerator_colouringEquiv (fun f => ?_) c⟩
  induction f using Quot.inductionOn with
  | h t => exact (MvPolynomial.rename_id_apply (X.decoration (X.toFoam.facet t)).1).symm

variable {N : ℕ} (W : FoamBetween Γ Γ') (h₀ : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ Δ)
  (h₁ : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ' Δ')

/-- **The map of a retargeted foam** is that of the foam conjugated by the renamings. -/
theorem foamMap_retarget (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') (hΔ : IsDualWeb N Δ)
    (hΔ' : IsDualWeb N Δ') :
    StateSpace.foamMap N ℤ (retarget W h₀ h₁) = (renameEquiv hΓ' hΔ' h₁).toLinearMap ∘ₗ
      StateSpace.foamMap N ℤ W ∘ₗ (renameEquiv hΓ hΔ h₀).symm.toLinearMap := by
  have h := foamMap_comp_renameEquiv hΓ hΓ' hΔ hΔ' h₀ h₁ W (retarget W h₀ h₁) (isRenamed_refl _)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (renameEquiv hΓ hΔ h₀).surjective x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun h y

include h₀ in
/-- A foam and the retargeted one are realised by the same pieces. -/
theorem isRealizedBy_retarget {U : Set (ℝ × ℝ)} {T : LocalTerm N} (hT : T.IsRealizedBy U W) :
    T.IsRealizedBy U (retarget W h₀ h₁) := by
  obtain ⟨hp, hsub, hwall, hd, hdots⟩ := hT
  refine ⟨hp, fun t ht => ?_, ?_, hd, hdots⟩
  · rw [webSupport_eq h₀]
    exact hsub t ht
  · rw [webSupport_eq h₀]
    exact hwall

end FloerLinks.Retarget
