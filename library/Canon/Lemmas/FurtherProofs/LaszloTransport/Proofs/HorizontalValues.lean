/-
The values of a flat section along a path of uniformisations.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.VacuumFrames
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.LiftInvariance
import Canon.Lemmas.FurtherProofs.LaszloTransport.SameMarking

/-!
# Horizontal values of flat sections

A smooth path of points of Teichmüller space gives a path of pointed curves on one surface, whose
uniformisations give the same marking.  The values of a flat section at these curves are, up to
scalars, a horizontal curve of vacua.

## Main results

* `LaszloTransport.formValue_eq_of_sameMarking`: the values depend on the marking only.
* `LaszloTransport.exists_isWZWHorizontal_formValue`: the values are horizontal.
-/

noncomputable section

open BordismB CFT FarTopology.ConformalBlocks FlatConnection Filter LaszloRoute QuantumRep.SUn Set
  UpperHalfPlane
open scoped ContDiff MatrixGroups Topology

namespace LaszloTransport

variable {g : ℕ} {M : MarkedSurface} [IsEmpty M.points] {N K : ℕ} {hN : 2 ≤ N}
  {l : M.points → Weight N K}

/-- **The value of a flat section at the curve of a marking** does not depend on the uniformisation
with this marking. -/
theorem formValue_eq_of_sameMarking (hg : 2 ≤ g)
    (hM : Surface.IsOfType M.surface.carrier g 0 0) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {P P' : ℂ → M.surface.carrier} (hP : IsSmoothUniformisation M.surface h.range P)
    (hP' : IsSmoothUniformisation M.surface h.range P') (H : SameMarking h P h P')
    {C C' : PointedCurve M 1} (hC : IsUniformisedBy C P) (hC' : IsUniformisedBy C' P')
    (Φ : flatSections hN l) : formValue hN l C' Φ = formValue hN l C Φ := by
  obtain ⟨w, hw, hwP, hwe⟩ := H
  refine LinearMap.ext fun u => ?_
  rw [formValue_apply, formValue_apply, flatSection_eq_of_lift hg hM hP hP' hw hwP ?_ hC hC' Φ]
  rintro _ ⟨y, rfl⟩ z
  exact hwe y z

/-- **The values of a flat section along a path of markings are horizontal** after scaling. -/
theorem exists_isWZWHorizontal_formValue (hg : 2 ≤ g)
    (hM : Surface.IsOfType M.surface.carrier g 0 0)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    {P : ℝ → ℂ → M.surface.carrier}
    (hP : ∀ t, IsSmoothUniformisation M.surface (mirrorMarking (c t)).range (P t))
    (hs : ∀ t, SameMarking (mirrorMarking (c 0)) (P 0) (mirrorMarking (c t)) (P t))
    {C : ℝ → PointedCurve M 1} (hC : ∀ t, IsUniformisedBy (C t) (P t)) {Φ : flatSections hN l}
    (hΦ : Φ ≠ 0) :
    ∃ a : ℝ → ℂ, (∀ t, a t ≠ 0) ∧ IsWZWHorizontal hN K (fun t => mirrorMarking (c t))
      fun t => a t • formValue hN l (C t) Φ := by
  refine exists_scaling fun t₀ => ⟨1, ?_⟩
  have hcen : ∀ t, mirrorMarking (c t) (SurfaceGroupExtension.centre g) = 1 := fun t => by
    rw [mirrorMarking, MonoidHom.comp_apply, (hc.1 t).1, map_one]
  have hT : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (c t) := .of_forall hc.1
  have hS : ∀ᶠ t in 𝓝 t₀, ∀ x i j, ContDiffAt ℝ ∞ (fun s => (markedGenerator (c s) x).1 i j) t :=
    .of_forall fun t x i j => (hc.2 x i j).contDiffAt
  obtain ⟨U, w, hw, -⟩ := exists_isHalfPlaneFamily hg hT hS
  obtain ⟨U', v, V, σ, C', -, hC', hCs⟩ := hw.mirror.exists_isCurveFamily (M := M) (hP t₀)
  obtain ⟨U'', d, F, ht₀, hF⟩ := exists_isVacuumFrame hg hN K hT hS
  have heq : ∀ t ∈ U', formValue hN l (C t) Φ = formValue hN l (C' t) Φ := fun t ht => by
    have hw' := hC'.isHalfPlaneFamily
    have h1 : SameMarking (mirrorMarking (c t₀)) (P t₀) (mirrorMarking (c t))
        fun z => P t₀ (v t z) := .of_moebius (hw'.contDiffOn_slice ht).continuousOn
      (fun z hz => ⟨(hw'.bijOn t ht).mapsTo hz, congrArg (P t₀) (hC'.inverse t ht z hz).2.2⟩)
      (hw'.map_moebius t ht)
    have hPt := hC'.isSmoothUniformisation_at ht
    exact formValue_eq_of_sameMarking hg hM hPt (hP t) ((h1.symm (hP t₀) hPt).trans
      (((hs t₀).symm (hP 0) (hP t₀)).trans (hs t))) (hC'.isUniformisedBy t ht) (hC t) Φ
  have hU' := hC'.isHalfPlaneFamily.isOpen
  filter_upwards [hU'.mem_nhds hC'.isHalfPlaneFamily.mem, hF.isOpen.mem_nhds ht₀] with t ht ht'
  refine ⟨⟨?_, ?_⟩, hF.exists_isVectorFieldLift ht', fun f ℓ hf hℓ => ?_⟩
  · rw [← (hC t).range_formValue hN l (hP t) (hcen t)]
    exact ⟨Φ, (one_smul _ _).symm⟩
  · refine smul_ne_zero one_ne_zero fun h0 => hΦ ?_
    exact injective_formValue hN l (C t) (h0.trans (map_zero _).symm)
  · obtain ⟨a, ha⟩ :=
      hC'.exists_hasDerivAt_formValue hN l hCs contDiff_id (s := t) ht (hcen t) hf hℓ
    refine ⟨a, fun u => ?_⟩
    have h1 := (ha Φ u).congr_of_eventuallyEq (f₁ := fun τ => formValue hN l (C τ) Φ u) <| by
      filter_upwards [hU'.mem_nhds ht] with τ hτ
      rw [heq τ hτ]
      rfl
    simpa [heq t ht] using h1

end LaszloTransport

end
