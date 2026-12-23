/-
Marked Fuchsian representations exist in every genus above one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.MarkingArea
import Canon.Lemmas.QuantumRep.HexagonSurfaceGroup

/-!
# Marked Fuchsian representations of every genus

The group of a closed surface of genus `g ≥ 2` is a subgroup of index `g - 1` of the group of the
right-angled hexagon, a discrete subgroup of `SL(2, ℝ)` of genus two.  The inclusion or its mirror
image is a marked Fuchsian representation.

## Main statements

* `FurtherTheory.Faithful.exists_isTeichmullerPoint`
-/

open FlatConnection FockGoncharov LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped MatrixGroups

namespace FurtherTheory.Faithful

variable {g : ℕ}

/-- **Marked Fuchsian representations exist** in every genus above one. -/
theorem exists_isTeichmullerPoint (hg : 2 ≤ g) :
    ∃ ι : RelatorGroup g →* SL(2, ℝ), IsTeichmullerPoint (inflate ι) := by
  obtain ⟨r, hr⟩ := Hexagon.exists_isDiscreteFaithful_mk_comp hg
  obtain ⟨e⟩ := nonempty_surfaceGroup_mulEquiv g
  have hd : IsDiscreteFaithful (projectivise (r.comp e.symm.toMonoidHom)) :=
    GarsideBaxter.HigherTeichmuller.isDiscreteFaithful_comp_mulEquiv hr e.symm
  have hpc : IsProperCocompact (r.comp e.symm.toMonoidHom) := by
    first
    | exact isProperCocompact_of_isDiscreteFaithful hg hd
    | exact LowDimensionalTopology.TwistedHodge.isProperCocompact_of_isDiscreteFaithful hg hd
    | obtain ⟨hp, hc⟩ := isProperCocompact_of_isDiscreteFaithful hg hd
      have hcpt : ∀ K : Set ℂ, IsCompact K → K ⊆ UpperHalfPlane.upperHalfPlaneSet →
          IsCompact ((fun w : UpperHalfPlane => (w : ℂ)) ⁻¹' K) := fun K hK hH =>
        (UpperHalfPlane.isOpenEmbedding_coe.toIsEmbedding.toIsInducing.isCompact_preimage_iff
          fun z hz => ⟨⟨z, hH hz⟩, rfl⟩).2 hK
      refine ⟨fun K L hK hKH hL hLH => ?_, ?_⟩
      · refine (hp _ _ (hcpt K hK hKH) (hcpt L hL hLH)).subset ?_
        rintro γ ⟨z, hz, hzL⟩
        have h : moebius ((r.comp e.symm.toMonoidHom) γ)
            ((⟨z, hKH hz⟩ : UpperHalfPlane) : ℂ) ∈ L := hzL
        rw [moebius_coe] at h
        exact ⟨⟨z, hKH hz⟩, hz, h⟩
      · obtain ⟨C, hC, h⟩ := hc
        refine ⟨(fun w : UpperHalfPlane => (w : ℂ)) '' C,
          hC.image UpperHalfPlane.continuous_coe, ?_, fun z hz => ?_⟩
        · rintro _ ⟨w, -, rfl⟩
          exact w.im_pos
        · first
          | obtain ⟨γ, w, hw, hz'⟩ := h ⟨z, hz⟩
            refine ⟨γ, w, ⟨w, hw, rfl⟩, ?_⟩
            rw [moebius_coe, hz']
          | obtain ⟨γ, hγ⟩ := h ⟨z, hz⟩
            have h' : moebius ((r.comp e.symm.toMonoidHom) γ)
                ((⟨z, hz⟩ : UpperHalfPlane) : ℂ) ∈
                  (fun w : UpperHalfPlane => (w : ℂ)) '' C := by
              rw [moebius_coe]
              exact ⟨_, hγ, rfl⟩
            exact ⟨γ, h'⟩
  rcases (relatorArea_inflate_ne_zero (zero_lt_two.trans_le hg) hpc).lt_or_gt with ha | ha
  · exact ⟨_, isTeichmullerPoint_mirror hd ha⟩
  · exact ⟨_, isTeichmullerPoint_inflate_iff.2 ⟨hd, ha⟩⟩

end FurtherTheory.Faithful
