import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CollapseLift
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CutTargetEdge
import Canon.Manifold3.CutAlongSurface

/-!
# Closing the bands about a surface

In the proof of the bound on Reidemeister moves the tetrahedra that are left of a triangulated
manifold when open bands about a surface are taken away come with a linear map back to the manifold
that closes the bands. This map exhibits what is left as the manifold cut along the surface, in the
official sense.

## Main result

* `Published2.Links.BandCollapse.isCutAlongSurface`
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open LowDimensionalTopology.Tower

noncomputable section

namespace Published2.Links.BandCollapse

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {s j : ℕ} {dZ : ℕ × List (List ℕ)}
  {L Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  (hc : IsBandCollapse d V y dZ L Q) (hd : IsTetrahedronList d) (hy : IsTargetCut s j d V y)
include hc hd hy

/-- Two points that the map back identifies lie on different sides of the surface, so they are not
close to each other. -/
theorem eq_of_near {w w' : Fin (dZ.1 + 1) → ℝ} (hw : w ∈ tetrahedraSpace dZ)
    (hw' : w' ∈ tetrahedraSpace dZ) (h : Q w = Q w') (hnear : ∀ i, |L w i - L w' i| < 1 / 16) :
    w = w' := by
  classical
  by_cases hband : Q w ∈ placedBand V y {0}
  swap
  · exact hc.injOn ⟨hw, hband⟩ ⟨hw', fun h' => hband (h ▸ h')⟩ h
  obtain ⟨t, ht⟩ := hc.exists_tetrahedron hd hy hw
  have hz := hc.mapsTo hw
  have hzt : ∀ i, Q w i ≠ 0 → i ∈ range (V t) := fun i hi => ht i (Or.inr hi)
  have hwt : ∀ i, L w i ≠ 0 → i ∈ range (V t) := fun i hi => ht i (Or.inl hi)
  have hwt' : ∀ i, L w' i ≠ 0 → i ∈ range (V t) := fun i hi =>
    hzt i fun h0 => hi ((hc.supp w' hw' i).1 (h ▸ h0))
  obtain ⟨k, hk, hhalf⟩ := (mem_surface_iff hy hz hzt).1 hband
  obtain ⟨A, hA, h58⟩ := hc.exists_discSide hd hy hk hw hwt
  obtain ⟨hcut', hmem'⟩ := hc.place_mem hd hy.label hw'
  have hsub : ∑ b ∈ A, (L w (V t b) - L w' (V t b)) < 1 / 4 := by
    refine (Finset.sum_lt_sum_of_nonempty hA.compl.2.1
      fun b _ => (abs_lt.1 (hnear (V t b))).2).trans_le ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (A.card : ℝ) ≤ 4 := by exact_mod_cast (Finset.card_le_univ A)
    linarith
  rw [Finset.sum_sub_distrib] at hsub
  have h58' : 5 / 8 ≤ ∑ b ∈ A, L w' (V t b) :=
    ((discSide_iff hy hk hA hmem' hwt').2.2.1.1 hcut').resolve_left fun h38 => by linarith
  obtain ⟨b, hb, hb0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ b ∈ A, L w (V t b) ≠ 0 by linarith)
  have hside : ∀ {v}, v ∈ tetrahedraSpace dZ → (∀ i, L v i ≠ 0 → i ∈ range (V t)) →
      5 / 8 ≤ ∑ b ∈ A, L v (V t b) → L v (V t b) ≠ 0 →
        IsSideLabel (placedBand V y {0}) (L v) (V t b) := fun {v} hv hvt h hv0 => by
    have hmem := (hc.place_mem hd hy.label hv).2
    have hsum := (discSide_iff hy hk hA hmem hvt).2.2.2
    refine (isSideLabel_iff hd hy hmem hvt).2 ⟨hv0, fun k' hk' => ?_⟩
    obtain rfl := hy.eq_of_ne_zero hk' hk
    rw [separatedWeight_apply]
    rcases hA with rfl | rfl
    · exact ⟨fun _ => by linarith, fun h => absurd hb h⟩
    · rw [compl_compl] at hsum
      exact ⟨fun h => absurd h (Finset.mem_compl.1 hb), fun _ => by linarith⟩
  have hQ : Q w (V t b) ≠ 0 := fun h0 => hb0 ((hc.supp w hw _).1 h0)
  have hi : IsSideLabel (placedBand V y {0}) (Q w) (V t b) :=
    (isSideLabel_iff hd hy hz hzt).2 ⟨hQ, fun k' hk' => by
      obtain rfl := hy.eq_of_ne_zero hk' hk
      exact ⟨fun _ => hhalf.ge, fun _ => hhalf.le⟩⟩
  exact (hc.existsUnique_lift hd hy hz hi).unique ⟨hw, rfl, hside hw hwt h58 hb0⟩
    ⟨hw', h.symm, hside hw' hwt' h58' fun h0 => hQ (h ▸ (hc.supp w' hw' _).2 h0)⟩

/-- **Closing the bands cuts along the surface**: for a triangulated 3-manifold in space and the
surface that the proof cuts along, the map back from the tetrahedra that the open bands leave
exhibits them as the manifold cut along the surface, in the official sense. -/
theorem isCutAlongSurface (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e) :
    IsCutAlongSurface (Subtype.val ⁻¹' placedBand V y {0} : Set (tetrahedraSpace d))
      (hc.mapsTo.restrict Q (tetrahedraSpace dZ) (tetrahedraSpace d)) := by
  have hcomp : CompactSpace (tetrahedraSpace dZ) := compactSpace_tetrahedraSpace
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hQ : Continuous Q := Q.continuous_of_finiteDimensional
  have hbij : BijOn L (tetrahedraSpace dZ) (cutComplement V y) :=
    hc.image_place ▸ hc.injOn_place.bijOn_image
  refine ⟨hcomp, ?_, (hQ.comp continuous_subtype_val).subtype_mk _, ?_, ?_, ?_, ?_, ?_⟩
  · exact hy.isManifold.of_homeomorph (Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv L)
      ((hL.comp continuous_subtype_val).subtype_mk _)).symm
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw, rfl⟩ := hc.surjOn hz
    exact ⟨⟨w, hw⟩, rfl⟩
  · rintro ⟨w, hw⟩ hb ⟨w', hw'⟩ hb' h
    exact Subtype.ext (hc.injOn ⟨hw, hb⟩ ⟨hw', hb'⟩ (congrArg Subtype.val h))
  · rintro ⟨w, hw⟩ hb
    obtain ⟨x, hx, e⟩ := (hc.edgeSet_eq hd hy hman hemb).ge ⟨hw, Or.inr hb⟩
    exact (Subtype.ext e : x = ⟨w, hw⟩) ▸ hx
  · rintro ⟨z, hz⟩ hb
    rw [← hc.two z hb, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext w
    constructor
    · rintro ⟨⟨w, hw⟩, h, rfl⟩
      exact ⟨hw, congrArg Subtype.val h⟩
    · rintro ⟨hw, h⟩
      exact ⟨⟨w, hw⟩, Subtype.ext h, rfl⟩
  · rintro ⟨w, hw⟩
    refine ⟨{v | ∀ i, |L v i - L w i| < 1 / 32}, IsOpen.mem_nhds ?_ fun i => by simp, ?_⟩
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (((continuous_apply i).comp
        (hL.comp continuous_subtype_val)).sub continuous_const).abs continuous_const
    · rintro ⟨v, hv⟩ hvw ⟨v', hv'⟩ hvw' h
      refine Subtype.ext (eq_of_near hc hd hy hv hv' (congrArg Subtype.val h) fun i => ?_)
      have h₁ := abs_lt.1 (hvw i)
      have h₂ := abs_lt.1 (hvw' i)
      exact abs_lt.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

end Published2.Links.BandCollapse
