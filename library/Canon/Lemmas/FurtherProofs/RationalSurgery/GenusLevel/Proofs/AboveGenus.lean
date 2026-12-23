/-
Hat grid homology over the field with two elements at a grading at least the genus.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.Levels
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Between.Extend
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SaddleExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetCentre
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Step.SaddleFlow
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.LINK.Proofs.StepValidity
import Canon.Lemmas.FurtherProofs.RationalSurgery.GenusLevel.Proofs.IsolatedLevel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.Unoriented

/-!
# Homology at a grading at least the genus

The exterior of a Seifert surface of least positive genus has a knot end.  Its isolated state is an
isolated generator of a diagram of the knot, whose level is at least the genus.  So a knot of
positive genus has hat grid homology over the field with two elements at a grading at least the
genus; this is the half of the detection of the genus that separates the unknot from other knots.

## Main results

* `FurtherProofs.GenusLevel.exists_le_nontrivial_gridHomology_of_knotEnd`: the level of a knot
  end.
* `FurtherProofs.GenusLevel.exists_le_nontrivial_gridHomology`: the level of a knot.
-/

open Set
open Metric (sphere)
open Grid (Diagram)
open scoped Manifold DirectSum

noncomputable section

namespace FurtherProofs.RationalSurgery.GenusLevel

open FurtherProofs.RationalSurgery
open _root_.Canon _root_.Canon.Sutured FurtherProofs.RationalSurgery.Canon.Sutured
  Canon.Sutured.KnotEnd
open _root_.Canon.Sutured.SideFlow (mid) in
/-- The knot of a knot end of a Seifert surface of positive genus has homology at a grading at least
that genus. -/
theorem exists_le_nontrivial_gridHomology_of_knotEnd {K : Canon.Knot} {E : Piece SphereThree}
    {φ : SphereThree → ℂ} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (C : KnotEnd K E φ τ)
    {F : SeifertSurface K.1}
    (hX : IsSurfaceExterior F τ E φ) {g : ℕ} (hpos : 0 < g) (hF : F.HasGenus g) :
    ∃ c : ℤ, (g : ℤ) ≤ c ∧ ∀ (n : ℕ) (G : Diagram n), G.Presents C.link → ∀ i : Fin n,
      Nontrivial (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (c : ℚ)) := by
  classical
  have hφ := hX.isSheet
  have hh := C.isExteriorSide.contMDiff_height.continuous
  obtain ⟨_, hsurf⟩ := hφ.exists_isSheetSurface
  have := hsurf.isManifold
  obtain ⟨o₂⟩ := hsurf.nonempty_orientation hφ sphereFlowOrientation
  have hsaddles := C.sheetFlow.size_pos_of_genus_pos hφ hsurf C.contMDiff_endSign o₂
    (hX.isOfType_sheet hF) hpos
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  -- the isolated state of the knot end is an isolated generator of a diagram of its knot
  obtain ⟨G₀, D, z, R, x₀, hk, hK, ⟨A⟩, hout, hin, hpts⟩ :=
    exists_isolated_generator C.isExteriorSide C.exteriorFlow (C.lo (mid ⟨0, hsaddles⟩)).pos
      C.isIsolated_image
  rw [ofOther_sphere] at hK
  choose σ σ' ρ hσ hρ using exists_parameters (D := D)
  have : Finite D.Generator := Set.finite_coe_iff.2
    (FloerAnalysis.finite_generators D.isCurveFamily_lower D.isCurveFamily_upper D.crosses)
  have := Fintype.ofFinite D.Generator
  -- the common points on the middle fibres are the saddles of the sheet and give the levels
  obtain ⟨Φ, b, hb, hb₂, hnear, hl, hr, hP, -⟩ := C.exists_circleMap hX
  let P : Fin C.exteriorFlow.size → Fin C.exteriorFlow.size → Prop :=
    fun i j => ∃ k, i = C.lo (mid k) ∧ j = C.hi (mid k)
  have hlev := R.isLevel_neg_fibreCount P hh C.preservesOrientation one_half_pos Φ hb hb₂ hnear
    (fun i x hx _ => hl i x hx) (fun j x hx _ => hr j x hx) (fun i j x hx _ => hP i j x hx) hσ hρ
  have hset : {p | ∃ a b, P (R.lowIndex a) (R.highIndex b) ∧
      p ∈ range (D.lower a) ∧ p ∈ range (D.upper b)} =
      range fun k => R.back (C.motion 1 (C.sheetFlow.saddle k)) := by
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨a, b, ⟨k, ha, hb⟩, hpa, hpb⟩
      have hp := C.lower_inter_upper R hφ k
      rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp
      exact ⟨k, (mem_singleton_iff.1 (hp ▸ ⟨hpa, hpb⟩ : p ∈ _)).symm⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, _, ⟨k, R.lowIndex.apply_symm_apply _, R.highIndex.apply_symm_apply _⟩,
        (C.back_saddle_mem R hφ k).2.1, (C.back_saddle_mem R hφ k).2.2⟩
  obtain ⟨c, hne, hsymm, hc⟩ := exists_level_of_isolated D hk z hK A x₀ hout hin hσ hρ _ hlev (by
    have hX' : ∀ i j, P i j → Disjoint (C.motion 1 '' C.state)
        (C.exteriorFlow.connection i j) := by
      rintro _ _ ⟨k, rfl, rfl⟩
      exact C.disjoint_image k
    simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ => R.notMem_fibres_of_disjoint P hh hX' hσ (fun p hp => (hpts p).1 hp) j)
  simp only [hset] at hsymm
  exact ⟨c, C.genus_le_centre R hX hF (FloerAnalysis.Link.LinkPointed.isSpanned_of_isDiagramOf
    (FloerAnalysis.BP.isDiagramOf_of_isKnotDiagramOf hK)) hσ hρ hne hsymm, hc⟩

/-- **A knot of positive genus has hat grid homology over the field with two elements at a grading
at least the genus.** -/
theorem exists_le_nontrivial_gridHomology
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : 0 < Knot.genus K) :
    ∃ c : ℤ, (Knot.genus K : ℤ) ≤ c ∧ ∀ (n : ℕ) (G : Diagram n), G.Presents K → ∀ i : Fin n,
      Nontrivial (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (c : ℚ)) := by
  obtain ⟨k, F, hk, hg, hF⟩ := FloerAnalysis.Grid.exists_minimal_seifertSurface K
  obtain ⟨τ, E, φ, hX⟩ := Canon.Sutured.exists_isSurfaceExterior F
  obtain ⟨C⟩ := hX.nonempty_knotEnd hg hF
    (fun hψ hm hr _ => hψ.exists_vanishingPattern Canon.Sutured.sphereFlowOrientation hm hr)
    fun T hψ _ _ hS hinv G hexact hG =>
      Canon.Sutured.Piece.exists_slabExtension T hψ hS hinv G hexact hG
  obtain ⟨c, hc, H⟩ := exists_le_nontrivial_gridHomology_of_knotEnd C hX hK hF
  exact ⟨c, hc, FloerAnalysis.Grid.nontrivial_gridHomology_of_unorientedEquivalent
    (hk.unorientedEquivalent_of_carrier_eq C.carrier_eq) H⟩

end FurtherProofs.RationalSurgery.GenusLevel

end
