/-
A knot end has homology at a grading at least the genus.
-/
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.Levels
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SaddleExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetCentre
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.LINK.Proofs.StepValidity
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.IsolatedStateBound

/-!
# The grading of a knot end

The isolated state of a knot end gives an isolated generator on a diagram of its knot.  The middle
fibres give the levels, the state has none of them and the centre is at least the genus of the
surface, so hat grid homology is not zero at the genus of the knot.

## Main results

* `Canon.Sutured.KnotEnd.exists_nontrivial_gridHomology`
-/

noncomputable section

open Set Function Topology
open Grid (Diagram)
open scoped Manifold ContDiff DirectSum

namespace FurtherProofs.RationalSurgery.Canon.Sutured.KnotEnd

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery
open _root_.Canon.Sutured.SideFlow (mid)

variable {K : Knot} {E : Sutured.Piece SphereThree} {φ : SphereThree → ℂ}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (C : KnotEnd K E φ τ)

/-- The knot of a knot end of a least Seifert surface has the genus of the surface. -/
theorem genus_link {g : ℕ} (hg : K.1.HasSeifertGenus g) : _root_.Knot.genus C.link = g :=
  ((_root_.Knot.Link.hasSeifertGenus_iff_genus_of_carrier_eq K.2 C.carrier_eq).1 hg).symm

/-- **Homology at a grading at least the genus**, for every grid diagram of the knot of a knot end
of a least Seifert surface of positive genus. -/
theorem exists_nontrivial_gridHomology {F : SeifertSurface K.1} (hX : IsSurfaceExterior F τ E φ)
    {g : ℕ} (hpos : 0 < g) (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g) :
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
  obtain ⟨G₀, D, z, R, x₀, hk, hK, ⟨A⟩, hout, hin, hpts⟩ :=
    exists_isolated_generator C.isExteriorSide C.exteriorFlow (C.lo (mid ⟨0, hsaddles⟩)).pos
      C.isIsolated_image
  rw [ofOther_sphere] at hK
  choose σ σ' ρ hσ hρ using FloerAnalysis.Grid.exists_parameters (D := D)
  have : Finite D.Generator := Set.finite_coe_iff.2
    (FloerAnalysis.finite_generators D.isCurveFamily_lower D.isCurveFamily_upper D.crosses)
  have := Fintype.ofFinite D.Generator
  obtain ⟨Φ, b, hb, hb₂, hnear, hl, hr, hP, -⟩ := C.exists_circleMap hX
  let P : Fin C.exteriorFlow.size → Fin C.exteriorFlow.size → Prop :=
    fun i j => ∃ k, i = C.lo (mid k) ∧ j = C.hi (mid k)
  have hlev := R.isLevel_neg_fibreCount P hh C.preservesOrientation one_half_pos Φ hb hb₂ hnear
    (fun i x hx _ => hl i x hx) (fun j x hx _ => hr j x hx) (fun i j x hx _ => hP i j x hx) hσ hρ
  have hset : {p | ∃ a b, P (R.lowIndex a) (R.highIndex b) ∧
      p ∈ range (D.lower a) ∧ p ∈ range (D.upper b)} =
      range fun k => R.back (C.motion 1 (C.sheetFlow.saddle k)) := by
    ext p
    constructor
    · rintro ⟨a, b, ⟨k, ha, hb⟩, hpa, hpb⟩
      have hp : p ∈ ({R.back (C.motion 1 (C.sheetFlow.saddle k))} : Set D.Surface) := by
        rw [← C.lower_inter_upper R hφ k, ← ha, ← hb, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        exact ⟨hpa, hpb⟩
      exact ⟨k, (mem_singleton_iff.1 hp).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, _, ⟨k, R.lowIndex.apply_symm_apply _, R.highIndex.apply_symm_apply _⟩,
        (C.back_saddle_mem R hφ k).2.1, (C.back_saddle_mem R hφ k).2.2⟩
  refine ⟨_root_.Knot.genus C.link, by rw [C.genus_link hg], fun n G hG i =>
    FloerAnalysis.Grid.nontrivial_gridHomology_genus_of_isolated D hk z hK A x₀ hout hin hσ hρ _
      hlev ?_ (fun c hu hsymm => ?_) G hG i⟩
  · have hX' : ∀ i j, P i j → Disjoint (C.motion 1 '' C.state)
        (C.exteriorFlow.connection i j) := by
      rintro _ _ ⟨k, rfl, rfl⟩
      exact C.disjoint_image k
    simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ => R.notMem_fibres_of_disjoint P hh hX' hσ (fun p hp => (hpts p).1 hp) j
  · rw [C.genus_link hg]
    simp only [hset] at hsymm
    exact C.genus_le_centre R hX hF
      (FloerAnalysis.Link.LinkPointed.isSpanned_of_isDiagramOf
        (FloerAnalysis.BP.isDiagramOf_of_isKnotDiagramOf hK))
      hσ hρ hu.ne_zero hsymm

end FurtherProofs.RationalSurgery.Canon.Sutured.KnotEnd

end
