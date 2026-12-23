/-
The piece of a marking inside a one-holed torus with one cut.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TorusDisc
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Surface.TorusDisjointCurves
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# The piece inside a one-holed torus

A marking may cut a torus with one hole once.  Its pieces have genus zero, so the cut bounds no disc
on the torus, and it leaves a pair of pants.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_isOfType_piece`: the pieces of a marking have genus zero.
* `FurtherTheorems.MaximalMarkings.isOfType_sdiff_cut`: the piece inside a one-holed torus.
-/

open scoped Manifold ContDiff
open Metric Set Topology Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {D : Set (Set S)} {c U V : Set S} {M : Marking X}

/-- The pieces of a marking have genus zero. -/
theorem exists_isOfType_piece (M : Marking X) (hU : IsCutComponent I M.curves U) :
    ∃ k, IsOfType U 0 0 k := by
  obtain ⟨x, hx, rfl⟩ := hU
  rcases M.exists_chart x hx with ⟨R, a, G, D, φ, ⟨ha, hd, v, hv, hv', -⟩, hφ, hxφ, -⟩ | ⟨h, -⟩
  · have hR := half_lt_of_vertex hv hv'
    exact ⟨_, (Marking.isOfType_image (by linarith) (fun z hz => (ha z hz).2) hd hφ).of_homeomorph
      (Homeomorph.setCongr (eq_connectedComponentIn_of_mem hφ.2.2.1 hxφ))⟩
  · exact ⟨0, h⟩

omit [IsManifold I ∞ S] in
/-- A connected part of a piece cut along one more curve which is open and closed there is a piece
of all curves. -/
theorem isCutComponent_of_subset (hc : c ∈ D) (hU : IsCutComponent I (D \ {c}) U)
    (hVU : V ⊆ U \ c) (hV : IsConnected V) (hVo : IsOpen V) (hcl : closure V ∩ (U \ c) ⊆ V) :
    IsCutComponent I D V := by
  obtain ⟨x, hx⟩ := hV.nonempty
  have hr : V ⊆ region I D := fun y hy => mem_region.2
    ⟨(mem_region.1 (subset_region hU (hVU hy).1)).1, fun d hd hyd => by
      by_cases e : d = c
      · exact (hVU hy).2 (e ▸ hyd)
      · exact (mem_region.1 (subset_region hU (hVU hy).1)).2 d ⟨hd, e⟩ hyd⟩
  have hW : IsCutComponent I D (connectedComponentIn (region I D) x) := ⟨x, hr hx, rfl⟩
  have hWU : connectedComponentIn (region I D) x ⊆ U \ c := fun y hy =>
    ⟨subset_of_isPreconnected hU isPreconnected_connectedComponentIn
      ((subset_region hW).trans (region_anti sdiff_subset))
        ⟨x, mem_connectedComponentIn (hr hx), (hVU hx).1⟩ hy,
      (mem_region.1 (subset_region hW hy)).2 c hc⟩
  refine ⟨x, hr hx, Subset.antisymm (hV.isPreconnected.subset_connectedComponentIn hx hr) ?_⟩
  exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo
    ⟨x, mem_connectedComponentIn (hr hx), hx⟩ fun y hy => hcl ⟨hy.1, hWU hy.2⟩

/-- A surface of type `(1, 0, 1)` is a torus less a point. -/
theorem exists_torus_coordinates {Y : Type*} [TopologicalSpace Y] (hY : IsOfType Y 1 0 1) :
    ∃ p : Circle × Circle, Nonempty (Y ≃ₜ {w : Circle × Circle // w ≠ p}) := by
  obtain ⟨ι, -, hι, -, hcard⟩ := hY.exists_isPuncturedSurface
  obtain ⟨e⟩ := isOfType_torus.nonempty_homeomorph_standard
  obtain ⟨q, hq⟩ := ncard_eq_one.1 hcard
  refine ⟨e.symm q, ⟨hι.isEmbedding.toHomeomorph.trans (e.symm.subtype fun x => ?_)⟩⟩
  rw [← not_iff_not, ← mem_compl_iff, hq, mem_singleton_iff, not_not, e.symm.injective.eq_iff]

/-- **The cut of a one-holed torus bounds no disc** on the torus: outside the disc there would be a
piece of genus one. -/
theorem not_boundsDisk_cut (hU : IsOpen U) (hUM : IsCutComponent I (M.curves \ {c}) U)
    (hc : c ∈ M.curves) {p : Circle × Circle}
    (e : U ≃ₜ {w : Circle × Circle // w ≠ p}) :
    ¬ BoundsDisk ((fun x : U => (e x : Circle × Circle)) '' (Subtype.val ⁻¹' c)) := by
  intro hb
  obtain ⟨W, hWo, hWc, hpW, hcl, k, hk⟩ := exists_outside_torus hb p
  have hne : ∀ w ∈ W, w ≠ p := fun w hw h => hpW (h ▸ hw)
  let j : {w : Circle × Circle // w ≠ p} → S := fun w => e.symm w
  have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have h₁ : IsOfType (j '' (Subtype.val ⁻¹' W)) 1 0 k := by
    refine hk.of_homeomorph (.trans ?_ (hj.isEmbedding.homeomorphImage _))
    refine (Homeomorph.trans (IsEmbedding.subtypeVal.homeomorphImage _)
      (Homeomorph.setCongr ?_)).symm
    rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact inter_eq_left.2 hne
  have hVU : j '' (Subtype.val ⁻¹' W) ⊆ U \ c := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(e.symm w).2, fun hwc => disjoint_left.1 hWc hw ⟨e.symm w, hwc, ?_⟩⟩
    simp
  have hcon : IsConnected (j '' (Subtype.val ⁻¹' W)) :=
    isConnected_iff_connectedSpace.2 h₁.connectedSpace
  obtain ⟨l, hl⟩ := exists_isOfType_piece M (isCutComponent_of_subset hc hUM hVU hcon
    (hj.isOpenMap _ (hWo.preimage continuous_subtype_val)) fun x ⟨hx, hxU, hxc⟩ => by
      have hx' : (e ⟨x, hxU⟩ : Circle × Circle) ∈ closure W := by
        refine closure_mono (image_preimage_subset _ W) (image_closure_subset_closure_image
          continuous_subtype_val ⟨_, ?_, rfl⟩)
        rw [hj.isEmbedding.isInducing.closure_eq_preimage_closure_image]
        simpa [j] using hx
      rcases hcl hx' with (h | ⟨y, hy, h⟩) | h
      · exact ⟨_, h, by simp [j]⟩
      · have := e.injective (Subtype.ext h)
        subst this
        exact absurd hy hxc
      · exact absurd h (e _).2)
  exact one_ne_zero (h₁.genus_unique hl)

/-- A simple closed curve inside a set is one of the subspace. -/
theorem isSimpleClosedCurve_preimage {Y : Type*} [TopologicalSpace Y] {c U : Set Y}
    (hc : IsSimpleClosedCurve c) (hcU : c ⊆ U) :
    IsSimpleClosedCurve (Subtype.val ⁻¹' c : Set U) := by
  obtain ⟨γ, hγ, rfl⟩ := hc
  refine ⟨_, hγ.codRestrict U fun z => hcU (mem_range_self z), ?_⟩
  ext x
  exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩

/-- **The piece inside a one-holed torus** with one cut is a pair of pants. -/
theorem isOfType_sdiff_cut (hU : IsOpen U) (hUM : IsCutComponent I (M.curves \ {c}) U)
    (hT : IsOfType U 1 0 1) (hc : c ∈ M.curves) (hcU : c ⊆ U) :
    IsCutComponent I M.curves (U \ c) ∧ IsOfType ↥(U \ c) 0 0 3 := by
  have := X.t2Space
  obtain ⟨p, ⟨e⟩⟩ := exists_torus_coordinates hT
  let j : U → Circle × Circle := fun x => e x
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hC : IsSimpleClosedCurve (j '' (Subtype.val ⁻¹' c)) :=
    (isSimpleClosedCurve_preimage (M.isSimpleClosedCurve c hc) hcU).image hj
  have hp : p ∉ j '' (Subtype.val ⁻¹' c) := fun ⟨x, _, hx⟩ => (e x).2 hx
  have h₃ : IsOfType ↥(U \ c) 0 0 3 := by
    have h := (hC.isOfType_compl_torus (not_boundsDisk_cut hU hUM hc e)).compl_finset {⟨p, hp⟩}
    rw [Finset.card_singleton] at h
    have hl := hj.comp (IsEmbedding.inclusion (sdiff_subset : U \ c ⊆ U))
    refine h.of_homeomorph ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      ((Homeomorph.setCongr ?_).trans hl.toHomeomorph.symm))
    ext w
    constructor
    · rintro ⟨⟨⟨w, hw⟩, hwp⟩, rfl⟩
      have hwp' : w ≠ p := fun h => hwp (by simp [h])
      refine ⟨⟨e.symm ⟨w, hwp'⟩, (e.symm _).2, fun h => hw ⟨_, h, ?_⟩⟩, ?_⟩
      · simp [j]
      · simp [j, inclusion]
    · rintro ⟨⟨x, hxU, hxc⟩, rfl⟩
      refine ⟨⟨⟨j ⟨x, hxU⟩, fun ⟨y, hy, h⟩ => hxc ?_⟩, fun h => ?_⟩, rfl⟩
      · have := hj.injective h
        subst this
        exact hy
      · exact (e ⟨x, hxU⟩).2 (congrArg Subtype.val (Finset.mem_singleton.1 h))
  refine ⟨isCutComponent_of_subset hc hUM Subset.rfl
    (isConnected_iff_connectedSpace.2 h₃.connectedSpace)
    (hU.sdiff (M.isSimpleClosedCurve c hc).isCompact.isClosed) inter_subset_right, h₃⟩

end FurtherTheorems.MaximalMarkings
