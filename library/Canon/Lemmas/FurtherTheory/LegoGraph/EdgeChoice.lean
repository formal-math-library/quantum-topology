/-
Distinguished edges of standard markings: the choices that seams do not record.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsParity
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.Piece
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation
import Canon.Lemmas.FurtherTheory.LegoGraph.ChartChange

/-!
# Choices of a distinguished edge

A marking without cuts of a trinion is the image of a tripod with one distinguished edge under a
chart.  In seam form the distinguished edge is named by the seam opposite to it, the image of
`segment rightPoint outerPoint`.  Each of the three seams of a standard pair of pants occurs as
this opposite seam of some standard chart, and it determines the image of every seam: seams forget
exactly one choice out of three cyclically related ones, the one that a Z-move changes.

## Main results

* `FurtherTheory.LegoGraph.injOn_seam_image`: a chart gives three different seams.
* `FurtherTheory.LegoGraph.exists_chart_opposite`: each seam is opposite for some standard chart.
* `FurtherTheory.LegoGraph.image_seam_eq_of_opposite`: the opposite seam determines the others.
-/

open scoped Manifold ContDiff Topology
open Set Filter Surface Surface.Planar
open BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
open BordismPresentation.SeamOrientation (edge corner centre centre_mem centre_notMem_edge
  not_positive_swap positive_of_isOrientationPreservingAt)

noncomputable section

namespace FurtherTheory.LegoGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {φ ψ : ℂ → S}

/-- A standard seam lies in the closed model and is the closure of its part in the open one. -/
theorem seam_spec {s : Set ℂ} (hs : s ∈ standardSeams) :
    s ⊆ holedDisc 2 pantsHoles ∧ s ⊆ closure (s ∩ openHoledDisc 2 pantsHoles) ∧ IsClosed s := by
  obtain ⟨hin, hcl, -⟩ := isPantsSeams_subset isPantsSeams_standardSeams hs
  refine ⟨hin.trans (union_subset (openHoledDisc_subset 2 _) fun z hz =>
    PantsModel.carrier_eq ▸ (PantsModel.vertices_subset hz).1), hcl, ?_⟩
  simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;>
  · rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- Two standard seams with one image under a chart are equal. -/
theorem injOn_seam_image {D : Set (Set S)} {V : Set S} (hφ : IsPieceChart X D V 2 pantsHoles φ) :
    InjOn (fun s => φ '' s) standardSeams := by
  suffices key : ∀ {s t}, s ∈ standardSeams → t ∈ standardSeams → φ '' s = φ '' t → s ⊆ t from
    fun s hs t ht e => (key hs ht e).antisymm (key ht hs e.symm)
  intro s t hs ht e
  refine (seam_spec hs).2.1.trans (closure_minimal (fun z hz => ?_) (seam_spec ht).2.2)
  obtain ⟨w, hw, hwe⟩ := e ▸ mem_image_of_mem φ hz.1
  have hwo := mem_open_of_apply_mem hφ ((seam_spec ht).1 hw) (hwe ▸ mem_image_of_mem φ hz.2)
  exact hφ.2.1 hwo hz.2 hwe ▸ hw

/-- **Every choice occurs.**  Each seam of a standard pair of pants is, for some standard chart of
the same pair of pants, the seam opposite to the distinguished edge. -/
theorem exists_chart_opposite (hφ : M.IsStandardChart φ) {A : Set S}
    (hA : A ∈ seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles)) :
    ∃ ψ, M.IsStandardChart ψ ∧
      ψ '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles ∧
      ψ '' segment ℝ rightPoint outerPoint = A := by
  obtain ⟨s, hs, rfl⟩ := hφ.2 ▸ hA
  obtain ⟨ρ, hc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, hρs⟩ := exists_pantsRotation
  have hC : ∀ C ∈ circles 2 pantsHoles, ρ '' C ∈ circles 2 pantsHoles := fun C hC => by
    rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
    · exact h0 ▸ mem_pantsCircles.2 (Or.inr (Or.inr rfl))
    · exact h2 ▸ mem_pantsCircles.2 (Or.inl rfl)
    · exact h1 ▸ mem_pantsCircles.2 (Or.inr (Or.inl rfl))
  have hv : MapsTo ρ (vertices 2 pantsHoles) (vertices 2 pantsHoles) := by
    rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]
  have hstep : ∀ {χ : ℂ → S}, M.IsStandardChart χ → M.IsStandardChart (χ ∘ ρ) :=
    fun hχ => isStandardChart_comp_symmetry hχ hc hb hbo ho hC hv hρs
  have hopen : ∀ χ : ℂ → S,
      (χ ∘ ρ) '' openHoledDisc 2 pantsHoles = χ '' openHoledDisc 2 pantsHoles := fun χ => by
    rw [image_comp, hbo.image_eq]
  -- the symmetry moves the opposite seam to each of the other two
  set s₀ := segment ℝ rightPoint outerPoint
  have hs₀ : s₀ ∈ standardSeams := by simp [s₀, standardSeams]
  have hmem : ∀ {t}, t ∈ standardSeams → ρ '' t ∈ standardSeams := fun ht =>
    hρs.subset (mem_image_of_mem _ ht)
  have hs₁ : ρ '' s₀ = segment ℝ leftPoint rightPoint := by
    have hR : rightPoint ∈ ρ '' s₀ := ⟨outerPoint, right_mem_segment ℝ _ _, v0⟩
    have hL : leftPoint ∈ ρ '' s₀ := ⟨rightPoint, left_mem_segment ℝ _ _, v1⟩
    have := hmem hs₀
    simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at this
    rcases this with e | e | e
    · exact e
    · exact absurd (e ▸ hR) (by
        rw [show segment ℝ leftPoint outerPoint = edge 2 from rfl,
          show rightPoint = corner 2 from rfl, PantsParity.corner_mem_edge_iff]
        exact fun h => h rfl)
    · exact absurd (e ▸ hL) (by
        rw [show segment ℝ rightPoint outerPoint = segment ℝ outerPoint rightPoint from
            segment_symm ℝ _ _, show segment ℝ outerPoint rightPoint = edge 0 from rfl,
          show leftPoint = corner 0 from rfl, PantsParity.corner_mem_edge_iff]
        exact fun h => h rfl)
  have hs₂ : ρ '' segment ℝ leftPoint rightPoint = segment ℝ leftPoint outerPoint := by
    have hL : leftPoint ∈ ρ '' segment ℝ leftPoint rightPoint :=
      ⟨rightPoint, right_mem_segment ℝ _ _, v1⟩
    have hO : outerPoint ∈ ρ '' segment ℝ leftPoint rightPoint :=
      ⟨leftPoint, left_mem_segment ℝ _ _, v2⟩
    have := hmem (t := segment ℝ leftPoint rightPoint) (by simp [standardSeams])
    simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at this
    rcases this with e | e | e
    · exact absurd (e ▸ hO) (by
        rw [show segment ℝ leftPoint rightPoint = segment ℝ rightPoint leftPoint from
            segment_symm ℝ _ _, show segment ℝ rightPoint leftPoint = edge 1 from rfl,
          show outerPoint = corner 1 from rfl, PantsParity.corner_mem_edge_iff]
        exact fun h => h rfl)
    · exact e
    · exact absurd (e ▸ hL) (by
        rw [show segment ℝ rightPoint outerPoint = segment ℝ outerPoint rightPoint from
            segment_symm ℝ _ _, show segment ℝ outerPoint rightPoint = edge 0 from rfl,
          show leftPoint = corner 0 from rfl, PantsParity.corner_mem_edge_iff]
        exact fun h => h rfl)
  simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨φ ∘ ρ, hstep hφ, hopen φ, by rw [image_comp, hs₁]⟩
  · exact ⟨(φ ∘ ρ) ∘ ρ, hstep (hstep hφ), (hopen _).trans (hopen φ),
      by rw [image_comp, image_comp, hs₁, hs₂]⟩
  · exact ⟨φ, hφ, rfl, rfl⟩

/-- **The choice determines the rest.**  Two standard charts of one pair of pants with the same
seam opposite to the distinguished edge carry every standard seam to the same seam. -/
theorem image_seam_eq_of_opposite [FiniteDimensional ℝ E] (hφ : M.IsStandardChart φ) (hψ : M.IsStandardChart ψ)
    (he : φ '' openHoledDisc 2 pantsHoles = ψ '' openHoledDisc 2 pantsHoles)
    (h₀ : φ '' segment ℝ rightPoint outerPoint = ψ '' segment ℝ rightPoint outerPoint)
    {s : Set ℂ} (hs : s ∈ standardSeams) : ψ '' s = φ '' s := by
  obtain ⟨g, g', hc, -, hm, -, hl, -, heq, ho⟩ := exists_chartTransition hφ.1 hψ.1 he
  -- the change of charts carries standard seams to standard seams
  have hperm : ∀ {t : Set ℂ}, t ∈ standardSeams → g '' t ∈ standardSeams ∧
      φ '' (g '' t) = ψ '' t := by
    intro t ht
    have himg : φ '' (g '' t) = ψ '' t := by
      rw [← image_comp]
      exact (heq.mono (seam_spec ht).1).image_eq
    obtain ⟨u, hu, hue⟩ : ψ '' t ∈ (fun s => φ '' s) '' standardSeams := by
      rw [← hφ.2, he, hψ.2]
      exact mem_image_of_mem _ ht
    beta_reduce at hue
    refine ⟨?_, himg⟩
    suffices g '' t = u by rwa [this]
    have hgt : g '' t ⊆ holedDisc 2 pantsHoles := (hm.mono_left (seam_spec ht).1).image_subset
    refine Subset.antisymm ?_ ?_
    · refine (image_mono (seam_spec ht).2.1).trans ?_
      refine ((hc.mono (closure_minimal (inter_subset_left.trans (seam_spec ht).1)
        (isCompact_holedDisc _ _).isClosed)).image_closure).trans
          (closure_minimal ?_ (seam_spec hu).2.2)
      rintro _ ⟨z, ⟨hzt, hzo⟩, rfl⟩
      have hgo := (ho z ((seam_spec ht).1 hzt)).2 hzo
      obtain ⟨w, hw, hwe⟩ : φ (g z) ∈ φ '' u := by
        rw [hue, ← himg]
        exact mem_image_of_mem _ (mem_image_of_mem _ hzt)
      have hwo := mem_open_of_apply_mem hφ.1 ((seam_spec hu).1 hw)
        (hwe ▸ mem_image_of_mem φ hgo)
      exact hφ.1.2.1 hwo hgo hwe ▸ hw
    · refine (seam_spec hu).2.1.trans (closure_minimal (fun z hz => ?_) ?_)
      · obtain ⟨w, hw, hwe⟩ : φ z ∈ φ '' (g '' t) := by
          rw [himg, ← hue]
          exact mem_image_of_mem _ hz.1
        have hwo := mem_open_of_apply_mem hφ.1 (hgt hw) (hwe ▸ mem_image_of_mem φ hz.2)
        exact hφ.1.2.1 hwo hz.2 hwe ▸ hw
      · exact ((isCompact_holedDisc _ _).of_isClosed_subset (seam_spec ht).2.2
          (seam_spec ht).1 |>.image_of_continuousOn (hc.mono (seam_spec ht).1)).isClosed
  have hedge : ∀ k, edge k ∈ standardSeams := fun k =>
    PantsParity.range_edge ▸ mem_range_self k
  have hlabel : ∀ k, ∃ j, g '' edge k = edge j := fun k => by
    obtain ⟨j, hj⟩ := PantsParity.range_edge.symm ▸ (hperm (hedge k)).1
    exact ⟨j, hj.symm⟩
  choose f hf using hlabel
  have hedgeinj : Function.Injective edge := fun i j e => by
    by_contra hne
    have : corner i ∈ edge j := PantsParity.corner_mem_edge_iff.2 hne
    exact PantsParity.corner_mem_edge_iff.1 (e ▸ this) rfl
  have hfinj : Function.Injective f := fun i j e => hedgeinj <| by
    have h := (hf i).trans (e ▸ (hf j).symm)
    exact (hl.injOn.image_eq_image_iff (seam_spec (hedge i)).1 (seam_spec (hedge j)).1).1 h
  have hf0 : f 0 = 0 := hedgeinj <| by
    rw [← hf 0]
    refine injOn_seam_image hφ.1 (hperm (hedge 0)).1 (hedge 0) ?_
    beta_reduce
    rw [show edge 0 = segment ℝ outerPoint rightPoint from rfl, segment_symm ℝ outerPoint,
      (hperm (t := segment ℝ rightPoint outerPoint) (by simp [standardSeams])).2, h₀]
  -- the change of charts keeps the orientation of the triangle of seams
  have htri : SeamOrientation.triangle ⊆ holedDisc 2 pantsHoles := fun z hz => by
    rcases PantsParity.triangle_subset hz with h | h
    · exact openHoledDisc_subset 2 _ h
    · exact PantsModel.carrier_eq ▸
        (PantsModel.vertices_subset (PantsParity.range_corner ▸ h)).1
  have hcentre : centre ∈ openHoledDisc 2 pantsHoles :=
    (PantsParity.triangle_subset centre_mem).resolve_right fun ⟨k, hk⟩ =>
      centre_notMem_edge (k + 1)
        (hk ▸ PantsParity.corner_mem_edge_iff.2 (by fin_cases k <;> decide))
  have hgc := openHoledDisc_subset 2 pantsHoles hcentre
  have hopen := isOpen_openHoledDisc 2 pantsHoles
  have hev : ψ =ᶠ[𝓝 centre] φ ∘ g := by
    filter_upwards [hopen.mem_nhds hcentre] with w hw
    exact (heq (openHoledDisc_subset 2 _ hw)).symm
  have hor : IsOrientationPreservingAt g centre :=
    (preservesOrientationAt_comp_iff (hφ.1.2.2.2.1 _ ((ho _ hgc).2 hcentre)) hopen
      (hc.mono (openHoledDisc_subset 2 _)) (hl.injOn.mono (openHoledDisc_subset 2 _))
      hcentre).1 ((hψ.1.2.2.2.1 _ hcentre).congr hev)
  have hg : SeamOrientation.Positive g :=
    positive_of_isOrientationPreservingAt (hc.mono htri) (hl.injOn.mono htri) hor
  have hid : SeamOrientation.Positive id :=
    positive_of_isOrientationPreservingAt continuousOn_id (injOn_id _)
      (isOrientationPreservingAt_id _)
  have hcases : ∀ q : Fin 3 → Fin 3, Function.Injective q → q 0 = 0 →
      q = id ∨ q = Equiv.swap 1 2 := by decide
  rcases hcases f hfinj hf0 with e | e
  · obtain ⟨k, rfl⟩ := PantsParity.range_edge.symm ▸ hs
    rw [← (hperm (hedge k)).2, hf k, e, id]
  · exact (not_positive_swap hid hg (i := 1) (j := 2) (by decide) fun k => by
      rw [hf k, e, image_id]).elim

end FurtherTheory.LegoGraph
