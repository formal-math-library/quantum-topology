/-
A diffeomorphism of a torus from a map of cells.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CellMap
import Canon.Lemmas.Jordan.Subdivision
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Homotopy.Basic

/-!
# The diffeomorphism of the torus

A surface covered by the plane with the Gaussian integers as fibres is the cell of a pair of loops
with opposite edges glued, once the complement of the loops is connected.  The map of the cells of
two pairs with one frame descends to a diffeomorphism which is the identity near the base point,
carries the loops to the others and is homotopic to the identity.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.LoopPair.HasFrame.exists_diffeomorph`.
-/

open Set Filter Topology Function Jordan
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer.LoopPair

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] {P P' : LoopPair}
  {K : CornerFrame} {π : ℂ → Y}

omit [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] in
/-- The graph of a pair goes onto the image of its boundary. -/
private theorem image_graph (hper : ∀ a b, π a = π b ↔ a - b ∈ lattice) (Q : LoopPair) :
    π '' Q.graph = π '' Q.boundary := by
  refine Subset.antisymm ?_ (image_mono Q.boundary_subset_graph)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.1 hi
  refine ⟨0 + Q.path i t, ?_, (hper _ _).2 (by simpa using neg_mem hw)⟩
  fin_cases i
  exacts [Or.inl (Or.inl ⟨t, ht, rfl⟩), Or.inr (Or.inl ⟨t, ht, rfl⟩)]

omit [ChartedSpace ℂ Y] in
/-- The cell less its boundary covers the complement of the loops once. -/
private theorem bijOn_inside (hπ : IsLocalHomeomorph π) (hper : ∀ a b, π a = π b ↔ a - b ∈ lattice)
    (Q : LoopPair) (hc : IsPreconnected (π '' Q.graph)ᶜ) :
    BijOn π (inside Q.boundary) (π '' Q.graph)ᶜ := by
  have hmaps : MapsTo π (inside Q.boundary) (π '' Q.graph)ᶜ := by
    rintro z hz ⟨x, hx, e⟩
    refine disjoint_left.1 Q.disjoint_inside_graph hz ?_
    simpa using Q.add_mem_graph hx ((hper z x).1 e.symm)
  refine ⟨hmaps, fun a ha b hb e => ?_, ?_⟩
  · by_contra hne
    exact Q.add_notMem_inside hb ((hper a b).1 e) (sub_ne_zero.2 hne) (by simpa using ha)
  have hJ := Q.isJordanCurve_boundary
  have hcell : IsCompact (cell Q.boundary) := hJ.isCompact_cell
  have hopen : IsOpen (π '' inside Q.boundary) :=
    hπ.isOpenMap _ (isOpen_inside hJ.isCompact.isClosed)
  have hne : ((π '' Q.graph)ᶜ ∩ π '' inside Q.boundary).Nonempty := by
    obtain ⟨γ, hγ, hγi, hγr⟩ := hJ
    obtain ⟨z, hz⟩ : (inside Q.boundary).Nonempty :=
      hγr ▸ (isConnected_inside_range hγ hγi).nonempty
    exact ⟨π z, hmaps hz, mem_image_of_mem π hz⟩
  have hcover : (π '' Q.graph)ᶜ ⊆ π '' inside Q.boundary ∪ (π '' cell Q.boundary)ᶜ := fun x hx => by
    by_cases hxc : x ∈ π '' cell Q.boundary
    · obtain ⟨z, hz | hz, rfl⟩ := hxc
      exacts [Or.inl (mem_image_of_mem π hz), absurd ⟨z, Q.boundary_subset_graph hz, rfl⟩ hx]
    · exact Or.inr hxc
  intro y hy
  by_contra hyn
  obtain ⟨w, -, hw', hwo⟩ := hc _ _ hopen (hcell.image hπ.continuous).isClosed.isOpen_compl hcover
    hne ⟨y, hy, (hcover hy).resolve_left hyn⟩
  exact hwo (image_mono subset_union_left hw')

/-- **The diffeomorphism.** -/
theorem HasFrame.exists_diffeomorph (h : P.HasFrame K) (h' : P'.HasFrame K)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π)
    (hper : ∀ a b, π a = π b ↔ a - b ∈ lattice) (hc : IsPreconnected (π '' P.graph)ᶜ)
    (hc' : IsPreconnected (π '' P'.graph)ᶜ) :
    ∃ g : Y ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y, (∀ᶠ y in 𝓝 (π 0), g y = y) ∧
      (∀ i, g '' (π '' (P.path i '' Icc 0 1)) = π '' (P'.path i '' Icc 0 1)) ∧
      (g : C(Y, Y)).Homotopic (ContinuousMap.id Y) := by
  classical
  obtain ⟨W, F, G, hW, hgW, hFper, hFs, hFp, hF0, hGc, hGb, hGs, hGF⟩ := h.exists_cellMap h'
  set J := P.boundary
  have hJ := P.isJordanCurve_boundary
  have hcell : IsCompact (cell J) := hJ.isCompact_cell
  have hbij := bijOn_inside hπ.isLocalHomeomorph hper P hc
  have hbij' := bijOn_inside hπ.isLocalHomeomorph hper P' hc'
  have hcov : ∀ y, ∃ z ∈ cell J, π z = y := fun y => by
    by_cases hy : y ∈ π '' P.graph
    · rw [image_graph hper] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z, Or.inr hz, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hbij.surjOn hy
      exact ⟨z, Or.inl hz, rfl⟩
  choose L hLc hLπ using hcov
  have hFJ : ∀ z ∈ J, G z = F z := fun z hz =>
    (eventually_nhdsSet_iff_forall.1 hGF z hz).self_of_nhds
  -- points of the cell over one point are moved alike
  have hdiff : ∀ z ∈ cell J, ∀ x ∈ cell J, z - x ∈ lattice → G z - z = G x - x := by
    intro z hz x hx hl
    rcases eq_or_ne z x with rfl | hne
    · rfl
    obtain ⟨hzb, hxb⟩ := P.mem_boundary_of_sub_mem hz hx hl hne
    rw [hFJ z hzb, hFJ x hxb]
    have := (hFper x (hgW (P.boundary_subset_graph hxb)) _ hl).2
    rw [add_sub_cancel] at this
    rw [this]
    ring
  let g : Y → Y := fun y => π (G (L y))
  have hg : ∀ z ∈ cell J, g (π z) = π (G z) := fun z hz => by
    have hl : L (π z) - z ∈ lattice := (hper _ _).1 (hLπ _)
    refine (hper _ _).2 ?_
    rwa [show G (L (π z)) - G z = L (π z) - z by
      linear_combination hdiff _ (hLc _) z hz hl]
  -- near each point of the cell a local diffeomorphism upstairs
  have hlift : ∀ z ∈ cell J, ∃ H : ℂ → ℂ, ContDiffAt ℝ ∞ H z ∧ Injective (fderiv ℝ H z) ∧
      ∀ᶠ x in 𝓝 z, g (π x) = π (H x) := by
    intro z hz
    rcases hz with hz | hz
    · refine ⟨G, (hGs z hz).1, (hGs z hz).2, ?_⟩
      filter_upwards [(isOpen_inside hJ.isCompact.isClosed).mem_nhds hz] with x hx
      exact hg x (Or.inl hx)
    obtain ⟨N, hNG, hNo, hNJ⟩ : ∃ N, (∀ x ∈ N, G x = F x) ∧ IsOpen N ∧ J ⊆ N := by
      obtain ⟨N, hNo, hNJ, hN⟩ := eventually_nhdsSet_iff_exists.1 hGF
      exact ⟨N, hN, hNo, hNJ⟩
    have hzW : z ∈ W := hgW (P.boundary_subset_graph hz)
    refine ⟨F, (hFs z hzW).1, (hFs z hzW).2, ?_⟩
    have hfar : π z ∉ π '' (cell J \ N) := by
      rintro ⟨x, ⟨hx | hx, hxN⟩, e⟩
      · exact hbij.mapsTo hx ⟨z, P.boundary_subset_graph hz, e.symm⟩
      · exact hxN (hNJ hx)
    filter_upwards [hW.mem_nhds hzW, hπ.isLocalHomeomorph.continuous.continuousAt.preimage_mem_nhds
      (((hcell.diff hNo).image hπ.isLocalHomeomorph.continuous).isClosed.isOpen_compl.mem_nhds
        hfar)] with x hxW hx
    have hLN : L (π x) ∈ N := by
      by_contra hn
      exact hx ⟨_, ⟨hLc _, hn⟩, hLπ _⟩
    have hl : L (π x) - x ∈ lattice := (hper _ _).1 (hLπ _)
    have := (hFper x hxW _ hl).2
    rw [add_sub_cancel] at this
    refine (hper _ _).2 ?_
    rwa [hNG _ hLN, this, add_sub_cancel_left]
  have hloc : ∀ y, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g y ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g y) := by
    intro y
    obtain ⟨H, hH, hHi, hev⟩ := hlift _ (hLc y)
    set e := (hπ (L y)).localInverse
    have hyt : y ∈ e.source := by
      have := (hπ (L y)).localInverse_mem_source
      rwa [hLπ] at this
    have hes : e y = L y := by
      have := (hπ (L y)).localInverse_left_inv (hπ (L y)).localInverse_mem_target
      rwa [hLπ] at this
    have heq : g =ᶠ[𝓝 y] fun x => π (H (e x)) := by
      have hc : ContinuousAt e y :=
        e.contMDiffOn.continuousOn.continuousAt (e.open_source.mem_nhds hyt)
      filter_upwards [e.open_source.mem_nhds hyt, hc.eventually (hes.symm ▸ hev)] with x hx hx'
      rw [← hx', (hπ (L y)).localInverse_right_inv hx]
    have hπH : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => π (H x)) (L y) :=
      (hπ.contMDiff _).comp (L y) hH.contMDiffAt
    have hge : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g y :=
      (ContMDiffAt.comp (g := fun x => π (H x)) (f := e) y (by rw [hes]; exact hπH)
        (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hyt))).congr_of_eventuallyEq heq
    refine ⟨hge, ?_⟩
    have hcomp : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ π) (L y)) := by
      have hHs : Surjective (fderiv ℝ H (L y)) := LinearMap.injective_iff_surjective.1
        (show Injective (fderiv ℝ H (L y)).toLinearMap from hHi)
      have hev' : g ∘ π =ᶠ[𝓝 (L y)] π ∘ H := hev
      rw [hev'.mfderiv_eq,
        mfderiv_comp _ ((hπ.contMDiff _).mdifferentiableAt (by simp))
          (hH.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact (((hπ (H (L y))).mfderivToContinuousLinearEquiv (by simp)).bijective).comp
        ⟨hHi, hHs⟩
    have hgπ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (π (L y)) := by
      rw [hLπ]; exact hge.mdifferentiableAt (by simp)
    have hc₂ : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ π) (L y) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (π (L y))).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (L y)) :=
      mfderiv_comp (L y) hgπ ((hπ.contMDiff _).mdifferentiableAt (by simp))
    rw [hc₂] at hcomp
    have hπb := ((hπ (L y)).mfderivToContinuousLinearEquiv (by simp)).bijective
    have := (Function.Bijective.of_comp_iff _ hπb).1 hcomp
    rwa [hLπ] at this
  -- the loops go to the loops
  have hedge : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, P.path i t ∈ J ∧ g (π (P.path i t)) = π (P'.path i t) := by
    intro i t ht
    have hmem : P.path i t ∈ J := by
      fin_cases i
      exacts [Or.inl (Or.inl ⟨t, ht, zero_add _⟩), Or.inr (Or.inl ⟨t, ht, zero_add _⟩)]
    exact ⟨hmem, by rw [hg _ (Or.inr hmem), hFJ _ hmem, hFp i t ht]⟩
  have hΓ : ∀ Q : LoopPair, ∀ y ∈ π '' Q.graph, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, π (Q.path i t) = y := by
    rintro Q _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.1 hi
    exact ⟨i, t, ht, (hper _ _).2 (by simpa using neg_mem hw)⟩
  have hgout : ∀ z ∈ inside J, g (π z) ∉ π '' P'.graph := fun z hz => by
    rw [hg z (Or.inl hz)]
    exact hbij'.mapsTo (hGb.mapsTo hz)
  have hgin : ∀ y ∈ π '' P.graph, g y ∈ π '' P'.graph := fun y hy => by
    obtain ⟨i, t, ht, rfl⟩ := hΓ P y hy
    rw [(hedge i t ht).2]
    exact mem_image_of_mem π (P'.edge_subset_graph i (zero_mem _) ⟨t, ht, zero_add _⟩)
  have hgbij : Bijective g := by
    refine ⟨fun a b e => ?_, fun y => ?_⟩
    · by_cases ha : a ∈ π '' P.graph
      · by_cases hb : b ∈ π '' P.graph
        · obtain ⟨i, t, ht, rfl⟩ := hΓ P a ha
          obtain ⟨j, s, hs, rfl⟩ := hΓ P b hb
          rw [(hedge i t ht).2, (hedge j s hs).2, hper] at e
          rcases P'.eq_of_sub_mem ht hs e with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
          · have hend : ∀ (l : Fin 2) (r : ℝ), r ∈ Icc (0 : ℝ) 1 → P'.path l r ∈ lattice →
                P.path l r ∈ lattice := fun l r hr hrl => by
              rcases P'.eq_zero_or_one_of_mem_lattice hr hrl with rfl | rfl
              · rw [P.start]; exact zero_mem _
              · rw [P.finish]; exact step_mem_lattice l
            exact (hper _ _).2 (sub_mem (hend i t ht h1) (hend j s hs h2))
          · rfl
        · obtain ⟨z, hz, rfl⟩ := hbij.surjOn hb
          exact absurd (e ▸ hgin a ha) (hgout z hz)
      · obtain ⟨z, hz, rfl⟩ := hbij.surjOn ha
        by_cases hb : b ∈ π '' P.graph
        · exact absurd (e ▸ hgin b hb) (hgout z hz)
        · obtain ⟨x, hx, rfl⟩ := hbij.surjOn hb
          rw [hg z (Or.inl hz), hg x (Or.inl hx)] at e
          rw [hGb.injOn hz hx (hbij'.injOn (hGb.mapsTo hz) (hGb.mapsTo hx) e)]
    · by_cases hy : y ∈ π '' P'.graph
      · obtain ⟨i, t, ht, rfl⟩ := hΓ P' y hy
        exact ⟨_, (hedge i t ht).2⟩
      · obtain ⟨x, hx, rfl⟩ := hbij'.surjOn hy
        obtain ⟨z, hz, rfl⟩ := hGb.surjOn hx
        exact ⟨π z, hg z (Or.inl hz)⟩
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (fun y => (hloc y).1) hgbij fun y => (hloc y).2
  refine ⟨Φ, ?_, fun i => ?_, ?_⟩
  · have h0 : (0 : ℂ) ∈ J := Or.inl (Or.inl (P.left_mem_edge 0 0))
    have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), g (π x) = π x := by
      obtain ⟨N, hNo, hNJ, hN⟩ := eventually_nhdsSet_iff_exists.1 hGF
      have hfar : π 0 ∉ π '' (cell J \ N) := by
        rintro ⟨x, ⟨hx | hx, hxN⟩, e⟩
        · exact hbij.mapsTo hx ⟨0, P.boundary_subset_graph h0, e.symm⟩
        · exact hxN (hNJ hx)
      filter_upwards [hF0, hW.mem_nhds (hgW (P.boundary_subset_graph h0)),
        hπ.isLocalHomeomorph.continuous.continuousAt.preimage_mem_nhds
          (((hcell.diff hNo).image hπ.isLocalHomeomorph.continuous).isClosed.isOpen_compl.mem_nhds
            hfar)] with x hx0 hxW hx
      have hLN : L (π x) ∈ N := by
        by_contra hn
        exact hx ⟨_, ⟨hLc _, hn⟩, hLπ _⟩
      have hl : L (π x) - x ∈ lattice := (hper _ _).1 (hLπ _)
      have := (hFper x hxW _ hl).2
      rw [add_sub_cancel, hx0, add_sub_cancel] at this
      show π (G (L (π x))) = π x
      rw [hN _ hLN, this, hLπ]
    rw [← (hπ.isLocalHomeomorph).map_nhds_eq 0]
    exact h1.mono fun x hx => (congrFun hΦ (π x)).trans hx
  · simp only [image_image]
    exact image_congr fun t ht => (congrFun hΦ _).trans (hedge i t ht).2
  · -- the straight line homotopy in the cell
    have : CompactSpace (cell J) := isCompact_iff_compactSpace.1 hcell
    let q : C(I × cell J, I × Y) := ⟨fun p => (p.1, π p.2),
      continuous_fst.prodMk (hπ.isLocalHomeomorph.continuous.comp
        (continuous_subtype_val.comp continuous_snd))⟩
    have hq : IsQuotientMap q := (q.continuous.isClosedMap).isQuotientMap q.continuous fun p =>
      ⟨(p.1, ⟨L p.2, hLc p.2⟩), Prod.ext rfl (hLπ p.2)⟩
    let Hm : I × Y → Y := fun p => π (G (L p.2) + (p.1 : ℝ) • (L p.2 - G (L p.2)))
    have hHm : ∀ p : I × cell J, Hm (q p) =
        π (G p.2 + (p.1 : ℝ) • ((p.2 : ℂ) - G p.2)) := by
      rintro ⟨s, z, hz⟩
      have hl : L (π z) - z ∈ lattice := (hper _ _).1 (hLπ _)
      have hd := hdiff _ (hLc _) z hz hl
      refine (hper _ _).2 ?_
      show G (L (π z)) + (s : ℝ) • (L (π z) - G (L (π z))) - (G z + (s : ℝ) • (z - G z)) ∈ _
      rw [show L (π z) - G (L (π z)) = z - G z by linear_combination -hd,
        show G (L (π z)) + (s : ℝ) • (z - G z) - (G z + (s : ℝ) • (z - G z)) = L (π z) - z by
          linear_combination hd]
      exact hl
    have hHc : Continuous Hm := by
      rw [hq.continuous_iff, show Hm ∘ q = _ from funext hHm]
      have hGz : Continuous fun p : I × cell J => G p.2 :=
        hGc.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p => p.2.2
      exact hπ.isLocalHomeomorph.continuous.comp (hGz.add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((continuous_subtype_val.comp continuous_snd).sub hGz)))
    exact ⟨{ toFun := Hm
             continuous_toFun := hHc
             map_zero_left := fun y => by simp [Hm, hΦ, g]
             map_one_left := fun y => by simp [Hm, hLπ] }⟩

end FloerTheory.BorderedUniqueness.Baer.LoopPair

end
