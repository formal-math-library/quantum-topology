/-
Regions which contain the surface of a banded graph at level zero.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.CoreLines
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.EndFamily
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Flat
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CorePush
import Canon.Lemmas.TopManifold.FlatModels

/-!
# Regions round the surface of a banded graph

A region of the thickened surface contains the surface `P` of a banded graph at level zero, and
next to the univalent vertices nothing more.  A flat link of the region over a system of curves in
`P` has centre lines which can be pushed into `P`.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsLevelRegion`.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsLevelRegion.exists_near`: near their ends the rectangles of a
  flat link run inside `P`.
* `FurtherTheorems.GraphLikeBasis.IsLevelRegion.isCellCore_band`,
  `FurtherTheorems.GraphLikeBasis.IsLevelRegion.isCellCore_rect`: the centre lines run through the
  cells.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ} {N : Set (F × ℝ)}

/-- The region `N` contains the inside of the surface `P` of the banded graph `G` at level zero,
and next to the univalent vertices nothing more. -/
structure IsLevelRegion (G : StripGraph F nV nE) (N : Set (F × ℝ)) : Prop where
  /-- The inside of the surface is inside the region. -/
  mem : ∀ x ∈ interior G.pointSurface, (x, (0 : ℝ)) ∈ interior N
  /-- Next to a univalent vertex the inside of the region at level zero is inside the surface. -/
  tip : ∀ h ∈ G.pointEnds, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ᶠ x in 𝓝 (G.strip h.1 (if h.2 then 1 else 0, y)),
    (x, (0 : ℝ)) ∈ interior N → x ∈ interior G.pointSurface

/-- The cells of a banded graph are closed discs. -/
theorem nonempty_closedCell_homeomorph [T2Space F] (c : Fin nV ⊕ Fin nE) :
    Nonempty (closedCell G c ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rcases c with v | e
  · exact G.disc_homeomorph v
  · obtain ⟨φ, hφ, hinj, him, -⟩ := G.exists_strip_param e
    let f : Metric.closedBall (0 : ℂ) 1 → closedCell G (.inr e) := fun z =>
      ⟨φ z, him.subset (mem_image_of_mem φ z.2)⟩
    have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.1 hφ).subtype_mk _
    have hb : Function.Bijective f := ⟨fun z w h =>
      Subtype.ext (hinj z.2 w.2 (congrArg Subtype.val h)), fun ⟨x, hx⟩ => by
        obtain ⟨z, hz, rfl⟩ := him.superset hx
        exact ⟨⟨z, hz⟩, rfl⟩⟩
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact ⟨(hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)).symm.trans
      Complex.closedBallHomeomorphEuclidean⟩

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

omit [T2Space F] in
/-- An immersion of the plane is an embedding near a point. -/
theorem exists_openPartialHomeomorph {f : ℝ × ℝ → F} {q : ℝ × ℝ}
    (hf : ∀ᶠ y in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f y)
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q)) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) F, q ∈ Φ.source ∧ EqOn f Φ Φ.source := by
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q
  have hbij : Function.Bijective A := ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp)).1 h⟩
  obtain ⟨Φ, hq, he⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hf hbij
  exact ⟨Φ.toOpenPartialHomeomorph, hq, he⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The coloured points are not inside the region. -/
theorem IsLevelRegion.notMem_of_isColoured [IsManifold (𝓡 2) ∞ F] (hN : IsLevelRegion G N) {x : F}
    (hx : IsColoured G colour x) : (x, (0 : ℝ)) ∉ interior N := by
  obtain ⟨e, d, i, hcard, rfl⟩ := hx
  intro h
  have h1 := (hN.tip (e, d) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard⟩) _
    (cableCentre_mem_Ioo i)).self_of_nhds h
  refine end_notMem_interior (G := G) hcard (cableCentre_mem_Ioo i) ?_
  have hd : endCoord d 0 = if d then (1 : ℝ) else 0 := by cases d <;> simp [endCoord]
  rwa [hd]

/-- An end of a strand inside the region is inside the surface. -/
theorem IsLevelRegion.mem_interior_of_mem_marks (hN : IsLevelRegion G N) {x : F}
    (hx : x ∈ marks G colour) (h : (x, (0 : ℝ)) ∈ interior N) : x ∈ interior G.pointSurface := by
  obtain ⟨e, b, k, rfl⟩ := hx
  obtain ⟨E, -, -, -, hE, -, -, hP⟩ := exists_gateChart (G := G) colour e b k
  exact hP (fun hcard => hN.notMem_of_isColoured ⟨e, b, k, hcard, rfl⟩ h) hE

variable {k n m : ℕ} {ξ : Fin k → ℝ → F × ℝ} {b : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F}
  (hN : IsLevelRegion G N)
  (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)))

include hN h

/-- **Near their ends the rectangles of a flat link run inside the surface.** -/
theorem IsLevelRegion.exists_near (hξ : G.IsPointCable colour ξ) :
    ∃ η > (0 : ℝ), ∀ j, ∀ p ∈ bandRect, (0 < p.1 ∧ p.1 < η) ∨ (1 - η < p.1 ∧ p.1 < 1) →
      a j p ∈ interior G.pointSurface := by
  have key : ∀ j, ∃ η > (0 : ℝ), ∀ p ∈ bandRect, (0 < p.1 ∧ p.1 < η) ∨ (1 - η < p.1 ∧ p.1 < 1) →
      a j p ∈ interior G.pointSurface := by
    intro j
    let V : Set F := {x | ∀ᶠ y in 𝓝 x, (y, (0 : ℝ)) ∈ interior N → y ∈ interior G.pointSurface}
    have hV : IsOpen V := isOpen_setOfPred_eventually_nhds
    obtain ⟨hs, -, -, hin⟩ := flat_arc_facts h j
    let K₀ : Set (ℝ × ℝ) := ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1
    obtain ⟨ε, hε, hεV⟩ := exists_pos_forall_rect_mem (g := fun _ => a j) (O := V) (K₀ := K₀)
      (hs.continuousOn.comp continuousOn_snd fun q hq => hq.2) hV
      ((toFinite _).isCompact.prod isCompact_Icc)
      (prod_mono_left (by rintro x (rfl | rfl) <;> simp)) (fun u _ p hp => by
        obtain ⟨e, c, y, hc, hy, he⟩ := flat_arc_ends h hξ j p.1 hp.1
        show a j (p.1, p.2) ∈ V
        rw [he p.2 hp.2]
        exact hN.tip (e, c) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩) _ (hy p.2 hp.2))
    refine ⟨min ε 1, lt_min hε one_pos, fun p hp hn => ?_⟩
    have hε1 : min ε 1 ≤ 1 := min_le_right _ _
    have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := by
      rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hn' : (0 < p.1 ∧ p.1 < ε) ∨ (1 - ε < p.1 ∧ p.1 < 1) :=
      hn.imp (fun h => And.intro h.1 (h.2.trans_le (min_le_left ε 1))) fun h =>
        And.intro (by linarith [h.1, min_le_left ε 1]) h.2
    have hmem : a j p ∈ V := by
      rcases hn' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hεV 0 ⟨le_rfl, zero_le_one⟩ p hp (0, p.2) ⟨by simp, hp.2⟩ (by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos h1]
          exact max_lt h2 hε)
      · exact hεV 0 ⟨le_rfl, zero_le_one⟩ p hp (1, p.2) ⟨by simp, hp.2⟩ (by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_neg (by linarith)]
          exact max_lt (by linarith) hε)
    exact hmem.self_of_nhds (hin p.1 hp1 p.2 hp.2)
  choose η hη hη' using key
  obtain ⟨ε, hε, hle⟩ := NormalBand.exists_pos_forall_le η hη
  exact ⟨ε, hε, fun j p hp hn => hη' j p hp (hn.imp (fun h => ⟨h.1, h.2.trans_le (hle j)⟩)
    fun h => ⟨by linarith [hle j, h.1], h.2⟩)⟩

/-- **The centre line of a closed band runs through the cells**, apart from the ends of strands. -/
theorem IsLevelRegion.isCellCore_band (hP : coreSet b a ⊆ G.pointSurface)
    (hC : IsCellSystem G colour (coreSet b a)) (i : Fin n) :
    IsCellCore (closedCell G) {c | InSurface G c} G.pointSurface (b i)
      {s | b i (s, 0) ∈ marks G colour} := by
  obtain ⟨hs, -, himm, -, hin⟩ := flat_loop_facts h i
  have hc : Continuous fun s : ℝ => b i (s, 0) := hs.continuous.comp (Continuous.prodMk_left 0)
  refine ⟨finite_marks.isClosed.preimage hc, fun s _ => exists_openPartialHomeomorph
    (Eventually.of_forall fun y => hs y) (himm s), fun s hs' => ?_, fun s hs' => ?_⟩
  · have hx : b i (s, 0) ∈ coreSet b a := .inl ⟨i, s, rfl⟩
    obtain ⟨c, hc, hxc⟩ := exists_cell_of_mem (hP hx)
    exact ⟨c, hc, fun c' => ⟨fun h' => cell_unique hC hx hs' h' hxc, fun h' => h' ▸ hxc⟩⟩
  · filter_upwards [hc.continuousAt.eventually_mem
      (isOpen_interior.mem_nhds (hN.mem_interior_of_mem_marks hs' (hin s)))] with s' h _ using h

/-- **The centre line of a rectangle runs through the cells**, apart from its ends and the ends of
strands. -/
theorem IsLevelRegion.isCellCore_rect (hP : coreSet b a ⊆ G.pointSurface)
    (hC : IsCellSystem G colour (coreSet b a)) {η : ℝ} (hη : 0 < η) (j : Fin m)
    (hnear : ∀ p ∈ bandRect, (0 < p.1 ∧ p.1 < η) ∨ (1 - η < p.1 ∧ p.1 < 1) →
      a j p ∈ interior G.pointSurface) :
    IsCellCore (closedCell G) {c | InSurface G c} G.pointSurface (a j)
      (Iic (η / 2) ∪ Ici (1 - η / 2) ∪ {s ∈ Icc (0 : ℝ) 1 | a j (s, 0) ∈ marks G colour}) := by
  obtain ⟨hs, himm, -, hin⟩ := flat_arc_facts h j
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc : ContinuousOn (fun s : ℝ => a j (s, 0)) (Icc 0 1) :=
    hs.continuousOn.comp (Continuous.prodMk_left 0).continuousOn fun s hs => ⟨hs, h0⟩
  have hout : ∀ s ∉ Iic (η / 2) ∪ Ici (1 - η / 2) ∪
      {s ∈ Icc (0 : ℝ) 1 | a j (s, 0) ∈ marks G colour},
      s ∈ Ioo (η / 2) (1 - η / 2) ∧ s ∈ Ioo (0 : ℝ) 1 ∧ a j (s, 0) ∉ marks G colour := by
    intro s hs'
    simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at hs'
    have h1 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs'.1.1], by linarith [hs'.1.2]⟩
    exact ⟨hs'.1, h1, fun hm => hs'.2 ⟨Ioo_subset_Icc_self h1, hm⟩⟩
  have hnhds : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bandRect ∈ 𝓝 q := fun s hs' => by
    have h1 : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs', by norm_num⟩
    filter_upwards [h1] with q hq
    exact mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  refine ⟨(isClosed_Iic.union isClosed_Ici).union
    (hc.preimage_isClosed_of_isClosed isClosed_Icc finite_marks.isClosed), fun s hs' => ?_,
    fun s hs' => ?_, fun s hs' => ?_⟩
  · obtain ⟨-, h1, -⟩ := hout s hs'
    refine exists_openPartialHomeomorph ((hnhds s h1).mono fun q hq => hs.contMDiffAt hq) ?_
    rw [← mfderivWithin_of_mem_nhds (hnhds s h1).self_of_nhds]
    exact himm _ ⟨Ioo_subset_Icc_self h1, h0⟩
  · obtain ⟨-, h1, h2⟩ := hout s hs'
    have hx : a j (s, 0) ∈ coreSet b a := .inr ⟨j, s, h1.1.le, h1.2.le, rfl⟩
    obtain ⟨c, hc, hxc⟩ := exists_cell_of_mem (hP hx)
    exact ⟨c, hc, fun c' => ⟨fun h' => cell_unique hC hx h2 h' hxc, fun h' => h' ▸ hxc⟩⟩
  · by_cases he : s ∈ Icc (3 * η / 4) (1 - 3 * η / 4)
    · have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [he.1], by linarith [he.2]⟩
      have hm : a j (s, 0) ∈ marks G colour := by
        rcases hs' with (h1 | h1) | h1
        · exact absurd (show s ≤ η / 2 from h1) (by linarith [he.1])
        · exact absurd (show 1 - η / 2 ≤ s from h1) (by linarith [he.2])
        · exact h1.2
      filter_upwards [(hc.continuousAt (Icc_mem_nhds hs1.1 hs1.2)).eventually_mem
        (isOpen_interior.mem_nhds (hN.mem_interior_of_mem_marks hm (hin s hs1 0 h0)))]
        with s' h' _ using h'
    · have h1 : ∀ᶠ s' in 𝓝 s, s' < η ∨ 1 - η < s' := by
        rcases not_and_or.1 he with h' | h'
        · filter_upwards [Iio_mem_nhds (show s < η by linarith)] with s' h using .inl h
        · filter_upwards [Ioi_mem_nhds (show 1 - η < s by linarith)] with s' h using .inr h
      filter_upwards [h1] with s' h' hn
      obtain ⟨-, h2, -⟩ := hout s' hn
      exact hnear (s', 0) ⟨Ioo_subset_Icc_self h2, h0⟩ (h'.imp (fun h => ⟨h2.1, h⟩)
        fun h => ⟨h, h2.2⟩)

end FurtherTheorems.GraphLikeBasis
