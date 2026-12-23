/-
The centre lines of a flat relative link as cores of a system of curves through the cells.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.CellWalk
import Canon.Lemmas.Skein.RelFibred.Junction
import Canon.Skein.Relative

/-!
# Centre lines of flat links

The bands of a flat relative link between the cables of the coloured points have centre lines
which, if they form a system of curves through the cells, are cores in the sense of
`FurtherTheory.ColouredRelUnique.IsCore`: the rectangles run from coloured point to coloured point
and each closed band passes a marked point, since a component of the system in a cell has two ends
of strands.

## Main results

* `FurtherTheory.ColouredRelUnique.IsFlatParam.arc_isCore`,
  `FurtherTheory.ColouredRelUnique.IsFlatParam.loop_isCore`: the centre lines are cores.
* `FurtherTheory.ColouredRelUnique.IsFlatParam.exists_loop_mark`: a closed band passes a marked
  point.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.StripGraph

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {k n m : ℕ} {ξ : Fin k → ℝ → F × ℝ}
  {b : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F} {C : Set F}

/-- A parametrisation of a flat link in the surface cut off at the points. -/
abbrev IsFlatParam (G : StripGraph F nV nE) (ξ : Fin k → ℝ → F × ℝ) (b : Fin n → ℝ × ℝ → F)
    (a : Fin m → ℝ × ℝ → F) : Prop :=
  IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
    (fun i q => (b i q, (0 : ℝ))) fun j q => (a j q, (0 : ℝ))

/-- The union of the centre lines. -/
abbrev coreSet (b : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F) : Set F :=
  {x | (∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x}

/-- A point of a cable at a univalent vertex. -/
def IsColoured (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (x : F) : Prop :=
  ∃ e d i, (G.halfEdges (G.ends e d)).card = 1 ∧ x = G.endPoint colour e d i

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A coloured point is a marked point. -/
theorem IsColoured.mem_marks {x : F} (hx : IsColoured G colour x) : x ∈ marks G colour := by
  obtain ⟨e, d, i, -, rfl⟩ := hx
  exact ⟨e, d, i, rfl⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The centre of a framed point is a coloured point. -/
theorem isColoured_centre (hξ : G.IsPointCable colour ξ) (i : Fin k) :
    IsColoured G colour (ξ i 0).1 := by
  obtain ⟨φ, hφ⟩ := hξ
  obtain ⟨σ, -, hi⟩ := hφ i
  refine ⟨_, _, (φ i).2, (Finset.mem_filter.1 (φ i).1.2).2, ?_⟩
  rw [hi 0 ⟨by norm_num, zero_le_one⟩]
  simp [StripGraph.endPoint, cableStrand]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A coloured point is the centre of a framed point. -/
theorem exists_centre (hξ : G.IsPointCable colour ξ) {x : F} (hx : IsColoured G colour x) :
    ∃ i, (ξ i 0).1 = x := by
  obtain ⟨φ, hφ⟩ := hξ
  obtain ⟨e, d, l, hv, rfl⟩ := hx
  have hmem : (e, d) ∈ G.pointEnds := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  refine ⟨φ.symm ⟨⟨(e, d), hmem⟩, l⟩, ?_⟩
  obtain ⟨σ, -, hi⟩ := hφ (φ.symm ⟨⟨(e, d), hmem⟩, l⟩)
  rw [hi 0 ⟨by norm_num, zero_le_one⟩]
  rw [Equiv.apply_symm_apply]
  simp [StripGraph.endPoint, cableStrand]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Framed points with one centre are the same. -/
theorem centre_injective (hξ : G.IsPointCable colour ξ) :
    Function.Injective fun i => (ξ i 0).1 := by
  obtain ⟨φ, hφ⟩ := hξ
  intro i i' he
  obtain ⟨σ, -, hi⟩ := hφ i
  obtain ⟨σ', -, hi'⟩ := hφ i'
  simp only [hi 0 ⟨by norm_num, zero_le_one⟩, hi' 0 ⟨by norm_num, zero_le_one⟩, cableStrand,
    mul_zero, zero_div, add_zero] at he
  obtain ⟨h1, h2⟩ := (G.endPoint_eq_iff colour).1 he
  refine φ.injective ?_
  generalize φ i = q at h1 h2 ⊢
  generalize φ i' = q' at h1 h2 ⊢
  obtain ⟨⟨h, hh⟩, l⟩ := q
  obtain ⟨⟨h', hh'⟩, l'⟩ := q'
  obtain rfl : h = h' := h1
  obtain rfl : l = l' := Fin.ext h2
  rfl

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [T2Space F] in
/-- The centre line of a rectangle turned by a half turn is the same line. -/
theorem rectFlip_line_image (f : ℝ × ℝ → F) (r : Bool) :
    (fun s => f (KRel.rectFlip r (s, 0))) '' Icc (0 : ℝ) 1 =
      (fun s => f (s, 0)) '' Icc (0 : ℝ) 1 := by
  cases r
  · simp
  · have h : (fun s : ℝ => 1 - s) '' Icc 0 1 = Icc 0 1 := by simp
    conv_rhs => rw [← h, image_image]
    simp

namespace IsFlatParam

/-- The centre line of a closed band has period one. -/
theorem periodic (h : IsFlatParam G ξ b a) (i : Fin n) (s r : ℝ) :
    b i (s + 1, r) = b i (s, r) :=
  congrArg Prod.fst (h.1.2.1 i s r)

/-- The maps of the closed bands are continuous. -/
theorem continuous_band (h : IsFlatParam G ξ b a) (i : Fin n) : Continuous (b i) :=
  continuous_fst.comp (h.1.1 i).continuous

/-- The maps of the rectangles are continuous. -/
theorem continuousOn_rect (h : IsFlatParam G ξ b a) (j : Fin m) :
    ContinuousOn (a j) bandRect :=
  continuous_fst.comp_continuousOn (h.2.2.1 j).continuousOn

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A point of the centre line of the parameter rectangle. -/
theorem mem_rect {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ((s, 0) : ℝ × ℝ) ∈ bandRect :=
  ⟨hs, by norm_num, zero_le_one⟩

/-- Two centre lines of rectangles meet only trivially. -/
theorem rect_inj (h : IsFlatParam G ξ b a) {j j' : Fin m} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (he : a j (s, 0) = a j' (s', 0)) :
    j = j' ∧ s = s' := by
  obtain ⟨hj, hp⟩ := h.2.2.2.2.1 j j' _ (mem_rect hs) _ (mem_rect hs') (Prod.ext he rfl)
  exact ⟨hj, congrArg Prod.fst hp⟩

/-- Two centre lines of closed bands meet only trivially. -/
theorem band_inj (h : IsFlatParam G ξ b a) {i i' : Fin n} {s s' : ℝ}
    (he : b i (s, 0) = b i' (s', 0)) : i = i' ∧ ∃ z : ℤ, s' = s + z := by
  obtain ⟨hi, -, hz⟩ := h.1.2.2.2.1 i i' s 0 s' 0 (by norm_num) (by norm_num) (Prod.ext he rfl)
  exact ⟨hi, hz⟩

/-- A closed band does not meet a rectangle. -/
theorem band_ne_rect (h : IsFlatParam G ξ b a) (i : Fin n) {j : Fin m} (s : ℝ) {s' : ℝ}
    (hs' : s' ∈ Icc (0 : ℝ) 1) : b i (s, 0) ≠ a j (s', 0) := fun he =>
  h.2.2.2.2.2.1 i j s 0 (by norm_num) _ (mem_rect hs') (Prod.ext he rfl)

/-- Closed bands lie inside the surface. -/
theorem band_mem_interior (h : IsFlatParam G ξ b a) (i : Fin n) (s : ℝ) :
    b i (s, 0) ∈ interior G.pointSurface := by
  have := h.2.1 i s 0 (by norm_num)
  rw [interior_prod_eq] at this
  exact this.1

/-- The rectangles lie inside the surface between their ends. -/
theorem rect_mem_interior (h : IsFlatParam G ξ b a) (j : Fin m) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : a j (s, 0) ∈ interior G.pointSurface := by
  obtain ⟨hN, hB⟩ := h.2.2.2.2.2.2.1 j _ (mem_rect (Ioo_subset_Icc_self hs))
  have hi : (a j (s, 0), (0 : ℝ)) ∈ interior (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) := by
    by_contra hni
    rcases hB.1 (Or.inl ⟨subset_closure hN, hni⟩) with h0 | h1
    exacts [hs.1.ne' h0, hs.2.ne h1]
  rw [interior_prod_eq] at hi
  exact hi.1

/-- The ends of the rectangles are coloured points. -/
theorem rect_end (hξ : G.IsPointCable colour ξ) (h : IsFlatParam G ξ b a) (j : Fin m) :
    IsColoured G colour (a j (0, 0)) ∧ IsColoured G colour (a j (1, 0)) := by
  obtain ⟨i, i', hii⟩ := h.2.2.2.2.2.2.2.1 j
  obtain ⟨h0, h1⟩ := hii 0 ⟨by norm_num, zero_le_one⟩
  rw [neg_zero] at h0
  rw [show a j (0, 0) = (ξ i 0).1 from congrArg Prod.fst h0,
    show a j (1, 0) = (ξ i' 0).1 from congrArg Prod.fst h1]
  exact ⟨isColoured_centre hξ i, isColoured_centre hξ i'⟩

/-- Each coloured point is an end of a rectangle. -/
theorem exists_end (hξ : G.IsPointCable colour ξ) (h : IsFlatParam G ξ b a) {x : F}
    (hx : IsColoured G colour x) : ∃ j, a j (0, 0) = x ∨ a j (1, 0) = x := by
  obtain ⟨i, rfl⟩ := exists_centre hξ hx
  obtain ⟨j, hj | hj⟩ := h.2.2.2.2.2.2.2.2 i
  exacts [⟨j, Or.inl (congrArg Prod.fst hj)⟩, ⟨j, Or.inr (congrArg Prod.fst hj)⟩]

/-- A coloured point lies on no closed band. -/
theorem band_not_coloured (hξ : G.IsPointCable colour ξ) (h : IsFlatParam G ξ b a) (i : Fin n)
    (s : ℝ) : ¬ IsColoured G colour (b i (s, 0)) := fun hx => by
  obtain ⟨j, hj | hj⟩ := h.exists_end hξ hx
  exacts [h.band_ne_rect i s (left_mem_Icc.2 zero_le_one) hj.symm,
    h.band_ne_rect i s (right_mem_Icc.2 zero_le_one) hj.symm]

/-- A coloured point on a rectangle is one of its ends. -/
theorem rect_not_coloured (hξ : G.IsPointCable colour ξ) (h : IsFlatParam G ξ b a) (j : Fin m)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ¬ IsColoured G colour (a j (s, 0)) := fun hx => by
  obtain ⟨j', hj | hj⟩ := h.exists_end hξ hx
  · exact hs.1.ne' (h.rect_inj (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs) hj).2.symm
  · exact hs.2.ne (h.rect_inj (right_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs) hj).2.symm

/-- The centre line of a closed band is a compact set. -/
theorem isCompact_band_line (h : IsFlatParam G ξ b a) (i : Fin n) :
    IsCompact (range fun s => b i (s, 0)) := by
  have hc : Continuous fun s => b i (s, 0) :=
    (h.continuous_band i).comp (continuous_id.prodMk continuous_const)
  have hp : Function.Periodic (fun s => b i (s, 0)) 1 := fun s => h.periodic i s 0
  rw [← hp.image_Icc one_pos 0]
  exact isCompact_Icc.image hc

/-- The centre line of a rectangle is a compact set. -/
theorem isCompact_rect_line (h : IsFlatParam G ξ b a) (j : Fin m) :
    IsCompact ((fun s => a j (s, 0)) '' Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn ((h.continuousOn_rect j).comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ hs => mem_rect hs)

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [T2Space F] in
/-- The centre lines are the lines of the closed bands and of the rectangles. -/
theorem coreSet_eq (b : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F) :
    coreSet b a = (⋃ i, range fun s => b i (s, 0)) ∪ ⋃ j, (fun s => a j (s, 0)) '' Icc 0 1 := by
  ext x
  simp only [mem_union, mem_iUnion, mem_range, mem_image, mem_Icc, mem_ofPred_eq, and_assoc]

/-- The centre lines form a compact set. -/
theorem isCompact_coreSet (h : IsFlatParam G ξ b a) : IsCompact (coreSet b a) := by
  rw [coreSet_eq]
  exact (isCompact_iUnion h.isCompact_band_line).union (isCompact_iUnion h.isCompact_rect_line)

/-- The rest beside one centre line of a rectangle is closed and apart. -/
theorem rect_rest (h : IsFlatParam G ξ b a) (j : Fin m) :
    ∃ R, IsClosed R ∧ coreSet b a = (fun s => a j (s, 0)) '' Icc 0 1 ∪ R ∧
      Disjoint ((fun s => a j (s, 0)) '' Icc 0 1) R := by
  refine ⟨(⋃ i, range fun s => b i (s, 0)) ∪
    ⋃ l ∈ {l : Fin m | l ≠ j}, (fun s => a l (s, 0)) '' Icc 0 1,
    (isClosed_iUnion_of_finite fun i => (h.isCompact_band_line i).isClosed).union
      ((toFinite _).isClosed_biUnion fun l _ => (h.isCompact_rect_line l).isClosed), ?_, ?_⟩
  · rw [coreSet_eq]
    refine Subset.antisymm (union_subset ?_ ?_) (union_subset ?_ (union_subset ?_ ?_))
    · exact subset_union_left.trans subset_union_right
    · refine iUnion_subset fun l => ?_
      rcases eq_or_ne l j with rfl | hl
      · exact subset_union_left
      · exact (subset_biUnion_of_mem (u := fun l => (fun s => a l (s, 0)) '' Icc 0 1)
          (show l ∈ {l : Fin m | l ≠ j} from hl)).trans
          (subset_union_right.trans subset_union_right)
    · exact (subset_iUnion (fun l => (fun s => a l (s, 0)) '' Icc 0 1) j).trans subset_union_right
    · exact subset_union_left
    · exact (iUnion₂_subset fun l _ =>
        subset_iUnion (fun l => (fun s => a l (s, 0)) '' Icc 0 1) l).trans subset_union_right
  · rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ (hR | hR)
    · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hR
      exact h.band_ne_rect i u hs hu
    · obtain ⟨l, hl, u, hu, he⟩ := mem_iUnion₂.1 hR
      exact hl (h.rect_inj hu hs he).1

/-- The rest beside one centre line of a closed band is closed and apart. -/
theorem band_rest (h : IsFlatParam G ξ b a) (i : Fin n) :
    ∃ R, IsClosed R ∧ coreSet b a = range (fun s => b i (s, 0)) ∪ R ∧
      Disjoint (range fun s => b i (s, 0)) R := by
  refine ⟨(⋃ l ∈ {l : Fin n | l ≠ i}, range fun s => b l (s, 0)) ∪
    ⋃ j, (fun s => a j (s, 0)) '' Icc 0 1,
    ((toFinite _).isClosed_biUnion fun l _ => (h.isCompact_band_line l).isClosed).union
      (isClosed_iUnion_of_finite fun j => (h.isCompact_rect_line j).isClosed), ?_, ?_⟩
  · rw [coreSet_eq]
    refine Subset.antisymm (union_subset ?_ ?_) (union_subset ?_ (union_subset ?_ ?_))
    · refine iUnion_subset fun l => ?_
      rcases eq_or_ne l i with rfl | hl
      · exact subset_union_left
      · exact (subset_biUnion_of_mem (u := fun l => range fun s => b l (s, 0))
          (show l ∈ {l : Fin n | l ≠ i} from hl)).trans
          (subset_union_left.trans subset_union_right)
    · exact subset_union_right.trans subset_union_right
    · exact (subset_iUnion (fun l => range fun s => b l (s, 0)) i).trans subset_union_left
    · exact (iUnion₂_subset fun l _ =>
        subset_iUnion (fun l => range fun s => b l (s, 0)) l).trans subset_union_left
    · exact subset_union_right
  · rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ (hR | hR)
    · obtain ⟨l, hl, u, hu⟩ := mem_iUnion₂.1 hR
      exact hl (h.band_inj hu).1
    · obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 hR
      exact h.band_ne_rect i s hu he.symm

/-- **The centre line of a rectangle is a core**, in either direction. -/
theorem arc_isCore (hξ : G.IsPointCable colour ξ) (h : IsFlatParam G ξ b a)
    (hCs : C = coreSet b a) (j : Fin m) (r : Bool) :
    IsCore G colour C fun s => a j (KRel.rectFlip r (s, 0)) := by
  obtain ⟨f, hf, hmem, hfo, hfj, hf01⟩ : ∃ f : ℝ → ℝ, (∀ s, KRel.rectFlip r (s, 0) = (f s, 0)) ∧
      MapsTo f (Icc 0 1) (Icc 0 1) ∧ MapsTo f (Ioo 0 1) (Ioo 0 1) ∧ Function.Injective f ∧
      (f 0 = 0 ∧ f 1 = 1 ∨ f 0 = 1 ∧ f 1 = 0) := by
    cases r
    · exact ⟨id, fun s => by simp, fun s hs => hs, fun s hs => hs, fun _ _ => id, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨fun s => 1 - s, fun s => by simp,
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩, fun s s' hs => by linarith [hs],
        Or.inr ⟨by norm_num, by norm_num⟩⟩
  have himg := rectFlip_line_image (a j) r
  have hinj : InjOn (fun s => a j (KRel.rectFlip r (s, 0))) (Icc 0 1) := fun s hs s' hs' he => by
    simp only [hf] at he
    exact hfj (h.rect_inj (hmem hs) (hmem hs') he).2
  obtain ⟨R, hR, hRe, hRd⟩ := h.rect_rest j
  have he0 := h.rect_end hξ j
  refine ⟨?_, hinj.mono Ico_subset_Icc_self, hinj.mono Ioc_subset_Icc_self,
    ⟨R, hR, by rw [himg, hCs, hRe], by rwa [himg]⟩, fun s hs => ?_, fun s hs e d l he hv => ?_,
    ?_, ?_⟩
  · exact (h.continuousOn_rect j).comp ((KRel.contDiff_rectFlip r).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
      fun s hs => KRel.rectFlip_mem r (mem_rect hs)
  · simp only [hf]
    exact h.rect_mem_interior j (hfo hs)
  · simp only [hf] at he
    exact h.rect_not_coloured hξ j (hfo hs) ⟨e, d, l, hv, he⟩
  · simp only [hf]
    rcases hf01 with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0]
    exacts [he0.1.mem_marks, he0.2.mem_marks]
  · simp only [hf]
    rcases hf01 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    exacts [he0.2.mem_marks, he0.1.mem_marks]

/-- A closed band read from some point on, in either direction, has period one and the same centre
line. -/
theorem loop_line (h : IsFlatParam G ξ b a) (i : Fin n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) :
    Function.Periodic (fun s => b i (c + σ * s, 0)) 1 ∧
      (fun s => b i (c + σ * s, 0)) '' Icc 0 1 = range fun s => b i (s, 0) := by
  have hper : Function.Periodic (fun s => b i (c + σ * s, 0)) 1 := fun s => by
    change b i (c + σ * (s + 1), 0) = b i (c + σ * s, 0)
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul, ← add_assoc]
      exact h.periodic i _ 0
    · rw [← h.periodic i (c + -1 * (s + 1)) 0]
      ring_nf
  refine ⟨hper, ?_⟩
  have h1 := hper.image_Icc one_pos 0
  rw [zero_add] at h1
  rw [h1]
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨_, rfl⟩)
    (range_subset_iff.2 fun s => ⟨σ * (s - c), ?_⟩)
  rcases hσ with rfl | rfl <;> ring_nf

/-- **The centre line of a closed band is a core** from each of its marked points on, in either
direction. -/
theorem loop_isCore (hξ : G.IsPointCable colour ξ) (h : IsFlatParam G ξ b a)
    (hCs : C = coreSet b a) (i : Fin n) {c σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hc : b i (c, 0) ∈ marks G colour) :
    IsCore G colour C fun s => b i (c + σ * s, 0) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hcont : Continuous fun s => b i (c + σ * s, 0) :=
    (h.continuous_band i).comp ((continuous_const.add
      (continuous_const.mul continuous_id)).prodMk continuous_const)
  obtain ⟨hper, himg⟩ := h.loop_line i hσ c
  have hinj : ∀ s s', b i (c + σ * s, 0) = b i (c + σ * s', 0) → |s' - s| < 1 → s = s' := by
    intro s s' he hlt
    obtain ⟨-, z, hz⟩ := h.band_inj he
    have hzs : (z : ℝ) = σ * (s' - s) := by rw [mul_sub]; linarith
    have hz1 : |(z : ℝ)| < 1 := by
      rw [hzs, abs_mul]
      rcases hσ with rfl | rfl <;> simpa using hlt
    have hz0 : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hz1)
    rw [hz0, Int.cast_zero] at hzs
    rcases mul_eq_zero.1 hzs.symm with h0 | h0
    exacts [absurd h0 hσ0, (sub_eq_zero.1 h0).symm]
  obtain ⟨R, hR, hRe, hRd⟩ := h.band_rest i
  refine ⟨hcont.continuousOn,
    fun s hs s' hs' he => hinj s s' he (abs_sub_lt_iff.2
      ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩),
    fun s hs s' hs' he => hinj s s' he (abs_sub_lt_iff.2
      ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩),
    ⟨R, hR, by rw [himg, hCs, hRe], by rwa [himg]⟩, fun s _ => h.band_mem_interior i _,
    fun s _ e d l he hv => h.band_not_coloured hξ i _ ⟨e, d, l, hv, he⟩, ?_, ?_⟩
  · simpa using hc
  · rw [show b i (c + σ * 1, 0) = b i (c + σ * 0, 0) from by simpa using hper 0]
    simpa using hc

/-- **A closed band passes a marked point.** -/
theorem exists_loop_mark (h : IsFlatParam G ξ b a) (hCs : C = coreSet b a)
    (hC : IsCellSystem G colour C) (i : Fin n) : ∃ c, b i (c, 0) ∈ marks G colour := by
  by_contra hno
  push Not at hno
  obtain ⟨R, hR, hRe, hRd⟩ := h.band_rest i
  set L := range fun s => b i (s, 0)
  have hLC : L ⊆ C := hCs ▸ hRe ▸ subset_union_left
  obtain ⟨c, hc, hxc⟩ := exists_cell_of_mem (interior_subset (h.band_mem_interior i 0))
  have hLc : L ⊆ closedCell G c := by
    refine subset_of_meets (isPreconnected_range ((h.continuous_band i).comp
      (continuous_id.prodMk continuous_const))) (isCompact_closedCell c).isClosed
      (R := ⋃ d ∈ {d | d ≠ c}, closedCell G d)
      ((toFinite {d | d ≠ c}).isClosed_biUnion fun d _ => (isCompact_closedCell d).isClosed)
      ?_ ?_ (mem_range_self 0) hxc
    · rintro _ ⟨s, rfl⟩
      obtain ⟨d, -, hd⟩ := exists_cell_of_mem (interior_subset (h.band_mem_interior i s))
      rcases eq_or_ne d c with rfl | hdc
      exacts [Or.inl hd, Or.inr (mem_iUnion₂.2 ⟨d, hdc, hd⟩)]
    · rintro _ ⟨s, rfl⟩ hsc hsd
      obtain ⟨d, hdc, hd⟩ := mem_iUnion₂.1 hsd
      exact hdc (cell_unique hC (hLC (mem_range_self s)) (hno s) hd hsc)
  have hxC : b i (0, 0) ∈ C ∩ closedCell G c := ⟨hLC (mem_range_self 0), hxc⟩
  obtain ⟨p, q, -, hK⟩ := hC.pair c hc _ hxC
  have hsub : connectedComponentIn (C ∩ closedCell G c) (b i (0, 0)) ⊆ L :=
    subset_of_meets isPreconnected_connectedComponentIn (h.isCompact_band_line i).isClosed hR
      (fun y hy => hRe ▸ hCs ▸ (connectedComponentIn_subset _ _ hy).1)
      (fun y _ hy => disjoint_left.1 hRd hy) (mem_connectedComponentIn hxC) (mem_range_self 0)
  obtain ⟨hp, hpm⟩ := hK.symm.subset (mem_insert p {q})
  obtain ⟨s, hs⟩ := hsub hp
  rw [← hs] at hpm
  exact hno s (cellMarks_subset _ hpm)

end IsFlatParam

end FurtherTheory.ColouredRelUnique

end
