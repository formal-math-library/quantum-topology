/-
The regions of the capped diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Picture
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.SideCells
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.CodeCharts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.SeamAbsorb
import Canon.Lemmas.FloerTheory.DiagonalPiece.CellFaces

/-!
# The regions of the capped diagram

Off the curves the capped surface consists of the cells of the picture, the old regions and the
four open quarters of the middle circle.  A region is one inner cell off the crossing of the axes,
or an old region with the quarters and the cells at its corners at the puncture.  So the region of
the base point is the old one with the marked cells and every other region is a disc.

## Main results

* `FloerTheory.BorderedUniqueness.cappedBaseRegion`: the region of the base point.
* `FloerTheory.BorderedUniqueness.cappedRegion_disc`: the other regions are discs.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle HeegaardFloer FloerTheory.DiagonalPiece
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The cells at the quarters `J` of the crossing of the axes. -/
def axisCells (J : Set (ZMod 4)) : Set (Fin 4 × Fin 4) :=
  {d | IsOuterCell d ∧ 0 ∈ J ∨ ∃ j ∈ J, d = pointCell (Sum.inr 1) j}

theorem isOuterCell_side_iff (j : ZMod 4) : IsOuterCell (pointCell (Sum.inr 1) j) ↔ j = 0 :=
  (cornerCell_sideCorner j).1

/-- A quarter is known from its cell. -/
theorem side_injective : Injective (pointCell (Sum.inr 1)) := fun i j h => by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ((isOuterCell_side_iff j).1 (h ▸ (isOuterCell_side_iff 0).2 rfl)).symm
  · have hj : j ≠ 0 := fun e' => hi ((isOuterCell_side_iff i).1
      (h.symm ▸ (isOuterCell_side_iff j).2 e'))
    exact (((cornerCell_sideCorner i).2 hi).2).symm.trans
      ((congrArg (fun d : Fin 4 × Fin 4 => endOfSide d.1) h).trans
        (((cornerCell_sideCorner j).2 hj).2))

/-- A cell off the base point over the last place is beside the crossing of the axes. -/
theorem side_of_snd : ∀ d : Fin 4 × Fin 4, d.2 = 3 → ¬IsOuterCell d →
    pointCell (Sum.inr 1) (endOfSide d.1) = d := by
  decide +kernel

theorem side_mem_axisCells_iff {J : Set (ZMod 4)} (j : ZMod 4) :
    pointCell (Sum.inr 1) j ∈ axisCells J ↔ j ∈ J := by
  refine ⟨?_, fun hj => .inr ⟨j, hj, rfl⟩⟩
  rintro (⟨h, h0⟩ | ⟨i, hi, h⟩)
  · rwa [(isOuterCell_side_iff j).1 h]
  · rwa [side_injective h]

theorem outer_mem_axisCells {J : Set (ZMod 4)} {d d' : Fin 4 × Fin 4} (hd : IsOuterCell d)
    (hd' : IsOuterCell d') (h : d ∈ axisCells J) : d' ∈ axisCells J := by
  rcases h with ⟨-, h0⟩ | ⟨j, hj, rfl⟩
  · exact .inl ⟨hd', h0⟩
  · exact .inl ⟨hd', (isOuterCell_side_iff j).1 hd ▸ hj⟩

/-- The marked cells are those at the marked quarters. -/
theorem mem_axisCells_iff_isMarkedCell {m : ℕ} {p₀ : Fin m} {P₀ : Finset (Fin m × ZMod 4)}
    {J : Set (ZMod 4)} (hJ : ∀ j, j ∈ J ↔ (p₀, j) ∈ P₀) (h0 : 0 ∈ J) (d : Fin 4 × Fin 4) :
    d ∈ axisCells J ↔ IsMarkedCell p₀ P₀ d := by
  constructor
  · rintro (⟨h, -⟩ | ⟨j, hj, rfl⟩)
    · exact .inl h
    · rcases eq_or_ne j 0 with rfl | hj0
      · exact .inl ((isOuterCell_side_iff 0).2 rfl)
      · obtain ⟨h3, he⟩ := (cornerCell_sideCorner j).2 hj0
        exact .inr ⟨h3, he.symm ▸ (hJ j).1 hj⟩
  · rintro (h | ⟨h3, hP⟩)
    · exact .inl ⟨h, h0⟩
    · by_cases h : IsOuterCell d
      · exact .inl ⟨h, h0⟩
      · exact .inr ⟨_, (hJ _).2 hP, (side_of_snd d h3 h).symm⟩

/-- The cells keep off the lattice. -/
theorem not_isTranslate_zero {x : ℝ × ℝ} (hx : x ∉ pictureCurves) : ¬IsTranslate x 0 := fun h =>
  hx (mem_iUnion.2 ⟨2, mem_curveLine_of_translate h (mem_curveLine_two.2 ⟨0, by simp⟩)⟩)

/-- A map that is injective and open onto relatively open sets is a homeomorphism onto its image. -/
theorem nonempty_homeomorph_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set X} {S : Set Y} (hf : ContinuousOn f U) (hi : InjOn f U)
    (hsub : f '' U ⊆ S) (hopen : ∀ V, IsOpen V → IsOpenIn S (f '' (V ∩ U))) :
    Nonempty (U ≃ₜ f '' U) := by
  refine ⟨Equiv.toHomeomorphOfContinuousOpen (Equiv.Set.imageOfInjOn f U hi) ?_ ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
  · intro B hB
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hB
    obtain ⟨O, hO, he⟩ := hopen V hV
    refine isOpen_induced_iff.2 ⟨O, hO, ?_⟩
    ext ⟨y, hy⟩
    constructor
    · intro hyO
      obtain ⟨x, ⟨hxV, hxU⟩, rfl⟩ := he.ge ⟨hyO, hsub hy⟩
      exact ⟨⟨x, hxU⟩, hxV, rfl⟩
    · rintro ⟨⟨x, hxU⟩, hxV, e⟩
      exact (he.le ⟨x, ⟨hxV, hxU⟩, congrArg Subtype.val e⟩).1

variable {M : Type*} [TopologicalSpace M]

/-- The parts of the boundary at some cells. -/
def cellImage (φ : ℝ × ℝ → M) (D : Set (Fin 4 × Fin 4)) : Set M :=
  ⋃ d ∈ D, φ '' pictureCell d

omit [TopologicalSpace M] in
theorem cellImage_axisCells (φ : ℝ × ℝ → M) (J : Set (ZMod 4)) :
    cellImage φ (axisCells J) = ⋃ j ∈ J, φ '' pictureCell (pointCell (Sum.inr 1) j) := by
  refine Subset.antisymm (iUnion₂_subset fun d hd => ?_) (iUnion₂_subset fun j hj =>
    subset_biUnion_of_mem (u := fun d => φ '' pictureCell d) (.inr ⟨j, hj, rfl⟩))
  rcases hd with ⟨ho, h0⟩ | ⟨j, hj, rfl⟩
  · rw [pictureCell_eq_of_isOuterCell ho ((isOuterCell_side_iff 0).2 rfl)]
    exact subset_biUnion_of_mem (u := fun j => φ '' pictureCell (pointCell (Sum.inr 1) j)) h0
  · exact subset_biUnion_of_mem (u := fun j => φ '' pictureCell (pointCell (Sum.inr 1) j)) hj

variable [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M}

theorem isOpenIn_apply_image (hφ : IsBorderedStructure bd φ) {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    IsOpenIn bd (φ '' V) := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.1 (isOpen_preimage_image hφ hV)
  refine ⟨O, hO, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hb : x ∈ bd := by
      obtain ⟨y, -, rfl⟩ := hx
      exact hφ.range_eq.subset (mem_range_self y)
    exact ⟨(iff_of_eq (congrArg (fun B : Set bd => (⟨x, hb⟩ : bd) ∈ B) he)).2 hx, hb⟩
  · exact (iff_of_eq (congrArg (fun B : Set bd => (⟨x, hx.2⟩ : bd) ∈ B) he)).1 hx.1

variable [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p₀ : Fin m}
  {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4} {low₀ : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up₀ : Fin m → Fin (H.alphaCount + 1)} {P₀ : Finset (Fin m × ZMod 4)} {pt₀ : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w₀ : H.Surface}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {push : M → M}
  {a : Fin (H.alphaCount + 1) → Circle → M} {b : Fin (H.alphaCount + 1 + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ}
  {cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {N : Circle × ℝ → M}

variable (H γ) in
/-- The curves of the old diagram, with the loops `γ` for the arcs. -/
def oldCurves : Set H.Surface :=
  ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
    ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace M] in
variable (a b l) in
/-- The curves of the capped diagram. -/
def cappedCurves : Set M :=
  ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)

variable (φ e push N) in
/-- Old points, cells and quarters of the middle circle. -/
def cappedPiece (A : Set H.Surface) (J : Set (ZMod 4)) (D : Set (Fin 4 × Fin 4)) : Set M :=
  seamPiece (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N (cellImage φ D) A J

variable (γ cH) in
/-- Old points `A`, quarters `J` and cells `D` without curves between them and the rest. -/
structure IsCappedPart (A : Set H.Surface) (J : Set (ZMod 4)) (D : Set (Fin 4 × Fin 4)) :
    Prop where
  /-- The old points are off the curves. -/
  subset : A ⊆ (oldCurves H γ)ᶜ
  /-- They are open. -/
  isOpen : IsOpen A
  /-- So are the others. -/
  isOpen_diff : IsOpen ((oldCurves H γ)ᶜ \ A)
  /-- The quarters are those of the corners among the old points. -/
  corner : ∀ j, (j ∈ J → cornerSet cH (-j) ⊆ A) ∧ (j ∉ J → Disjoint (cornerSet cH (-j)) A)
  /-- The cells beside the axes follow the quarters. -/
  side : ∀ j, pointCell (Sum.inr 1) j ∈ D ↔ j ∈ J
  /-- The cells of the base point are in or out together. -/
  outer : ∀ d d', IsOuterCell d → IsOuterCell d' → d ∈ D → d' ∈ D

variable (hK : IsCapping φ o e Hα Hβ turn Κ push a b l (c p₀) cT cH N)
  (hγ : ∀ s, range (γ s) = range (H.arc s))
  (h₀ : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge₀ low₀
    up₀ P₀ pt₀ c w₀)

include hK h₀

omit h₀ in
theorem apply_mem_diff {d : Fin 4 × Fin 4} {x : ℝ × ℝ} (hx : x ∈ pictureCell d) :
    φ x ∈ (𝓡∂ 3).boundary M \ {centre cT} := by
  refine ⟨hK.bordered.range_eq.subset (mem_range_self x), fun h => ?_⟩
  rw [mem_singleton_iff, hK.centre_left] at h
  exact not_isTranslate_zero (disjoint_left.1 (disjoint_pictureCell d) hx)
    ((apply_eq_iff_isTranslate hK.bordered _ _).1 h)

omit h₀ in
theorem cellImage_subset (D : Set (Fin 4 × Fin 4)) :
    cellImage φ D ⊆ (𝓡∂ 3).boundary M \ {centre cT} :=
  iUnion₂_subset fun _ _ => image_subset_iff.2 fun _ hx => apply_mem_diff hK hx

omit h₀ in
theorem cornerSet_subset_cell (j : ZMod 4) :
    cornerSet cT j ⊆ φ '' pictureCell (pointCell (Sum.inr 1) j) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, ht⟩ := exists_mem_pictureCell_of_mem_sector (Sum.inr 1) j z hz
  exact ⟨y, hy, ((apply_eq_iff_isTranslate hK.bordered _ _).2 ht).symm.trans
    (hK.chart_left z (Manifold3.sector_subset_ball j hz)).symm⟩

omit hK in
/-- The corners of the code at the puncture avoid the curves. -/
theorem disjoint_cornerSet_code (j : ZMod 4) :
    Disjoint (cornerSet (c p₀) j) (oldCurves H γ) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hmem
  obtain ⟨-, -, hA, hB⟩ := (h₀.2.2.1 p₀).2.2 z (Manifold3.sector_subset_ball j hz)
  rcases hmem with h | h
  · exact (hA rfl h).elim (Manifold3.im_ne_zero_of_mem_sector hz)
      (Manifold3.re_ne_zero_of_mem_sector hz)
  · exact hB rfl h

omit hK in
/-- The corners of the code at the puncture are connected. -/
theorem isPreconnected_cornerSet_code (j : ZMod 4) : IsPreconnected (cornerSet (c p₀) j) :=
  (Manifold3.convex_sector j).isPreconnected.image _
    (continuous_subtype_val.comp_continuousOn ((c p₀).continuousOn_symm.mono
      ((h₀.2.2.1 p₀).1 ▸ Manifold3.sector_subset_ball j)))

omit hK in
/-- The corner `0` of the code is in the region of the base point. -/
theorem cornerSet_zero_subset : cornerSet (c p₀) 0 ⊆ region univ (oldCurves H γ) w₀ :=
  h₀.2.2.2.2.2.2.1

omit hK in
theorem basePoint_mem : w₀ ∈ univ \ oldCurves H γ := by
  obtain ⟨z, hz⟩ := Manifold3.sector_nonempty (0 : ZMod 4)
  exact connectedComponentIn_nonempty_iff.1 ⟨_, cornerSet_zero_subset h₀ ⟨z, hz, rfl⟩⟩

omit h₀ in
theorem cornerSet_subset_code (j : ZMod 4) : cornerSet cH (-j) ⊆ cornerSet (c p₀) j := by
  rintro _ ⟨z, hz, rfl⟩
  simpa using hK.mirror_right.2.2.1 (-j) z hz (by simpa using Manifold3.sector_subset_ball _ hz)

theorem disjoint_cornerSet_seam (j : ZMod 4) : Disjoint (cornerSet cH (-j)) (oldCurves H γ) :=
  (disjoint_cornerSet_code h₀ j).mono_left (cornerSet_subset_code hK j)

theorem puncture_mem_oldCurves : H.puncture ∈ oldCurves H γ := by
  refine .inl (.inr (mem_iUnion.2 ⟨0, 1, ?_⟩))
  rw [← hK.centre_right, hK.mirror_right.2.1]
  exact h₀.1.2.1.symm.trans (h₀.2.2.1 p₀).2.1.symm

theorem subset_diff_centre {A : Set H.Surface} (hA : A ⊆ (oldCurves H γ)ᶜ) :
    A ⊆ univ \ {centre cH} := fun x hx => ⟨mem_univ x, fun h => hA hx (by
      rw [mem_singleton_iff.1 h, hK.centre_right]
      exact puncture_mem_oldCurves hK h₀)⟩

omit h₀ in
/-- **The curves on the middle circle.** -/
theorem middle_mem_cappedCurves_iff (u : Circle) :
    N (u, 0) ∈ cappedCurves a b l ↔ (u : ℂ).im = 0 ∨ (u : ℂ).re = 0 := by
  obtain ⟨ha, hb⟩ := hK.curves.notMem_circles hK.bordered hK.piece hK.isPush (rimPoint u)
  have hm := fun s => hK.curves.mem_middle hK.bordered hK.piece hK.isPush s u
  rw [hK.middle, cappedCurves]
  simp only [mem_union, mem_iUnion, ha, (hm _).1, exists_false, false_or, or_self]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i | s, rfl⟩ := circleIndex.surjective j
    · exact absurd hj (hb i)
    · have := (hm s).2.1 hj
      fin_cases s
      exacts [.inl this, .inr this]
  · rintro (h | h)
    exacts [⟨_, (hm 0).2.2 h⟩, ⟨_, (hm 1).2.2 h⟩]

omit h₀ in
/-- **The curves on the side of the picture.** -/
theorem left_mem_cappedCurves_iff {x : ℝ × ℝ} (hx : ¬IsTranslate x 0) :
    push (boundaryMap φ pushOut (φ x)) ∈ cappedCurves a b l ↔ x ∈ pictureCurves := by
  obtain ⟨ha, hl, hb⟩ := hK.mem_picture hx
  rw [pictureSide_apply (push := push) hK.bordered, cappedCurves, mem_union, mem_union, hb]
  simp only [mem_iUnion, ha, exists_false, false_or, hl, pictureCurves]
  constructor
  · rintro (⟨s, h⟩ | ⟨s, h⟩) <;> exact ⟨_, h⟩
  · rintro ⟨κ, h⟩
    induction κ using Fin.addCases (m := 2) (n := 2) with
    | left s => exact .inl ⟨s, h⟩
    | right s => exact .inr ⟨s, h⟩

include hγ

omit h₀ in
/-- **The curves on the side of the diagram.** -/
theorem right_mem_cappedCurves_iff {x : H.Surface} (hx : x ≠ H.puncture) :
    push (e x) ∈ cappedCurves a b l ↔ x ∈ oldCurves H γ := by
  obtain ⟨hl, ha, hb⟩ := hK.mem_diagram hγ hx
  rw [cappedCurves, oldCurves, mem_union, mem_union, mem_union, ha, hb]
  simp only [mem_iUnion, hl, exists_false, or_comm]
  tauto

omit h₀ hγ in
/-- A point of a piece is an old point, a point of a cell or a middle point of a quarter. -/
theorem mem_cappedPiece_cases {A : Set H.Surface} {J : Set (ZMod 4)}
    {D : Set (Fin 4 × Fin 4)} (hP : IsCappedPart γ cH A J D) {y : M}
    (hy : y ∈ cappedPiece φ e push N A J D) :
    (∃ d ∈ D, ∃ x ∈ pictureCell d, y = push (boundaryMap φ pushOut (φ x))) ∨
      (∃ x ∈ A, y = push (e x)) ∨ ∃ j ∈ J, ∃ u ∈ quarterArc j, y = N (u, 0) := by
  rcases hy with (⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩) | hy
  · obtain ⟨d, hd, x, hx, rfl⟩ := mem_iUnion₂.1 hz
    exact .inl ⟨d, hd, x, hx, rfl⟩
  · exact .inr (.inl ⟨x, hx, rfl⟩)
  · obtain ⟨j, hj, ⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ := mem_iUnion₂.1 hy
    rcases lt_trichotomy t 0 with h | rfl | h
    · obtain ⟨z, hz, he⟩ := neck_mem_left_corner hK.seam hu (t := t) ⟨ht.1.le, h⟩
      obtain ⟨x, hx, rfl⟩ := cornerSet_subset_cell hK j hz
      exact .inl ⟨_, (hP.side j).2 hj, x, hx, he.symm⟩
    · exact .inr (.inr ⟨j, hj, u, hu, rfl⟩)
    · obtain ⟨x, hx, he⟩ := neck_mem_right_corner hK.seam hu (t := t) ⟨h, ht.2.le⟩
      exact .inr (.inl ⟨x, (hP.corner j).1 hj hx, he.symm⟩)

/-- A piece is on the surface off the curves. -/
theorem cappedPiece_subset {A : Set H.Surface} {J : Set (ZMod 4)}
    {D : Set (Fin 4 × Fin 4)} (hP : IsCappedPart γ cH A J D) :
    cappedPiece φ e push N A J D ⊆
      sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N \
        cappedCurves a b l := fun y hy => by
  rcases mem_cappedPiece_cases hK hP hy with
    ⟨d, -, x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨j, -, u, hu, rfl⟩
  · have hc := disjoint_left.1 (disjoint_pictureCell d) hx
    exact ⟨.inl (.inl (mem_image_of_mem _ (apply_mem_diff hK hx))),
      fun h => hc ((left_mem_cappedCurves_iff hK (not_isTranslate_zero hc)).1 h)⟩
  · have hx' : x ≠ H.puncture := fun h => hP.subset hx (h ▸ puncture_mem_oldCurves hK h₀)
    exact ⟨.inl (.inr ⟨x, subset_diff_centre hK h₀ hP.subset hx, rfl⟩),
      fun h => hP.subset hx ((right_mem_cappedCurves_iff hK hγ hx').1 h)⟩
  · refine ⟨.inr ⟨u, rfl⟩, fun h => ?_⟩
    rcases (middle_mem_cappedCurves_iff hK u).1 h with h | h
    · exact Manifold3.im_ne_zero_of_mem_sector hu (by simp [h])
    · exact Manifold3.re_ne_zero_of_mem_sector hu (by simp [h])

omit hγ in
/-- The old points of a piece. -/
theorem old_mem_cappedPiece_iff {A : Set H.Surface} {J : Set (ZMod 4)}
    {D : Set (Fin 4 × Fin 4)} (hP : IsCappedPart γ cH A J D) {x : H.Surface}
    (hx : x ∉ oldCurves H γ) : push (e x) ∈ cappedPiece φ e push N A J D ↔ x ∈ A := by
  refine ⟨fun hy => ?_, fun h => .inl (.inr ⟨x, h, rfl⟩)⟩
  have hx' : x ∈ univ \ {centre cH} := subset_diff_centre hK h₀ (A := {x}) (by simpa) rfl
  rcases mem_cappedPiece_cases hK hP hy with
    ⟨d, -, z, hz, he⟩ | ⟨z, hz, he⟩ | ⟨j, -, u, -, he⟩
  · exact (disjoint_left.1 hK.seam.disjoint_images (mem_image_of_mem _ (apply_mem_diff hK hz))
      ⟨x, hx', he⟩).elim
  · rwa [hK.seam.injOn_right hx' (subset_diff_centre hK h₀ hP.subset hz) he]
  · exact absurd (.inr ⟨x, hx', he⟩) (hK.seam.middle_notMem u)

omit hγ in
/-- The cells of a piece. -/
theorem cell_mem_cappedPiece_iff {A : Set H.Surface} {J : Set (ZMod 4)}
    {D : Set (Fin 4 × Fin 4)} (hP : IsCappedPart γ cH A J D) {d : Fin 4 × Fin 4} {x : ℝ × ℝ}
    (hx : x ∈ pictureCell d) :
    push (φ (pushOut x)) ∈ cappedPiece φ e push N A J D ↔ d ∈ D := by
  rw [← pictureSide_apply (push := push) hK.bordered]
  refine ⟨fun hy => ?_, fun h => .inl (.inl (mem_image_of_mem _
    (mem_iUnion₂.2 ⟨d, h, x, hx, rfl⟩)))⟩
  have hφx := apply_mem_diff hK hx
  rcases mem_cappedPiece_cases hK hP hy with
    ⟨d', hd', z, hz, he⟩ | ⟨z, hz, he⟩ | ⟨j, -, u, -, he⟩
  · have hφz := apply_mem_diff hK hz
    rcases cell_eq_of_isTranslate hx hz ((apply_eq_iff_isTranslate hK.bordered _ _).1
      (hK.seam.injOn_left hφx hφz he)) with rfl | ⟨ho, ho'⟩
    exacts [hd', hP.outer d' d ho' ho hd']
  · exact (disjoint_left.1 hK.seam.disjoint_images ⟨_, hφx, he⟩
      ⟨z, subset_diff_centre hK h₀ hP.subset hz, rfl⟩).elim
  · exact absurd (.inl ⟨_, hφx, he⟩) (hK.seam.middle_notMem u)

omit hγ in
/-- The complementary part. -/
theorem IsCappedPart.compl {A : Set H.Surface} {J : Set (ZMod 4)}
    {D : Set (Fin 4 × Fin 4)} (hP : IsCappedPart γ cH A J D) :
    IsCappedPart γ cH ((oldCurves H γ)ᶜ \ A) Jᶜ Dᶜ where
  subset := sdiff_subset
  isOpen := hP.isOpen_diff
  isOpen_diff := by
    rw [sdiff_sdiff_cancel_left hP.subset]
    exact hP.isOpen
  corner j := ⟨fun hj x hx => ⟨disjoint_left.1 (disjoint_cornerSet_seam hK h₀ j) hx,
      disjoint_left.1 ((hP.corner j).2 hj) hx⟩,
    fun hj => disjoint_left.2 fun x hx h => h.2 ((hP.corner j).1 (not_not.1 hj) hx)⟩
  side j := not_congr (hP.side j)
  outer d d' hd hd' h h' := h (hP.outer d' d hd' hd h')

omit hγ in
theorem isOpenIn_cappedPiece {A : Set H.Surface} {J : Set (ZMod 4)}
    {D : Set (Fin 4 × Fin 4)} (hA : IsOpen A) (hsub : A ⊆ (oldCurves H γ)ᶜ) :
    IsOpenIn (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N)
      (cappedPiece φ e push N A J D) :=
  isOpenIn_seamPiece hK.seam (IsOpenIn.iUnion fun d => IsOpenIn.iUnion fun _ =>
    isOpenIn_apply_image hK.bordered (isOpen_pictureCell d)) (cellImage_subset hK D)
    ⟨A, hA, (inter_univ A).symm⟩ (subset_diff_centre hK h₀ hsub) J

omit h₀ in
/-- **The points off the curves of the capped surface.** -/
theorem capped_diff_cases {y : M}
    (hy : y ∈ sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N \
      cappedCurves a b l) :
    (∃ d, ∃ x ∈ pictureCell d, y = push (boundaryMap φ pushOut (φ x))) ∨
      (∃ x ∉ oldCurves H γ, y = push (e x)) ∨ ∃ j, ∃ u ∈ quarterArc j, y = N (u, 0) := by
  obtain ⟨(⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨u, rfl⟩, hy⟩ := hy
  · obtain ⟨x, rfl⟩ := hK.bordered.range_eq.ge hz.1
    have hx : ¬IsTranslate x 0 := fun h => hz.2 (by
      rw [mem_singleton_iff, hK.centre_left]
      exact (apply_eq_iff_isTranslate hK.bordered _ _).2 h)
    obtain ⟨d, x', hx', ht⟩ :=
      exists_pictureCell fun h => hy ((left_mem_cappedCurves_iff hK hx).2 h)
    exact .inl ⟨d, x', hx', by rw [(apply_eq_iff_isTranslate hK.bordered _ _).2 ht]⟩
  · exact .inr (.inl ⟨x, fun h => hy ((right_mem_cappedCurves_iff hK hγ
      (fun h' => hx.2 (by rw [mem_singleton_iff, hK.centre_right, h']))).2 h), rfl⟩)
  · have hu : (u : ℂ).im ≠ 0 ∧ (u : ℂ).re ≠ 0 :=
      not_or.1 (mt (middle_mem_cappedCurves_iff hK u).2 hy)
    obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (z := (u : ℂ) / 2)
      (by simp [Circle.norm_coe]; norm_num) (by simp [hu.2]) (by simp [hu.1])
    exact .inr (.inr ⟨j, u, hj, rfl⟩)

/-- **The region of a connected piece.** -/
theorem region_eq_cappedPiece {A : Set H.Surface} {J : Set (ZMod 4)}
    {D : Set (Fin 4 × Fin 4)} (hP : IsCappedPart γ cH A J D)
    (hpre : IsPreconnected (cappedPiece φ e push N A J D)) {y : M}
    (hy : y ∈ cappedPiece φ e push N A J D) :
    region (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N)
      (cappedCurves a b l) y = cappedPiece φ e push N A J D := by
  have hP' := hP.compl hK h₀
  refine connectedComponentIn_eq_of_isOpenIn sdiff_subset
    (isOpenIn_cappedPiece hK h₀ hP.isOpen hP.subset)
    (isOpenIn_cappedPiece hK h₀ hP'.isOpen hP'.subset)
    (Subset.antisymm (fun z hz => ?_)
      (union_subset (cappedPiece_subset hK hγ h₀ hP) (cappedPiece_subset hK hγ h₀ hP')))
    (disjoint_left.2 fun z hz hz' => ?_) hpre hy
  · rcases capped_diff_cases hK hγ hz with ⟨d, x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨j, u, hu, rfl⟩
    · exact (em (d ∈ D)).imp
        (fun hd => .inl (.inl (mem_image_of_mem _ (mem_iUnion₂.2 ⟨d, hd, x, hx, rfl⟩))))
        fun hd => .inl (.inl (mem_image_of_mem _ (mem_iUnion₂.2 ⟨d, hd, x, hx, rfl⟩)))
    · exact (em (x ∈ A)).imp (fun hA => .inl (.inr ⟨x, hA, rfl⟩))
        fun hA => .inl (.inr ⟨x, ⟨hx, hA⟩, rfl⟩)
    · exact (em (j ∈ J)).imp
        (fun hj => .inr (mem_iUnion₂.2 ⟨j, hj, (u, 0), ⟨hu, by norm_num⟩, rfl⟩))
        fun hj => .inr (mem_iUnion₂.2 ⟨j, hj, (u, 0), ⟨hu, by norm_num⟩, rfl⟩)
  rcases mem_cappedPiece_cases hK hP hz with
    ⟨d, hd, x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨j, hj, u, hu, rfl⟩
  · rw [pictureSide_apply (push := push) hK.bordered] at hz'
    exact (cell_mem_cappedPiece_iff hK h₀ hP' hx).1 hz' hd
  · exact ((old_mem_cappedPiece_iff hK h₀ hP' (hP.subset hx)).1 hz').2 hx
  · rcases mem_cappedPiece_cases hK hP' hz' with
      ⟨d', -, z, hz, he⟩ | ⟨z, hz, he⟩ | ⟨j', hj', u', hu', he⟩
    · exact hK.seam.middle_notMem u (.inl ⟨_, apply_mem_diff hK hz, he.symm⟩)
    · exact hK.seam.middle_notMem u
        (.inr ⟨z, subset_diff_centre hK h₀ hP'.subset hz, he.symm⟩)
    · exact hj' (Manifold3.sector_eq_of_mem hu
        ((hK.seam.injective_middle he).symm ▸ hu' : (u : ℂ) / 2 ∈ sector j') ▸ hj)

omit hγ in
/-- **An old region with its quarters and cells is a connected part.** -/
theorem oldRegion_part (hcl : IsClosed (oldCurves H γ)) {x : H.Surface}
    (hx : x ∉ oldCurves H γ) :
    let R := region univ (oldCurves H γ) x
    let J : Set (ZMod 4) := {j | cornerSet (c p₀) j ⊆ R}
    IsCappedPart γ cH R J (axisCells J) ∧
      IsPreconnected (cappedPiece φ e push N R J (axisCells J)) := by
  intro R J
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  have ho : IsOpen (univ \ oldCurves H γ) := isOpen_univ.sdiff hcl
  have hsub : R ⊆ (oldCurves H γ)ᶜ := fun z hz => (connectedComponentIn_subset _ _ hz).2
  have hmeet : ∀ {C : Set H.Surface}, IsPreconnected C → C ⊆ univ \ oldCurves H γ →
      (C ∩ R).Nonempty → C ⊆ R := fun {C} hC hCs ⟨z, hzC, hzR⟩ => by
    show C ⊆ connectedComponentIn _ x
    rw [connectedComponentIn_eq hzR]
    exact hC.subset_connectedComponentIn hzC hCs
  have hcs : ∀ j, cornerSet (c p₀) j ⊆ univ \ oldCurves H γ := fun j z hz =>
    ⟨mem_univ z, disjoint_left.1 (disjoint_cornerSet_code h₀ j) hz⟩
  have hP : IsCappedPart γ cH R J (axisCells J) := by
    refine ⟨hsub, ho.connectedComponentIn, isOpen_iff_forall_mem_open.2 fun z hz => ?_,
      fun j => ⟨fun hj => (cornerSet_subset_code hK j).trans hj, fun hj => ?_⟩,
      side_mem_axisCells_iff, fun d d' => outer_mem_axisCells⟩
    · refine ⟨_, fun v hv => ⟨(connectedComponentIn_subset _ _ hv).2, fun hvR => hz.2 ?_⟩,
        ho.connectedComponentIn, mem_connectedComponentIn ⟨mem_univ z, hz.1⟩⟩
      exact hmeet isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        ⟨v, hv, hvR⟩ (mem_connectedComponentIn ⟨mem_univ z, hz.1⟩)
    · exact disjoint_left.2 fun z hz hzR => hj (hmeet (isPreconnected_cornerSet_code h₀ j) (hcs j)
        ⟨z, cornerSet_subset_code hK j hz, hzR⟩)
  refine ⟨hP, ?_⟩
  rw [cappedPiece, cellImage_axisCells]
  exact isPreconnected_seamPiece hK.seam isPreconnected_connectedComponentIn
    (subset_diff_centre hK h₀ hsub)
    (fun j hj => ⟨(isPreconnected_pictureCell _).image _ hK.bordered.continuous.continuousOn,
      image_subset_iff.2 fun _ hx => apply_mem_diff hK hx,
      cornerSet_subset_cell hK j⟩)
    (fun j hj => (hP.corner j).1 hj) ⟨x, mem_connectedComponentIn ⟨mem_univ x, hx⟩⟩

omit h₀ hγ in
/-- **The side cells as coordinates.** -/
theorem exists_isSideFamily {J : Set (ZMod 4)} (h0 : 0 ∉ J) :
    ∃ f η, IsSideFamily cT J (fun j => φ '' pictureCell (pointCell (Sum.inr 1) j)) f η := by
  classical
  choose g η hη hg using fun j : {j : ZMod 4 // j ≠ 0} => exists_homeomorph_sideCell j.2
  have hne : ∀ {j}, j ∈ J → j ≠ 0 := fun hj h => h0 (h ▸ hj)
  let μ := min (η ⟨1, by decide⟩) (min (η ⟨2, by decide⟩) (η ⟨3, by decide⟩))
  have hμ : ∀ j, μ ≤ η j := fun ⟨j, hj⟩ => by
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    exacts [absurd rfl hj, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  let f : ZMod 4 → ℂ → M := fun j z =>
    if h : j ≠ 0 ∧ z ∈ sector j then φ (g ⟨j, h.1⟩ ⟨z, h.2⟩ : ℝ × ℝ) else φ 0
  have hf : ∀ {j} (hj : j ≠ 0) {z} (hz : z ∈ sector j), f j z = φ (g ⟨j, hj⟩ ⟨z, hz⟩ : ℝ × ℝ) :=
    fun hj _ hz => dif_pos ⟨hj, hz⟩
  refine ⟨f, μ, ⟨lt_min (hη _).1 (lt_min (hη _).1 (hη _).1),
      (min_le_left _ _).trans (hη _).2.le⟩,
    fun j _ => image_subset_iff.2 fun _ hx => apply_mem_diff hK hx,
    fun j hj j' hj' hjj => ?_, fun j hj => ?_, fun j hj z hz w hw he => ?_, fun j hj => ?_,
    fun j hj V hV => ?_, fun j hj z hz hlt => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    rcases cell_eq_of_isTranslate hy hx ((apply_eq_iff_isTranslate hK.bordered _ _).1 he) with
      h | ⟨-, h⟩
    exacts [hjj (side_injective h).symm, hne hj ((isOuterCell_side_iff j).1 h)]
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hK.bordered.continuous.comp (continuous_subtype_val.comp
      (g ⟨j, hne hj⟩).continuous)).congr fun z => (hf (hne hj) z.2).symm
  · rw [hf (hne hj) hz, hf (hne hj) hw, apply_eq_iff_isTranslate hK.bordered] at he
    exact congrArg Subtype.val ((g ⟨j, hne hj⟩).injective (Subtype.ext
      (eq_of_isTranslate (Subtype.coe_prop _) (Subtype.coe_prop _) he)))
  · refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) ?_
    · rw [mem_preimage, hf (hne hj) hz]
      exact mem_image_of_mem φ (Subtype.coe_prop _)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, ((g ⟨j, hne hj⟩).symm ⟨x, hx⟩).2, ?_⟩
      rw [hf (hne hj) (Subtype.coe_prop _), Subtype.coe_eta, Homeomorph.apply_symm_apply]
  · have hU : IsOpen (Subtype.val '' (g ⟨j, hne hj⟩ '' (Subtype.val ⁻¹' V))) :=
      (isOpen_pictureCell _).isOpenMap_subtype_val _
        ((g ⟨j, hne hj⟩).isOpenMap _ (hV.preimage continuous_subtype_val))
    obtain ⟨O, hO, he⟩ := isOpenIn_apply_image hK.bordered hU
    refine ⟨O, hO, he ▸ ?_⟩
    ext y
    simp only [mem_image, exists_exists_and_eq_and, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨z, ⟨hzV, hz⟩, he⟩ => ⟨⟨z, hz⟩, hzV, (hf (hne hj) hz).symm.trans he⟩,
      fun ⟨z, hzV, he⟩ => ⟨z, ⟨hzV, z.2⟩, (hf (hne hj) z.2).trans he⟩⟩
  · rw [hf (hne hj) hz, hK.chart_left z (Manifold3.sector_subset_ball j hz)]
    exact (apply_eq_iff_isTranslate hK.bordered _ _).2
      (hg _ ⟨z, hz⟩ (hlt.trans_le (hμ _)))

omit hγ in
/-- Near the puncture an old region off its curves is in its corners. -/
theorem near_mem_sector {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1 / 4))
    (h : ((cH.symm z : (univ : Set H.Surface)) : H.Surface) ∉ oldCurves H γ) :
    ∃ i, z ∈ sector i := by
  have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)
  have h0 : z ≠ 0 := by
    rintro rfl
    exact h (show centre cH ∈ _ from hK.centre_right.symm ▸ puncture_mem_oldCurves hK h₀)
  by_cases hax : z.re = 0 ∨ z.im = 0
  · obtain ⟨k, hk⟩ := exists_ray hax.symm
    obtain ⟨r', hr', he⟩ := hK.mirror_right.2.2.2 k ‖z‖ ⟨norm_pos_iff.2 h0, hz1⟩
    rw [← hk] at he
    obtain ⟨h1, h2, -, -⟩ := (h₀.2.2.1 p₀).2.2 ((r' : ℂ) * Complex.I ^ (1 - k).val)
      (by simp [abs_of_pos hr'.1, hr'.2])
    rw [if_pos rfl, ← he] at h1 h2
    refine absurd ?_ h
    rcases Manifold3.quarter_cases (1 - k) with e' | e' | e' | e' <;> rw [e'] at h1 h2
    · exact .inl (.inr (mem_iUnion.2 ⟨0, h1.2 (by simp)⟩))
    · exact .inl (.inr (mem_iUnion.2 ⟨1, h2.2 (by simp [show (1 : ZMod 4).val = 1 from rfl])⟩))
    · exact .inl (.inr (mem_iUnion.2 ⟨0, h1.2 (by simp [show (2 : ZMod 4).val = 2 from rfl])⟩))
    · exact .inl (.inr (mem_iUnion.2
        ⟨1, h2.2 (by simp [show (3 : ZMod 4).val = 3 from rfl, pow_succ])⟩))
  · exact Manifold3.exists_mem_sector hz1 (not_or.1 hax).1 (not_or.1 hax).2

omit hγ in
/-- **An old region without the corner of the base point absorbs its cells.** -/
theorem nonempty_homeomorph_cappedPiece (hcl : IsClosed (oldCurves H γ)) {x : H.Surface}
    (hx : x ∉ oldCurves H γ)
    (h0 : ¬cornerSet (c p₀) 0 ⊆ region univ (oldCurves H γ) x) :
    Nonempty (cappedPiece φ e push N (region univ (oldCurves H γ) x)
      {j | cornerSet (c p₀) j ⊆ region univ (oldCurves H γ) x}
      (axisCells {j | cornerSet (c p₀) j ⊆ region univ (oldCurves H γ) x}) ≃ₜ
        region univ (oldCurves H γ) x) := by
  obtain ⟨hP, -⟩ := oldRegion_part hK h₀ hcl hx
  obtain ⟨f, η, hf⟩ := exists_isSideFamily hK (J := {j | cornerSet (c p₀) j ⊆
    region univ (oldCurves H γ) x}) h0
  rw [cappedPiece, cellImage_axisCells]
  refine nonempty_homeomorph_seamPiece hK.seam hf ⟨_, hP.isOpen, (inter_univ _).symm⟩
    (subset_diff_centre hK h₀ hP.subset) (fun j hj => (hP.corner j).1 hj)
    (fun j _ => cornerSet_subset_cell hK j) fun z hz hzR => ?_
  obtain ⟨i, hi⟩ := near_mem_sector hK h₀ hz (hP.subset hzR)
  refine ⟨-i, by_contra fun hj => ?_, by rwa [neg_neg]⟩
  exact disjoint_left.1 ((hP.corner (-i)).2 hj) ⟨z, by rwa [neg_neg], rfl⟩ hzR

omit h₀ hγ in
/-- **An inner cell off the crossing of the axes is a region.** -/
theorem innerCell_region {d : Fin 4 × Fin 4} (ho : ¬IsOuterCell d) (h3 : d.2 ≠ 3)
    (hcl : IsClosed (oldCurves H γ)) :
    IsCappedPart γ cH ∅ ∅ {d} ∧ IsPreconnected (cappedPiece φ e push N ∅ ∅ {d}) ∧
      Nonempty (cappedPiece φ e push N ∅ ∅ {d} ≃ₜ ball (0 : ℂ) 1) := by
  set σ : ℝ × ℝ → M := fun x => push (boundaryMap φ pushOut (φ x))
  have heq : cappedPiece φ e push N ∅ ∅ {d} = σ '' pictureCell d := by
    simp [cappedPiece, seamPiece, cellImage, image_image, σ]
  have hc : ContinuousOn σ (pictureCell d) :=
    hK.seam.continuousOn_left.comp hK.bordered.continuous.continuousOn
      fun x hx => apply_mem_diff hK hx
  refine ⟨⟨empty_subset _, isOpen_empty, by simpa using hcl.isOpen_compl,
    fun j => ⟨False.elim, fun _ => disjoint_empty _⟩,
    fun j => ⟨fun h => ?_, False.elim⟩,
    fun d₁ d₂ h₁ _ h => absurd (mem_singleton_iff.1 h ▸ h₁) ho⟩, ?_, ?_⟩
  · rw [mem_singleton_iff] at h
    rcases eq_or_ne j 0 with rfl | hj
    · exact ho (h ▸ (isOuterCell_side_iff 0).2 rfl)
    · exact h3 (h ▸ ((cornerCell_sideCorner j).2 hj).1)
  · exact heq ▸ (isPreconnected_pictureCell d).image _ hc
  · obtain ⟨g⟩ := nonempty_homeomorph_pictureCell ho
    rw [heq]
    refine (nonempty_homeomorph_image hc (fun x hx y hy he => ?_)
      (S := sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N)
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact .inl (.inl (mem_image_of_mem _ (apply_mem_diff hK hx))))
      fun V hV => ?_).map fun i => i.symm.trans g
    · exact eq_of_isTranslate hx hy ((apply_eq_iff_isTranslate hK.bordered _ _).1
        (hK.seam.injOn_left (apply_mem_diff hK hx)
          (apply_mem_diff hK hy) he))
    · rw [← image_image (fun y => push (boundaryMap φ pushOut y)) φ]
      exact isOpenIn_image_left hK.seam
        (isOpenIn_apply_image hK.bordered (hV.inter (isOpen_pictureCell d)))
        (image_subset_iff.2 fun _ hx => apply_mem_diff hK hx.2)

omit hK h₀ in
/-- The old curves are closed. -/
theorem isClosed_oldCurves_code : IsClosed (oldCurves H γ) :=
  ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun s =>
      hγ s ▸ (isCompact_range (H.arc_spec.1 _).1.continuous).isClosed)).union
    (isClosed_iUnion_of_finite fun _ =>
      (isCompact_range (H.circle_spec.1 _).1.isEmbedding.continuous).isClosed)

/-- The region of the base point as a piece. -/
theorem baseRegion_eq :
    let R := region univ (oldCurves H γ) w₀
    let J : Set (ZMod 4) := {j | cornerSet (c p₀) j ⊆ R}
    IsCappedPart γ cH R J (axisCells J) ∧
      region (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N)
        (cappedCurves a b l) (push (e w₀)) = cappedPiece φ e push N R J (axisCells J) := by
  intro R J
  have hw := basePoint_mem h₀
  obtain ⟨hP, hpre⟩ := oldRegion_part hK h₀ (isClosed_oldCurves_code hγ) hw.2
  exact ⟨hP, region_eq_cappedPiece hK hγ h₀ hP hpre
    ((old_mem_cappedPiece_iff hK h₀ hP hw.2).2 (mem_connectedComponentIn hw))⟩

/-- **The region of the base point of the capped diagram.** -/
theorem cappedBaseRegion :
    let S : Set M := push '' (e '' {H.puncture}ᶜ ∪
      torusParametrisation φ '' Surface.markedComplement torusCircle)
    let K : Set M := ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)
    let K₀ : Set H.Surface := ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
      ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))
    (∀ x ∉ K₀, push (e x) ∈ S \ K ∧
      (push (e x) ∈ region S K (push (e w₀)) ↔ x ∈ region univ K₀ w₀)) ∧
    ∀ d, ∀ x ∈ pictureCell d, push (φ (pushOut x)) ∈ S \ K ∧
      (push (φ (pushOut x)) ∈ region S K (push (e w₀)) ↔ IsMarkedCell p₀ P₀ d) := by
  intro S K K₀
  obtain ⟨hP, hR⟩ := baseRegion_eq hK hγ h₀
  have hall : IsCappedPart γ cH ((oldCurves H γ)ᶜ) univ univ :=
    ⟨subset_rfl, (isClosed_oldCurves_code hγ).isOpen_compl, by simp,
      fun j => ⟨fun _ x hx => disjoint_left.1 (disjoint_cornerSet_seam hK h₀ j) hx,
        fun h => absurd (mem_univ j) h⟩, fun j => by simp, fun _ _ _ _ _ => mem_univ _⟩
  have hS : S = sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N :=
    hK.sewn_eq.symm
  rw [hS]
  refine ⟨fun x hx => ⟨cappedPiece_subset hK hγ h₀ hall
      ((old_mem_cappedPiece_iff hK h₀ hall hx).2 hx), ?_⟩,
    fun d x hx => ⟨cappedPiece_subset hK hγ h₀ hall
      ((cell_mem_cappedPiece_iff hK h₀ hall hx).2 (mem_univ d)), ?_⟩⟩
  · exact (iff_of_eq (congrArg (push (e x) ∈ ·) hR)).trans
      (old_mem_cappedPiece_iff hK h₀ hP hx)
  · exact ((iff_of_eq (congrArg (push (φ (pushOut x)) ∈ ·) hR)).trans
      (cell_mem_cappedPiece_iff hK h₀ hP hx)).trans
      (mem_axisCells_iff_isMarkedCell (fun j => (h₀.2.2.2.2.2.2.2 (p₀, j)).symm)
        (cornerSet_zero_subset h₀) d)

/-- **The other regions of the capped diagram are discs.** -/
theorem cappedRegion_disc
    (hdisc : ∀ x ∉ ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _))),
      w₀ ∉ region univ (((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) x →
      Nonempty (region univ (((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) x ≃ₜ
          ball (0 : ℂ) 1)) :
    let S : Set M := push '' (e '' {H.puncture}ᶜ ∪
      torusParametrisation φ '' Surface.markedComplement torusCircle)
    let K : Set M := ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)
    let K₀ : Set H.Surface := ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
      ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))
    ∀ y ∈ S \ K, push (e w₀) ∉ region S K y →
      Nonempty (region S K y ≃ₜ ball (0 : ℂ) 1) ∧
        ((∃ d, ∃ x ∈ pictureCell d, push (φ (pushOut x)) ∈ region S K y) ∨
          ∃ x ∉ K₀, x ∉ region univ K₀ w₀ ∧ push (e x) ∈ region S K y ∧
            ∀ k, ¬cornerSet (c p₀) k ⊆ region univ K₀ x) := by
  intro S K K₀ y hy hw
  have hcl := isClosed_oldCurves_code hγ
  have hS : S = sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N :=
    hK.sewn_eq.symm
  rw [hS] at hy hw ⊢
  by_cases hcell : ∃ d, ¬IsOuterCell d ∧ d.2 ≠ 3 ∧ y ∈ cappedPiece φ e push N ∅ ∅ {d}
  · obtain ⟨d, ho, h3, hyd⟩ := hcell
    obtain ⟨hP, hpre, hdisc'⟩ := innerCell_region hK ho h3 hcl
    rw [show region _ K y = _ from region_eq_cappedPiece hK hγ h₀ hP hpre hyd]
    obtain ⟨x, hx⟩ : (pictureCell d).Nonempty := by
      obtain ⟨g⟩ := nonempty_homeomorph_pictureCell ho
      exact ⟨_, (g.symm ⟨0, mem_ball_self one_pos⟩).2⟩
    exact ⟨hdisc', .inl ⟨d, x, hx, (cell_mem_cappedPiece_iff hK h₀ hP hx).2 rfl⟩⟩
  obtain ⟨x, hx, hyx⟩ : ∃ x, x ∉ oldCurves H γ ∧
      y ∈ cappedPiece φ e push N (region univ (oldCurves H γ) x)
        {j | cornerSet (c p₀) j ⊆ region univ (oldCurves H γ) x}
        (axisCells {j | cornerSet (c p₀) j ⊆ region univ (oldCurves H γ) x}) := by
    have hquart : ∀ j : ZMod 4, ∃ x, x ∉ oldCurves H γ ∧
        cornerSet (c p₀) j ⊆ region univ (oldCurves H γ) x := fun j => by
      obtain ⟨z, hz⟩ := Manifold3.sector_nonempty j
      have hs : cornerSet (c p₀) j ⊆ univ \ oldCurves H γ := fun v hv =>
        ⟨mem_univ v, disjoint_left.1 (disjoint_cornerSet_code h₀ j) hv⟩
      exact ⟨_, (hs ⟨z, hz, rfl⟩).2,
        (isPreconnected_cornerSet_code h₀ j).subset_connectedComponentIn ⟨z, hz, rfl⟩ hs⟩
    rcases capped_diff_cases hK hγ hy with ⟨d, p, hp, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨j, u, hu, rfl⟩
    · by_cases ho : IsOuterCell d
      · obtain ⟨x, hx, hxj⟩ := hquart 0
        exact ⟨x, hx, .inl (.inl (mem_image_of_mem _
          (mem_iUnion₂.2 ⟨d, .inl ⟨ho, hxj⟩, p, hp, rfl⟩)))⟩
      · by_cases h3 : d.2 = 3
        · obtain ⟨x, hx, hxj⟩ := hquart (endOfSide d.1)
          exact ⟨x, hx, .inl (.inl (mem_image_of_mem _
            (mem_iUnion₂.2 ⟨d, .inr ⟨_, hxj, (side_of_snd d h3 ho).symm⟩, p, hp, rfl⟩)))⟩
        · exact absurd ⟨d, ho, h3, .inl (.inl (mem_image_of_mem _
            (mem_iUnion₂.2 ⟨d, rfl, p, hp, rfl⟩)))⟩ hcell
    · exact ⟨x, hx, .inl (.inr ⟨x, mem_connectedComponentIn ⟨mem_univ x, hx⟩, rfl⟩)⟩
    · obtain ⟨x, hx, hxj⟩ := hquart j
      exact ⟨x, hx, .inr (mem_iUnion₂.2 ⟨j, hxj, (u, 0), ⟨hu, by norm_num⟩, rfl⟩)⟩
  obtain ⟨hP, hpre⟩ := oldRegion_part hK h₀ hcl hx
  have hR := region_eq_cappedPiece hK hγ h₀ hP hpre hyx
  rw [show region _ K y = _ from hR] at hw ⊢
  obtain ⟨z, hz⟩ := Manifold3.sector_nonempty (0 : ZMod 4)
  have hwK := basePoint_mem h₀
  have hwx : w₀ ∉ region univ (oldCurves H γ) x := fun h =>
    hw ((old_mem_cappedPiece_iff hK h₀ hP hwK.2).2 h)
  have h0 : ¬cornerSet (c p₀) 0 ⊆ region univ (oldCurves H γ) x := fun h => hwx (by
    show w₀ ∈ connectedComponentIn _ x
    rw [connectedComponentIn_eq (h ⟨z, hz, rfl⟩),
      ← connectedComponentIn_eq (cornerSet_zero_subset h₀ ⟨z, hz, rfl⟩)]
    exact mem_connectedComponentIn hwK)
  obtain ⟨g⟩ := nonempty_homeomorph_cappedPiece hK h₀ hcl hx h0
  refine ⟨(hdisc x hx hwx).map g.trans, ?_⟩
  by_cases hk : ∃ k, cornerSet (c p₀) k ⊆ region univ (oldCurves H γ) x
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨v, hv⟩ := Manifold3.sector_nonempty k
    obtain ⟨p, hp, -⟩ := exists_mem_pictureCell_of_mem_sector (Sum.inr 1) k v hv
    exact .inl ⟨_, p, hp, (cell_mem_cappedPiece_iff hK h₀ hP hp).2 ((hP.side k).2 hk)⟩
  · refine .inr ⟨x, hx, fun (h : x ∈ region univ (oldCurves H γ) w₀) => hwx ?_,
      (old_mem_cappedPiece_iff hK h₀ hP hx).2 (mem_connectedComponentIn ⟨mem_univ x, hx⟩),
      fun k h => hk ⟨k, h⟩⟩
    show w₀ ∈ connectedComponentIn _ x
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hwK

end FloerTheory.BorderedUniqueness
