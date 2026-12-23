/-
The ribbon graph of a cobordism back from a cut surface.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Figure
import Canon.Lemmas.DefectTQFT.RT.Reframe

/-!
# The ribbon graph of a cobordism back from a cut surface

Over the marked points off the centres of some pairs of caps there are vertical strands, and for
each pair one strand runs along the whole arch over the column of its lower centre, without coupons.
With the chart into the glued cylinder this drawing is a graph for the surface with points of
opposite signs at the two centres of each pair.  Its ribbons are vertical, and those over the
centres of a pair are one ribbon, which crosses the identified discs at their centres.

## Main definitions

* `FurtherNotions.FRSGluing.lineDiagram L W`: the drawing, with the colour `W j` on the pair `j`.
* `FurtherNotions.FRSGluing.IsThreaded L W m`: `m` are such marked points.
* `FurtherNotions.FRSGluing.lineCobordism G hf h`: the cobordism with this graph.

## Main results

* `FurtherNotions.FRSGluing.figure_lineCobordism_fst`: its ribbons.
* `FurtherNotions.FRSGluing.figure_lineCobordism_snd`: it has no coupons.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Manifold Set Filter Function
open DefectTQFT.FRS DefectTQFT.FRS.CapModel DefectTQFT.FRS.HalfAngle
open CGP (planeEuclid tube tubeCentre tubeWidth)
open CGP.GluingExists (mfderiv_velocity)
open DefectTQFT.MappingCylinder (withMarks)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section Strand

/-- A property near an end of an arch may be tested along the ribbon of a pair that ends there. -/
theorem eventually_of_param {Q : ℝ → Prop} {b : Bool}
    (h : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level b), Q (CapLayout.param b s)) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level b), Q s := by
  obtain ⟨h0, h1, h2⟩ := couponBase_bounds
  set r : ℝ → ℝ := fun s => (s - CapLayout.param b 0) / CapLayout.rate b
  have hb := (CapLayout.rate_pos b).ne'
  have hr : ∀ s, CapLayout.param b (r s) = s := fun s => by
    cases b <;> simp only [CapLayout.param, CapLayout.rate, Bool.false_eq_true, if_false, if_true,
      r] at hb ⊢ <;> field_simp <;> ring
  have ht : Tendsto r (𝓝[Icc (0 : ℝ) 1] (level b)) (𝓝[Icc (0 : ℝ) 1] (level b)) := by
    have hc : Continuous r := (continuous_id.sub continuous_const).div_const _
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have e : r (level b) = level b := CapLayout.param_injective b
        ((hr _).trans (by cases b <;> simp [CapLayout.param, level]))
      simpa only [e] using (hc.tendsto (level b)).mono_left nhdsWithin_le_nhds
    · cases b
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h0)]
          with s hs hs'
        simpa [r, CapLayout.param, CapLayout.rate, div_le_one h0] using
          ⟨div_nonneg hs.1 h0.le, (mem_Iio.1 hs').le⟩
      · have h3 : 0 < 1 - couponBase true := by linarith
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds
          (show couponBase true < level true by simp [level]; linarith))] with s hs hs'
        simpa [r, CapLayout.param, CapLayout.rate, div_le_one h3] using
          ⟨div_nonneg (sub_nonneg.2 (mem_Ioi.1 hs').le) h3.le, hs.2⟩
  exact (ht.eventually h).mono fun s hs => hr s ▸ hs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {n : ℕ} {P : ArcPairs S} {D : MarkTubes S n} (L : CapLayout P D)
  (W : Fin P.num → C)

/-- The marked points off the centres, and the pairs. -/
abbrev Line (_L : CapLayout P D) : Type :=
  {i : Fin n // (D.mark i).pt ∉ P.centres} ⊕ Fin P.num

/-- The numbering of the strands. -/
def lineNumber : Line L ≃ Fin (Nat.card (Line L)) :=
  Finite.equivFin _

/-- The curve of a strand. -/
def lineCurve : Line L → ℝ → ℝ × ℝ × ℝ
  | Sum.inl i, s => ((tubeCentre n i.1).1, (tubeCentre n i.1).2, s)
  | Sum.inr j, s => archPoint n (L.col j) (s, 0, 0)

/-- The framing of a strand. -/
def lineNormal : Line L → ℝ → ℝ × ℝ × ℝ
  | Sum.inl i, _ => ((D.frame i.1).1, (D.frame i.1).2, 0)
  | Sum.inr j, s => -L.scaleAt j s • archNormal n s

/-- The direction of a strand: through the discs from the lower cap to the upper one. -/
def lineDirection : Line L → Bool
  | Sum.inl i => (D.mark i.1).positive
  | Sum.inr _ => true

/-- The colour of a strand. -/
def lineColour : Line L → C
  | Sum.inl i => (D.mark i.1).colour
  | Sum.inr j => W j

/-- The ends of a strand along an arch. -/
theorem lineCurve_near_end (j : Fin P.num) (b : Bool) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level b),
      lineCurve L (Sum.inr j) s = ((L.endPoint (Sum.inr (j, b)) false).1.1,
        (L.endPoint (Sum.inr (j, b)) false).1.2, if b then 1 - s else s) ∧
      lineNormal L (Sum.inr j) s = ((L.endPoint (Sum.inr (j, b)) false).2.1.1,
        (L.endPoint (Sum.inr (j, b)) false).2.1.2, 0) :=
  eventually_of_param (L.curve_near_end j b)

/-- The strand through an arch ends at the points of its columns. -/
theorem lineCurve_level (j : Fin P.num) (b : Bool) :
    lineCurve L (Sum.inr j) (level b) = ((L.endPoint (Sum.inr (j, b)) false).1.1,
      (L.endPoint (Sum.inr (j, b)) false).1.2, 0) := by
  rw [((lineCurve_near_end L j b).self_of_nhdsWithin (level_mem_Icc b)).1]
  cases b <;> simp [level]

/-- Between its ends a strand lies in the open cube. -/
theorem lineCurve_mem_openCube (k : Line L) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    lineCurve L k s ∈ openCube := by
  rcases k with i | j
  · exact ⟨CGP.tubeCentre_mem_openSquare n i.1, hs⟩
  · obtain ⟨-, -, -, hU, haxis, -⟩ := archCoord_spec n (L.col j)
    obtain ⟨-, -, ht, hz, -⟩ := hU _ (haxis s hs)
    exact ⟨CapLayout.openSquare_of_tube ht, hz⟩

/-- The ends of a strand do not lie in the open cube. -/
theorem mem_Ioo_of_mem_openCube {k : Line L} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : lineCurve L k s ∈ openCube) : s ∈ Ioo (0 : ℝ) 1 := by
  rcases k with i | j
  · exact h.2
  · have h0 : ∀ b, s ≠ level b := fun b e => h.2.1.ne'
      ((congrArg (fun t => (lineCurve L (Sum.inr j) t).2.2) e).trans
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (lineCurve_level L j b)))
    exact ⟨lt_of_le_of_ne hs.1 (h0 false).symm, lt_of_le_of_ne hs.2 (h0 true)⟩

/-- The strands meet nowhere. -/
theorem lineCurve_injective {k l : Line L} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : lineCurve L k s = lineCurve L l t) : k = l ∧ s = t := by
  have hm : ∀ k s, ((lineCurve L k s).1, (lineCurve L k s).2.1) ∈
      tube n (match k with | Sum.inl i => i.1 | Sum.inr j => L.col j) := by
    rintro (i | j) s
    exacts [CGP.tubeCentre_mem_tube n i.1, L.mem_tube_arch]
  have e := CGP.eq_of_mem_tube (hm k s) (h ▸ hm l t)
  rcases k with i | j <;> rcases l with i' | j' <;> simp only at e
  · exact ⟨congrArg Sum.inl (Subtype.ext e), congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h⟩
  · exact absurd (e ▸ L.mark_col_mem_centres j') i.2
  · exact absurd (e ▸ L.mark_col_mem_centres j) i'.2
  · obtain rfl := L.injective_col e
    exact ⟨rfl, archPoint_injOn n (L.col j) hs ht h⟩

/-- The point of the bottom face under an end of a strand. -/
def lineFoot (k : L.Ribbon) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((L.endPoint k false).1, (L.endPoint k false).2.1, match k with
    | Sum.inl i => ((D.mark i.1).colour, (D.mark i.1).positive)
    | Sum.inr (j, b) => (W j, !b))

/-- The points under the strands. -/
def lineBottom : Boundary C where
  pts := range (lineFoot L W)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨k, rfl⟩
    exact L.bottom.mem_openSquare (L.endPoint k false) ⟨k, rfl⟩
  framing_ne_zero := by
    rintro _ ⟨k, rfl⟩
    exact L.bottom.framing_ne_zero (L.endPoint k false) ⟨k, rfl⟩
  position_injective := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h
    rw [L.eq_of_endPoint_eq h]

/-- The graph of the drawing. -/
abbrev lineGraph : RibbonGraphB where
  ribbons := Nat.card (Line L)
  coupons := 0
  dir r := lineDirection L ((lineNumber L).symm r)
  annular _ := false
  legs c := c.elim0
  legs_nodup c := c.elim0
  legs_disjoint c := c.elim0
  annular_not_leg _ _ c := c.elim0

/-- No end of a strand is at a coupon. -/
theorem isFree_lineGraph (b : Fin (Nat.card (Line L)) × Bool) : (lineGraph L).IsFree b :=
  ⟨rfl, fun c => c.elim0⟩

/-- **The drawing.** -/
def lineDiagram : Diagram (lineBottom L W) L.top where
  graph := lineGraph L
  colouring := ⟨lineColour L W ∘ (lineNumber L).symm, fun c => c.elim0⟩
  strand r := lineCurve L ((lineNumber L).symm r)
  framing r := lineNormal L ((lineNumber L).symm r)
  plaque c := c.elim0
  boundary_covered := by
    intro top a ha
    cases top
    · obtain ⟨i | ⟨j, b⟩, rfl⟩ := ha
      · exact ⟨(lineNumber L (Sum.inl i), false), isFree_lineGraph L _,
          by simp [lineCurve, level, lineFoot, CapLayout.endPoint, MarkTubes.endPoint]⟩
      · exact ⟨(lineNumber L (Sum.inr j), b), isFree_lineGraph L _,
          by simpa [level, lineFoot] using lineCurve_level L j b⟩
    · obtain ⟨i, rfl⟩ := ha
      exact ⟨(lineNumber L (Sum.inl i), true), isFree_lineGraph L _,
        by simp [lineCurve, level, MarkTubes.endPoint]⟩
  plaque_upward c := c.elim0
  strand_contDiff r := by
    rcases (lineNumber L).symm r with i | j
    · exact contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    · exact (contDiff_archPoint n _).comp
        (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  framing_contDiff r := by
    rcases (lineNumber L).symm r with i | j
    · exact contDiff_const
    · exact (contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))).neg.smul
        (contDiff_archNormal n)
  plaque_contDiff c := c.elim0
  framing_independent r s _ := by
    rcases (lineNumber L).symm r with i | j
    · have hd : HasDerivAt (lineCurve L (Sum.inl i)) (0, 0, 1) s :=
        (hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk (hasDerivAt_id s))
      rw [hd.deriv, LinearIndependent.pair_iff]
      intro a b h
      simp [lineNormal, Prod.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h3, ?_⟩
      by_contra hb
      exact D.frame_ne_zero i.1
        (Prod.ext (h1.resolve_left hb) (h2.resolve_left hb))
    · have h := linearIndependent_arch n (L.col j) s one_ne_zero
        (neg_ne_zero.2 (L.scaleAt_pos j s).ne')
      rwa [one_smul] at h
  plaque_immersion c := c.elim0
  annular_periodic _ h := by simp at h
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨h1, h2⟩ := lineCurve_injective L hs hs' h
    exact ⟨(lineNumber L).symm.injective h1, Or.inl h2⟩
  plaque_injective c := c.elim0
  strand_plaque _ c := c.elim0
  legs_attached c := c.elim0
  strand_mem_openCube r s hs hfree := by
    have h0 : s ≠ 0 := by simpa [level] using hfree false (isFree_lineGraph L _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (isFree_lineGraph L _)
    exact lineCurve_mem_openCube L _ ⟨lt_of_le_of_ne hs.1 h0.symm, lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube c := c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    obtain ⟨k, rfl⟩ := (lineNumber L).surjective r
    rcases k with i | j
    · cases e
      · refine ⟨false, _, ⟨Sum.inl i, rfl⟩, by simp [lineColour, lineFoot],
          by simp [RibbonGraphB.upward, lineDirection, lineFoot], ?_, ?_,
          Eventually.of_forall fun s => ?_⟩
        · simp [lineCurve, level, lineFoot, CapLayout.endPoint, MarkTubes.endPoint]
        · simp [lineNormal, lineFoot, CapLayout.endPoint, MarkTubes.endPoint]
        · simp [lineCurve, lineNormal, lineFoot, CapLayout.endPoint, MarkTubes.endPoint]
      · refine ⟨true, _, ⟨i, rfl⟩, by simp [lineColour, MarkTubes.endPoint],
          by simp [RibbonGraphB.upward, lineDirection, MarkTubes.endPoint], ?_, ?_,
          Eventually.of_forall fun s => ?_⟩
        · simp [lineCurve, level, MarkTubes.endPoint]
        · simp [lineNormal, MarkTubes.endPoint]
        · simp [lineCurve, lineNormal, MarkTubes.endPoint]
    · obtain ⟨hc, hn⟩ := (lineCurve_near_end L j e).self_of_nhdsWithin (level_mem_Icc e)
      refine ⟨false, _, ⟨Sum.inr (j, e), rfl⟩, by simp [lineColour, lineFoot],
        by cases e <;> simp [RibbonGraphB.upward, lineDirection, lineFoot], ?_, ?_, ?_⟩
      · simpa [level, lineFoot] using lineCurve_level L j e
      · simpa [lineFoot] using hn
      · filter_upwards [lineCurve_near_end L j e] with s hs
        simp only [Equiv.symm_apply_apply]
        exact ⟨by rw [hs.1]; rfl, by rw [hs.1]; rfl, hs.2.trans hn.symm⟩

end Strand

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {n : ℕ} {D : MarkTubes S n}

/-- The marked points `m` are those of `S` off the centres and, at the centres of each pair `j`,
points of opposite signs and of colour `W j`. -/
structure IsThreaded (L : CapLayout P D) (W : Fin P.num → C) (m : Set (MarkedPoint C S.surface)) :
    Prop where
  finite : m.Finite
  injOn : InjOn MarkedPoint.pt m
  mem_iff : ∀ p : MarkedPoint C S.surface, p.pt ∉ P.centres → (p ∈ m ↔ p ∈ S.marks)
  exists_mark : ∀ j b, ∃ p ∈ m, p.pt = P.cap j b (pole b) ∧ p.positive = (!b) ∧ p.colour = W j ∧
    (p.vec : EuclideanSpace ℝ (Fin 2)) = L.scale j b •
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (pole b) (0, 1, 0) : EuclideanSpace ℝ (Fin 2))

variable (G : CapProjection P glue) {L : CapLayout P D} {W : Fin P.num → C}
  {m : Set (MarkedPoint C S.surface)}

/-- The feet of a strand through the discs lie over the centres. -/
theorem isProductEnd_foot (hn : (G.drawingNhd L).Nonempty) (j : Fin P.num) (b : Bool)
    {p : MarkedPoint C S.surface} (hpt : p.pt = P.cap j b (pole b)) (hpos : p.positive = !b)
    (hcol : p.colour = W j) (hvec : (p.vec : EuclideanSpace ℝ (Fin 2)) = L.scale j b •
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (pole b) (0, 1, 0) :
        EuclideanSpace ℝ (Fin 2))) :
    IsProductEnd G.space.inCollar (G.drawingNhd L) (G.drawingChart L hn) false
      (lineFoot L W (Sum.inr (j, b))) p := by
  obtain ⟨-, -, h⟩ := G.isProductEnd_bottom_pair (L := L) hn j b
    (m := { p with positive := false, colour := P.colour j b }) hpt rfl rfl hvec
  exact ⟨hcol.symm, hpos.symm, h⟩

/-- The points of the drawing in the open cube lie in the tubes. -/
theorem support_lineDiagram_subset :
    (lineDiagram L W).support ∩ openCube ⊆ G.drawingNhd L := by
  rintro _ ⟨hp | hp, hcube⟩
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨k, rfl⟩ := (lineNumber L).surjective r
    simp only [lineDiagram, Equiv.symm_apply_apply] at hcube ⊢
    rcases k with i | j
    · exact Or.inl ⟨i.1, i.2, CGP.tubeCentre_mem_tube n i.1, hcube.2, by
        simpa [lineCurve, D.coord_centre] using G.mark_mem_safe _ (D.mark_mem i.1) i.2⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _
        ((archCoord_spec n (L.col j)).2.2.2.2.1 _ (mem_Ioo_of_mem_openCube L hs hcube))⟩)
  · obtain ⟨c, -⟩ := mem_iUnion.1 hp
    exact c.elim0

/-- **The cobordism** of the glued cylinder with strands through the identified discs. -/
def lineCobordism (hf : IsFolded P glue) (h : IsThreaded L W m) :
    DecoratedCobordism (withMarks S m h.finite h.injOn) T where
  toBordismB := G.space
  weight := 0
  graph :=
    { bottom := lineBottom L W
      top := L.top
      diagram := lineDiagram L W
      nhd := G.drawingNhd L
      chart := G.drawingChart L
      isOpen_nhd := G.isOpen_drawingNhd L
      support_subset_nhd := support_lineDiagram_subset G
      contMDiffOn_chart := fun hn p hp =>
        (G.contMDiffAt_drawingChart L hn hp).1.contMDiffWithinAt
      injOn_chart := fun hn => G.injOn_drawingChart L hn
      preservesAt_chart := fun hn p hp => (G.contMDiffAt_drawingChart L hn hp).2
      bottom_end := by
        rintro _ ⟨i | ⟨j, b⟩, rfl⟩
        · exact ⟨_, (h.mem_iff _ i.2).2 (D.mark_mem i.1), G.nonempty_of_free i.2,
            G.isProductEnd_bottom_free _ i.2⟩
        · obtain ⟨p, hp, h1, h2, h3, h4⟩ := h.exists_mark j b
          exact ⟨p, hp, G.nonempty_of_pair j, isProductEnd_foot G _ j b h1 h2 h3 h4⟩
      marks_bottom := fun p hp => by
        by_cases hc : p.pt ∈ P.centres
        · obtain ⟨⟨j, b⟩, e⟩ := hc
          obtain ⟨q, hq, h1, h2, h3, h4⟩ := h.exists_mark j b
          obtain rfl := h.injOn hq hp (h1.trans e)
          exact ⟨_, ⟨Sum.inr (j, b), rfl⟩, G.nonempty_of_pair j,
            isProductEnd_foot G _ j b h1 h2 h3 h4⟩
        · obtain ⟨i, rfl⟩ := D.exists_mark p ((h.mem_iff p hc).1 hp)
          exact ⟨_, ⟨Sum.inl ⟨i, hc⟩, rfl⟩, G.nonempty_of_free hc, G.isProductEnd_bottom_free _ hc⟩
      top_end := by
        rintro _ ⟨i, rfl⟩
        obtain ⟨m', hm', -, he⟩ := G.exists_isProductEnd_top hf (G.nonempty_of_free i.2) i.2
        exact ⟨m', hm', _, he⟩
      marks_top := fun p hp => by
        obtain ⟨q, hq, hc, hg⟩ := hf.marks_surj p hp
        obtain ⟨i, rfl⟩ := D.exists_mark q hq
        obtain ⟨m', hm', hpt, he⟩ :=
          G.exists_isProductEnd_top hf (G.nonempty_of_free (L := L) hc) hc
        obtain rfl := T.injOn_pt hm' hp (hpt.trans hg)
        exact ⟨_, ⟨⟨i, hc⟩, rfl⟩, _, he⟩ }

/-- The image at a point of a strand over a marked point off the centres. -/
theorem image_line_free (hn : (G.drawingNhd L).Nonempty) {i : Fin n}
    (hi : (D.mark i).pt ∉ P.centres) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pushPoint (G.drawingChart L hn) ''
        {z ∈ (lineDiagram L W).figure.1 | z.1 = ((tubeCentre n i).1, (tubeCentre n i).2, t)} =
      coreFigure (cylinderLift G.proj) (D.mark i) t := by
  have hp : (((tubeCentre n i).1, (tubeCentre n i).2, t) : ℝ × ℝ × ℝ) ∈ G.drawingNhd L :=
    Or.inl ⟨i, hi, CGP.tubeCentre_mem_tube n i, ht, by
      simpa [D.coord_centre] using G.mark_mem_safe _ (D.mark_mem i) hi⟩
  refine image_at_core (γ := fun _ => tubeCentre n i) (γ' := 0) (A := fun x => (x.1, x.2.1))
    (l := id) (g := D.coord i) (ν := D.frame i) (a := tubeCentre n i) (v := D.frame i)
    (lineDiagram L W) (G.mdifferentiableAt_lift ht _)
    ((G.contMDiffAt_drawingChart L hn hp).1.mdifferentiableAt (by simp))
    (G.eventuallyEq_chart_free L hn hi (CGP.tubeCentre_mem_tube n i)) (by fun_prop)
    ((D.contMDiff_coord i).mdifferentiableAt (by simp)) differentiableAt_id (by simp)
    (hasDerivAt_const _ _) (Eventually.of_forall fun _ => rfl) ?_ (D.coord_centre i)
    (D.mfderiv_coord_frame i) ?_
  · have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) _
        ((tubeCentre n i).1, (tubeCentre n i).2, t) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
    simp [hπ.fderiv]
  · refine ⟨lineNumber L (Sum.inl ⟨i, hi⟩), t, Ioo_subset_Icc_self ht, 1, one_pos, 1, one_pos, 0,
      ?_⟩
    simp only [lineDiagram, Function.comp_apply, Equiv.symm_apply_apply, lineDirection, lineColour]
    have hd : deriv (lineCurve L (Sum.inl ⟨i, hi⟩)) t = (0, 0, 1) :=
      ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv
    simp [hd, lineCurve, lineNormal]

/-- The image at a point of a strand of a pair, on the side `b` of the identified discs. -/
theorem image_line_arch (hn : (G.drawingNhd L).Nonempty) (j : Fin P.num) {b : Bool} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hside : 0 < side b * depthAt s)
    {p : MarkedPoint C S.surface} (hpt : p.pt = P.cap j b (pole b)) (hpos : p.positive = !b)
    (hcol : p.colour = W j)
    (hvec : (p.vec : EuclideanSpace ℝ (Fin 2)) = L.scale j b •
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (pole b) (0, 1, 0) :
        EuclideanSpace ℝ (Fin 2))) :
    pushPoint (G.drawingChart L hn) ''
        {z ∈ (lineDiagram L W).figure.1 | z.1 = lineCurve L (Sum.inr j) s} =
      coreFigure (cylinderLift G.proj) p (1 - side b * depthAt s) := by
  set v := 1 - side b * depthAt s with hvdef
  set x := lineCurve L (Sum.inr j) s with hxdef
  have hx : x = archPoint n (L.col j) (s, 0, 0) := rfl
  have hv : v ∈ Ioo (0 : ℝ) 1 := by
    have := abs_depthAt_lt hs
    rw [← abs_side_mul b, abs_of_pos hside] at this
    exact ⟨by linarith, by linarith⟩
  have hmem : ((s, 0, 0) : ℝ × ℝ × ℝ) ∈ archDomain n (L.col j) :=
    (archCoord_spec n (L.col j)).2.2.2.2.1 s hs
  have hxN : x ∈ G.drawingNhd L := Or.inr (mem_iUnion.2 ⟨j, _, hmem, hx.symm⟩)
  have hφd := (G.contMDiffAt_drawingChart L hn hxN).1.mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hlift := G.mdifferentiableAt_lift hv p.pt
  have hpole : P.cap j b (discPoint b (planeEuclid (0, -0))) = p.pt := by
    simp [Prod.mk_zero_zero, discPoint_zero, hpt]
  set a := L.scaleAt j s with hadef
  have ha : 0 < a := L.scaleAt_pos j s
  refine image_at_line (τ := deriv (lineCurve L (Sum.inr j)) s)
    (ν := lineNormal L (Sum.inr j) s) (d := 8 * (1 - s) ^ 3) (k := a / L.scale j b)
    (lineDiagram L W) (mul_pos (by norm_num) (pow_pos (sub_pos.2 hs.2) 3))
    (div_pos ha (L.scale_pos j b)) ?_ ?_ ?_ ?_
  · have h0 := (G.eventuallyEq_lift_arch hn j (b := b) (c := fun r => (r, 0, 0)) (t := s)
      (by fun_prop) hmem hside).self_of_nhds
    simp only [hpole] at h0
    exact hx ▸ h0
  · -- along the strand
    have hc : HasDerivAt (lineCurve L (Sum.inr j)) (deriv (lineCurve L (Sum.inr j)) s) s :=
      DifferentiableAt.hasDerivAt (((contDiff_archPoint n (L.col j)).comp
        (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), (0 : ℝ)))))).differentiable (by simp) s)
    have hl : HasDerivAt (fun r => 1 - side b * depthAt r) (-(side b * (8 * (1 - s) ^ 3))) s :=
      ((hasDerivAt_depthAt s).const_mul (side b)).const_sub 1
    have e : (G.drawingChart L hn ∘ lineCurve L (Sum.inr j)) =ᶠ[𝓝 s]
        (fun r => cylinderLift G.proj (r, p.pt)) ∘ fun r => 1 - side b * depthAt r := by
      filter_upwards [G.eventuallyEq_lift_arch hn j (b := b) (c := fun r => (r, 0, 0)) (t := s)
        (by fun_prop) hmem hside] with r hr
      simp only [hpole] at hr
      exact hr
    have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun r => cylinderLift G.proj (r, p.pt)) v :=
      MDifferentiableAt.comp (f := fun r : ℝ => (r, p.pt)) v hlift
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    set E : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => cylinderLift G.proj (r, p.pt)) v
    refine (mfderiv_velocity hφd hc).trans ?_
    rw [e.mfderiv_eq, mfderiv_comp s hline hl.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv]
    show E (ContinuousLinearMap.toSpanSingleton ℝ (-(side b * (8 * (1 - s) ^ 3))) 1) = _ • E 1
    rw [ContinuousLinearMap.toSpanSingleton_apply_one]
    refine (congrArg E ?_).trans (E.map_smul _ 1)
    cases b <;> simp [outward, side, hpos]
  · -- across the strand
    set f : ℝ → ℝ × ℝ × ℝ := fun r => discPoint b (planeEuclid (0, -(-a * r)))
    have hc : HasDerivAt (fun r : ℝ => x + r • lineNormal L (Sum.inr j) s)
        (lineNormal L (Sum.inr j) s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add x
    have hf : HasDerivAt f (0, a, 0) 0 := by
      have he : f = fun r => ((0 : ℝ), a * r, side b * √(1 - (a * r) ^ 2)) := by
        funext r
        simp [f, discPoint, CGP.norm_planeEuclid_sq]
      rw [he]
      refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ ?_)
      · simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
      · simpa using ((((((hasDerivAt_id (0 : ℝ)).const_mul a).pow 2).const_sub 1).sqrt
          (by simp)).const_mul (side b))
    have hf0 : f 0 = pole b := by simp [f, Prod.mk_zero_zero, discPoint_zero]
    have e : (G.drawingChart L hn ∘ fun r : ℝ => x + r • lineNormal L (Sum.inr j) s) =ᶠ[𝓝 0]
        (fun y => cylinderLift G.proj (v, y)) ∘ P.cap j b ∘ f := by
      filter_upwards [G.eventuallyEq_lift_arch hn j (b := b) (c := fun r => (s, 0, -a * r)) (t := 0)
        (by fun_prop) (by simpa using hmem) hside] with r hr
      refine (congrArg (G.drawingChart L hn) ?_).trans hr
      show x + r • lineNormal L (Sum.inr j) s = _
      rw [archPoint_snd_coord, hx]
      simp only [lineNormal, ← hadef, smul_smul]
      refine congrArg (_ + ·) (congrArg (· • archNormal n s) ?_)
      ring
    obtain ⟨O, hO, hsub, hcap⟩ := P.contMDiffOn_cap j b
    have hcap' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (f 0) := by
      rw [hf0]
      exact (hcap.contMDiffAt
        (hO.mem_nhds (hsub (CapLayout.pole_mem_hemisphere b)))).mdifferentiableAt (by simp)
    have hm : (P.cap j b ∘ f) 0 = p.pt := by rw [Function.comp_apply, hf0, hpt]
    have hsurf : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift G.proj (v, y))
        ((P.cap j b ∘ f) 0) := by
      rw [hm]
      exact hlift.comp p.pt (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    set A : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.drawingChart L hn) x
    set N : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift G.proj (v, y)) p.pt
    set K : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (pole b)
    have key : A (lineNormal L (Sum.inr j) s) = N (K (0, a, 0)) := by
      have h0 : x + (0 : ℝ) • lineNormal L (Sum.inr j) s = x := by simp
      refine (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.drawingChart L hn) y
        (lineNormal L (Sum.inr j) s) : EuclideanSpace ℝ (Fin (2 + 1)))) h0.symm).trans
        ((mfderiv_velocity (by rw [h0]; exact hφd) hc).trans ?_)
      rw [e.mfderiv_eq, mfderiv_comp 0 hsurf (hcap'.comp 0 hf.differentiableAt.mdifferentiableAt),
        mfderiv_comp 0 hcap' hf.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        hf.hasFDerivAt.fderiv]
      show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift G.proj (v, y)) ((P.cap j b ∘ f) 0)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (f 0)
          (ContinuousLinearMap.toSpanSingleton ℝ ((0, a, 0) : ℝ × ℝ × ℝ) 1)) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply_one, hm, hf0]
      rfl
    have hNK : N (K (0, a, 0)) = (a / L.scale j b) • N (L.scale j b • K (0, 1, 0)) := by
      rw [map_smul, smul_smul, div_mul_cancel₀ _ (L.scale_pos j b).ne', ← map_smul, ← map_smul]
      exact congrArg (fun y => N (K y)) (by simp)
    exact key.trans (hNK.trans (congrArg (fun y => (a / L.scale j b) • N y) hvec.symm))
  · refine ⟨lineNumber L (Sum.inr j), s, Ioo_subset_Icc_self hs, 1, one_pos, 1, one_pos, 0, ?_⟩
    simp only [lineDiagram, Function.comp_apply, Equiv.symm_apply_apply, lineDirection, lineColour,
      hcol]
    simp [hxdef, outward]

/-- The depth takes each value once along an arch. -/
theorem exists_depthAt {σ : ℝ} (h0 : -1 < σ) (h1 : σ < 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, depthAt s = σ := by
  refine ⟨depthInv σ, ⟨?_, ?_⟩, depthAt_depthInv h1.le⟩
  · have h := depthInv_lt h0 h1.le
    norm_num [depthInv] at h ⊢
    exact h
  · have h := depthInv_lt h1 le_rfl
    norm_num [depthInv] at h ⊢
    exact h

/-- The strand of a pair crosses the identified discs at their centres. -/
theorem drawingChart_of_depthAt_eq_zero (hn : (G.drawingNhd L).Nonempty) (j : Fin P.num) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (h0 : depthAt s = 0) :
    G.drawingChart L hn (lineCurve L (Sum.inr j) s) =
      G.proj (⟨1, right_mem_Icc.2 zero_le_one⟩, P.cap j true (pole true)) := by
  have hmem := (archCoord_spec n (L.col j)).2.2.2.2.1 s hs
  obtain ⟨-, -, ht, -, hinv⟩ := (archCoord_spec n (L.col j)).2.2.2.1 _ hmem
  show G.drawingChart L hn (archPoint n (L.col j) (s, 0, 0)) = _
  rw [G.chart_of_mem_col L hn ht, hinv, P.through_eq _ _ (depthShape_mem hmem)]
  simp [depthShape, h0, sideOf, throughPlane, Prod.mk_zero_zero, discPoint_zero, topHeight]

/-- **The ribbons of the cobordism** are vertical, off the centres of the identified discs. -/
theorem figure_lineCobordism_fst (hf : IsFolded P glue) (h : IsThreaded L W m) :
    {z ∈ (lineCobordism G hf h).graph.figure.1 | ∀ j, z.1 ≠
      G.proj (⟨1, right_mem_Icc.2 zero_le_one⟩, P.cap j true (pole true))} =
    (verticalFigure (withMarks S m h.finite h.injOn)
      fun t x => G.proj (projIcc (0 : ℝ) 1 zero_le_one t, x)).1 := by
  refine Eq.trans (Set.ext fun z => ?_) (verticalFigure_fst _ _).symm
  refine (and_congr_left' (CobordismGraph.mem_figure_fst_iff _ z)).trans
    (Iff.trans ?_ mem_ribbonsOver_iff.symm)
  constructor
  · rintro ⟨⟨hn, w, hw, hcube, rfl⟩, hz⟩
    obtain ⟨r, s, hs, α, hα, β, hβ, c, e⟩ := hw
    obtain ⟨k, rfl⟩ := (lineNumber L).surjective r
    have hwf : w ∈ (lineDiagram L W).figure.1 := ⟨_, s, hs, α, hα, β, hβ, c, e⟩
    have hw1 : w.1 = lineCurve L k s := by
      rw [e]
      exact congrArg (fun k => lineCurve L k s) ((lineNumber L).symm_apply_apply k)
    have hs' : s ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_mem_openCube L hs (by rwa [← hw1])
    have hm : pushPoint (G.drawingChart L hn) w ∈ pushPoint (G.drawingChart L hn) ''
        {z ∈ (lineDiagram L W).figure.1 | z.1 = lineCurve L k s} :=
      mem_image_of_mem _ ⟨hwf, hw1⟩
    rcases k with i | j
    · rw [show lineCurve L (Sum.inl i) s = ((tubeCentre n i.1).1, (tubeCentre n i.1).2, s) from rfl,
        image_line_free G hn i.2 hs'] at hm
      exact ⟨_, (h.mem_iff _ i.2).2 (D.mark_mem i.1), s, hs', hm⟩
    · have h0 : depthAt s ≠ 0 := fun h0 => hz j
        ((congrArg (G.drawingChart L hn) hw1).trans (drawingChart_of_depthAt_eq_zero G hn j hs' h0))
      obtain ⟨b, hb⟩ : ∃ b, 0 < side b * depthAt s := by
        rcases lt_or_gt_of_ne h0 with h0 | h0
        · exact ⟨false, by simpa [side] using h0⟩
        · exact ⟨true, by simpa [side] using h0⟩
      obtain ⟨p, hp, h1, h2, h3, h4⟩ := h.exists_mark j b
      rw [image_line_arch G hn j hs' hb h1 h2 h3 h4] at hm
      have hd := abs_depthAt_lt hs'
      rw [← abs_side_mul b, abs_of_pos hb] at hd
      exact ⟨p, hp, _, ⟨by linarith, by linarith⟩, hm⟩
  · rintro ⟨p, hp, v, hv, hz⟩
    refine ⟨?_, fun j e => ?_⟩
    · by_cases hc : p.pt ∈ P.centres
      · obtain ⟨⟨j, b⟩, e⟩ := hc
        obtain ⟨q, hq, h1, h2, h3, h4⟩ := h.exists_mark j b
        obtain rfl := h.injOn hq hp (h1.trans e)
        obtain ⟨s, hs, hσ⟩ := exists_depthAt (σ := side b * (1 - v))
          (by cases b <;> simp [side] <;> linarith [hv.1, hv.2])
          (by cases b <;> simp [side] <;> linarith [hv.1, hv.2])
        have hσ' : side b * depthAt s = 1 - v := by rw [hσ, side_mul_side_mul]
        have hn := G.nonempty_of_pair (L := L) j
        have hi := image_line_arch G hn j hs (by rw [hσ']; linarith [hv.2]) h1 h2 h3 h4
        rw [hσ', sub_sub_cancel] at hi
        obtain ⟨w, ⟨hw, hw1⟩, e'⟩ := hi.ge hz
        refine ⟨hn, w, hw, ?_, e'⟩
        exact hw1 ▸ lineCurve_mem_openCube L _ hs
      · obtain ⟨i, rfl⟩ := D.exists_mark p ((h.mem_iff p hc).1 hp)
        have hn := G.nonempty_of_free (L := L) hc
        obtain ⟨w, ⟨hw, hw1⟩, e'⟩ := (image_line_free G hn hc hv).ge hz
        refine ⟨hn, w, hw, ?_, e'⟩
        rw [hw1]
        exact ⟨CGP.tubeCentre_mem_openSquare n i, hv⟩
    · have h1 : ((projIcc (0 : ℝ) 1 zero_le_one v : Icc (0 : ℝ) 1) : ℝ) = 1 := by
        rcases (G.proj_eq_iff _ _).1 ((fst_of_mem_coreFigure hz).symm.trans e) with e' | ⟨e', -⟩
        exacts [congrArg (fun a => ((a.1 : Icc (0 : ℝ) 1) : ℝ)) e', e']
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv)] at h1
      exact hv.2.ne h1

/-- The cobordism has no coupons. -/
theorem figure_lineCobordism_snd (hf : IsFolded P glue) (h : IsThreaded L W m) :
    (lineCobordism G hf h).graph.figure.2 = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨-, _, ⟨c, -⟩, -⟩ := (CobordismGraph.mem_figure_snd_iff _ z).1 hz
  exact c.elim0

end Graph

end FurtherNotions.FRSGluing

end
