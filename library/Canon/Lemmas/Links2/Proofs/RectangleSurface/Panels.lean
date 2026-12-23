import Canon.Lemmas.Links2.Proofs.FatGraph.Represents
import Canon.Lemmas.Links2.Proofs.RectangleSurface.CircleFolding
import Canon.Lemmas.Surface.FatGraph.Efficient.Weights
import Canon.Lemmas.Surface.FatGraph.Gluing.Stretch

/-!
# Surfaces glued from the rectangles of a fat graph

The proofs glue a surface from rectangles, one for each edge of a fat graph. The sides of the
rectangles are folded by contours, and a map of the fat graph to itself gives a homeomorphism of the
surface that stretches the rectangles. The lengths, the widths, the contours and the homeomorphism
are rectangles for this map in the official sense, and the surface glued from them is the same.

* `Published2.Links.RectangleSurface.folding`: the official rectangles for the map.
* `Published2.Links.RectangleSurface.surfaceHomeomorph`: the comparison of the surfaces, with the
  homeomorphisms that stretch the rectangles (`surfaceHomeomorph_stretch`).
-/

noncomputable section

open Complex Set Surface.FatGraph Surface.FatGraph.FatMap
open Published2.Links.FatGraph (spineMap)
open Published2.Links.SurfaceFatGraph (toFatGraph)
open Published2.RectangleSurface (Glued rectangle)

namespace Published2.Links.RectangleSurface

variable {G : Surface.FatGraph} {g : FatMap G G}

/-- The folding of the long sides of the rectangles, where the side on the left of a dart is named
after the reversed dart. -/
def faceContour (R : g.Rectangles) : Surface.Contour (toFatGraph G).facePerm R.len :=
  rename (π := G.nextPerm) (Function.Involutive.toPerm G.τ G.τ_τ)
    (fun d => (G.τ_τ _).trans (congrArg G.σ (G.τ_τ d)).symm) R.isLength_len.2 R.along

/-- The official folding of the circles around the faces. -/
def faces (R : g.Rectangles) : RectangleSurface.CircleFolding (toFatGraph G).facePerm R.len :=
  circleFolding R.len_pos (faceContour R)

/-- The official folding of the circles around the vertices. -/
def vertices (R : g.Rectangles) : RectangleSurface.CircleFolding (toFatGraph G).next R.wid :=
  circleFolding R.wid_pos R.cross

/-- Two points of long sides are identified exactly if one of them is folded to the other. -/
theorem along_rel_iff (R : g.Rectangles) {i j : G.Dart} {s t : ℝ} (hs : s ∈ Icc 0 (R.len i))
    (ht : t ∈ Icc 0 (R.len j)) :
    R.along.Rel (G.τ i, s) (G.τ j, t) ↔
      (faces R).Folds i s j t ∨ (faces R).Folds j t i s :=
  (rename_rel _ _ _ R.along (i, s) (j, t)).symm.trans
    (rel_iff_folds R.len_pos (faceContour R) hs ht)

variable (R : g.Folding)

/-- The official surface, glued from the rectangles of the proofs. -/
abbrev Surface : Type := Quot (Glued (faces R.toRectangles) (vertices R.toRectangles))

/-- A point of an official rectangle as a point of a panel. The link named after a dart runs along
the reversed dart, and the panel of a dart lies below its left side. -/
def pointEquiv : (Σ i, rectangle R.len R.wid i) ≃ R.shape.Point where
  toFun a := ⟨(G.τ a.1, a.2 - R.wid a.1 * I), by
    obtain ⟨i, z, ⟨h1, h2⟩, h3, h4⟩ := a
    change z.im ≤ R.wid i at h4
    exact ⟨by simpa [Folding.shape, R.isLength_len.2] using ⟨h1, h2⟩,
      by simpa [Folding.shape, R.isLength_wid.2] using ⟨h3, h4⟩⟩⟩
  invFun p := ⟨G.τ p.1.1, p.1.2 + R.wid p.1.1 * I, by
    obtain ⟨⟨d, z⟩, ⟨h1, h2⟩, h3, h4⟩ := p
    simp only [Folding.shape] at h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · simpa [R.isLength_len.2] using ⟨h1, h2⟩
    · simpa [R.isLength_wid.2] using ⟨by linarith, h4⟩⟩
  left_inv a := Sigma.subtype_ext (G.τ_τ _) (by simp [R.isLength_wid.2])
  right_inv p := Subtype.ext (Prod.ext (G.τ_τ _) (by simp [R.isLength_wid.2]))

/-- The points of the rectangles and those of the panels are matched continuously. -/
theorem continuous_pointEquiv : Continuous (pointEquiv R) := by
  have h (i : G.Dart) : Continuous fun z : rectangle R.len R.wid i =>
      (G.τ i, (z : ℂ) - R.wid i * I) := by fun_prop
  exact continuous_sigma fun i => (h i).subtype_mk _

/-- The rectangles are compact. -/
instance (i : G.Dart) : CompactSpace (rectangle R.len R.wid i) :=
  isCompact_iff_compactSpace.1 (isCompact_Icc.reProdIm isCompact_Icc)

/-- The points of the official rectangles are those of the panels. -/
def pointHomeomorph : (Σ i, rectangle R.len R.wid i) ≃ₜ R.shape.Point :=
  Continuous.homeoOfEquivCompactToT2 (continuous_pointEquiv R)

/-- The coordinates of a point of an official rectangle on the reversed dart. -/
theorem unzee_pointEquiv (i : G.Dart) (z : rectangle R.len R.wid i) :
    Folding.unzee (pointEquiv R ⟨i, z⟩).1 =
      (G.τ i, z.1.re, R.wid i - z.1.im) := by
  simp [Folding.unzee, pointEquiv]

/-- Points that are glued officially are glued in the proofs. -/
theorem related_of_glued {a b : Σ i, rectangle R.len R.wid i}
    (h : Glued (faces R.toRectangles) (vertices R.toRectangles) a b) :
    R.gluedSetoid (pointEquiv R a) (pointEquiv R b) := by
  rw [R.gluedSetoid_iff]
  rcases h with ⟨i, z, w, h⟩ | ⟨i, j, z, w, hz, hw, h⟩ | ⟨i, j, z, w, hz, hw, h⟩
  · have hin : R.InRect (G.τ i, z.1.re, R.wid i - z.1.im) :=
      unzee_pointEquiv R i z ▸ R.inRect_unzee.2 (pointEquiv R ⟨i, z⟩).2
    have hre : z.1.re + w.1.re = R.len i := congrArg re h
    have him : z.1.im + w.1.im = R.wid i := congrArg im h
    have e : (G.τ (G.τ i), w.1.re, R.wid (G.τ i) - w.1.im) =
        R.turnPt (G.τ i, z.1.re, R.wid i - z.1.im) := by
      simp only [Rectangles.turnPt, R.isLength_len.2, ← hre, ← him, add_sub_cancel_left]
    rw [unzee_pointEquiv, unzee_pointEquiv]
    exact e.symm ▸ .rel _ _ (.turn _ _ _ hin)
  · replace hz : z.1.im = R.wid i := hz
    replace hw : w.1.im = R.wid j := hw
    rw [unzee_pointEquiv, unzee_pointEquiv, hz, hw, sub_self, sub_self]
    exact .rel _ _ (.long _ _ _ _ (R.isLength_len.2 i ▸ z.2.1) (R.isLength_len.2 j ▸ w.2.1)
      ((along_rel_iff _ z.2.1 w.2.1).2 (.inl h)))
  · have hturn (i : G.Dart) (z : rectangle R.len R.wid i) (hz : z.1.re = R.len i) :
        R.Related (i, 0, z.1.im) (G.τ i, z.1.re, R.wid i - z.1.im) := by
      rw [hz, ← sub_zero (R.len i)]
      exact .rel _ _ (.turn i 0 _ ⟨⟨le_rfl, (R.len_pos i).le⟩, z.2.2⟩)
    rw [unzee_pointEquiv, unzee_pointEquiv]
    exact (hturn i z hz).symm.trans _ _ _ (.trans _ _ _ (.rel _ _ (.short i j _ _ z.2.2 w.2.2
      ((rel_iff_folds R.wid_pos R.cross z.2.2 w.2.2).2 (.inl h)))) (hturn j w hw))

/-- The point of the official surface that belongs to a point of the rectangles, if it is one. -/
def surfacePoint (p : RectPoint G) : Option (Surface R) :=
  open Classical in
  if h : R.InRect p then some (Quot.mk _ ((pointEquiv R).symm (R.point p h))) else none

/-- The point of the official surface that belongs to a point of a panel. -/
theorem surfacePoint_unzee (p : R.shape.Point) :
    surfacePoint R (Folding.unzee p.1) = some (Quot.mk _ ((pointEquiv R).symm p)) := by
  have h : R.point (Folding.unzee p.1) (R.inRect_unzee.2 p.2) = p :=
    Subtype.ext (Folding.unzee_injective (R.unzee_point _ _))
  simp only [surfacePoint, dif_pos (R.inRect_unzee.2 p.2), h]

/-- Points that are glued in the proofs are one point of the official surface. -/
theorem surfacePoint_eq_of_glued {p q : RectPoint G} (h : R.Glued p q) :
    surfacePoint R p = surfacePoint R q := by
  let pt (p : RectPoint G) (hp : R.InRect p) : Surface R :=
    Quot.mk _ ((pointEquiv R).symm (R.point p hp))
  have hsome {p q : RectPoint G} (hp : R.InRect p) (hq : R.InRect q) (h : pt p hp = pt q hq) :
      surfacePoint R p = surfacePoint R q := by
    simp only [surfacePoint, dif_pos hp, dif_pos hq]
    exact congrArg some h
  rcases h with ⟨d, x, y, h⟩ | ⟨d, d', t, t', ht, ht', h⟩ | ⟨d, d', t, t', ht, ht', h⟩
  · refine hsome h (R.inRect_turnPt h) (Quot.sound (.turn (G.τ d) _ _ (Complex.ext ?_ ?_))) <;>
      simp [Folding.point, R.isLength_len.2, R.isLength_wid.2]
  · have hturn {d : G.Dart} {t : ℝ} (ht : t ∈ Icc 0 (R.wid d)) :
        pt (d, 0, t) (R.inRect_shortPt (p := (d, t)) ht) =
          Quot.mk _ ⟨d, ⟨R.len d, t⟩, right_mem_Icc.2 (R.len_pos d).le, ht⟩ :=
      (Quot.sound (.turn d _ _ (Complex.ext (by simp [Folding.point])
        (by simp [Folding.point])))).symm
    have key {d d' : G.Dart} {t t' : ℝ} (ht : t ∈ Icc 0 (R.wid d)) (ht' : t' ∈ Icc 0 (R.wid d'))
        (h : (vertices R.toRectangles).Folds d t d' t') :
        surfacePoint R (d, 0, t) = surfacePoint R (d', 0, t') :=
      hsome _ _ ((hturn ht).trans
        ((Quot.sound (.vertex d d' _ _ rfl rfl h)).trans (hturn ht').symm))
    exact ((rel_iff_folds R.wid_pos R.cross ht ht').1 h).elim (key ht ht') fun h =>
      (key ht' ht h).symm
  · have key {d d' : G.Dart} {t t' : ℝ} (ht : t ∈ Icc 0 (R.len d)) (ht' : t' ∈ Icc 0 (R.len d'))
        (h : (faces R.toRectangles).Folds (G.τ d) t (G.τ d') t') :
        surfacePoint R (d, t, 0) = surfacePoint R (d', t', 0) :=
      hsome (R.inRect_longPt (p := (d, t)) ht) (R.inRect_longPt (p := (d', t')) ht')
        (Quot.sound (.face (G.τ d) (G.τ d') _ _ (by simp [Folding.point, R.isLength_wid.2])
          (by simp [Folding.point, R.isLength_wid.2]) (by simpa [Folding.point] using h)))
    have h' := (along_rel_iff R.toRectangles (i := G.τ d) (j := G.τ d') (s := t) (t := t')
      (by rwa [R.isLength_len.2]) (by rwa [R.isLength_len.2])).1 (by rwa [G.τ_τ, G.τ_τ])
    exact h'.elim (key ht ht') fun h => (key ht' ht h).symm

/-- The official surface is the space that the proofs glue from the panels. -/
def gluedHomeomorph : Surface R ≃ₜ R.panels.Space where
  toFun := Quot.lift (fun a => R.panels.pt (pointHomeomorph R a)) fun a b h =>
    R.panels.pt_eq_pt.2 (related_of_glued R h)
  invFun := Quotient.lift (fun p => Quot.mk _ ((pointHomeomorph R).symm p)) fun p q h =>
    Option.some_injective _ ((surfacePoint_unzee R p).symm.trans
      ((congrArg (Quot.lift (surfacePoint R) fun _ _ => surfacePoint_eq_of_glued R)
        (Quot.eqvGen_sound (R.gluedSetoid_iff.1 h))).trans (surfacePoint_unzee R q)))
  left_inv := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) ((pointHomeomorph R).symm_apply_apply a)
  right_inv := by
    rintro ⟨p⟩
    exact congrArg R.panels.pt ((pointHomeomorph R).apply_symm_apply p)
  continuous_toFun := continuous_quot_lift _
    (R.panels.continuous_pt.comp (pointHomeomorph R).continuous)
  continuous_invFun := Continuous.quotient_lift
    (continuous_quot_mk.comp (pointHomeomorph R).symm.continuous) _

/-- The homeomorphism of the official surface that stretches the rectangles. -/
def stretch : Surface R ≃ₜ Surface R :=
  (gluedHomeomorph R).trans (R.stretch.trans (gluedHomeomorph R).symm)

/-- The stretched rectangle of a link is laid over those of the links in its path. -/
theorem exists_stretch_mk (s : (spineMap g.toWalkMap).Strand) :
    ∃ y, ∀ z : rectangle R.len R.wid s.edge,
      let x := R.r * z.1.re - ((((spineMap g.toWalkMap).onEdge s.edge).take s.index).map R.len).sum
      x ∈ Icc 0 (R.len ((spineMap g.toWalkMap).over s)) →
        ∃ w : rectangle R.len R.wid ((spineMap g.toWalkMap).over s),
          (w : ℂ) = ⟨x, y + z.1.im / R.r⟩ ∧
            stretch R (Quot.mk _ ⟨s.edge, z⟩) = Quot.mk _ ⟨(spineMap g.toWalkMap).over s, w⟩ := by
  obtain ⟨i, k, hk⟩ := s
  have hk' : k < (g.word (G.τ i)).length := by simpa [spineMap] using hk
  let t : g.Strands := ⟨G.τ i, k, hk'⟩
  have ho : (spineMap g.toWalkMap).over ⟨i, k, hk⟩ = G.τ t.over := List.getElem_map _
  rw [ho]
  refine ⟨R.wid t.over - g.widthBefore R.wid R.r t - R.wid i / R.r, fun z => ?_⟩
  have hb : ((((spineMap g.toWalkMap).onEdge i).take k).map R.len).sum = g.before R.len t := by
    simp [spineMap, before, List.map_take, Function.comp_def, R.isLength_len.2, t]
  intro x hx
  have hx' : x = R.r * z.1.re - g.before R.len t := congrArg (R.r * z.1.re - ·) hb
  let q : RectPoint G := (t.over, x, g.widthBefore R.wid R.r t + (R.wid i - z.1.im) / R.r)
  have hi : R.IsImage (Folding.unzee (pointEquiv R ⟨i, z⟩).1) q := by
    rw [unzee_pointEquiv]
    exact ⟨t, rfl, hx' ▸ R.isLength_len.2 t.over ▸ hx, by rw [← hx']⟩
  have hq : R.InRect q := R.inRect_of_isImage (R.inRect_unzee.2 (pointEquiv R ⟨i, z⟩).2) hi
  have hy : R.wid t.over - g.widthBefore R.wid R.r t - R.wid i / R.r + z.1.im / R.r =
      R.wid t.over - q.2.2 := by
    simp only [q]
    ring
  let w : rectangle R.len R.wid (G.τ t.over) := ⟨⟨x, R.wid t.over - q.2.2⟩, hx, by
    change R.wid t.over - q.2.2 ∈ Icc 0 (R.wid (G.τ t.over))
    rw [R.isLength_wid.2]
    exact ⟨sub_nonneg.2 hq.2.2, sub_le_self _ hq.2.1⟩⟩
  refine ⟨w, by rw [hy], ?_⟩
  change (gluedHomeomorph R).symm (R.stretchFun (R.panels.pt (pointEquiv R ⟨i, z⟩))) = _
  rw [Homeomorph.symm_apply_eq]
  refine (R.stretchFun_pt hq hi).trans
    (congrArg R.panels.pt (Subtype.ext (Folding.unzee_injective ?_)))
  have e : q = (G.τ (G.τ t.over), x, R.wid (G.τ t.over) - (R.wid t.over - q.2.2)) := by
    rw [G.τ_τ, R.isLength_wid.2, sub_sub_cancel]
  exact (R.unzee_point _ _).trans (e.trans (unzee_pointEquiv R (G.τ t.over) w).symm)

/-- **The official rectangles** for the map of a fat graph to itself. The official fat graph has the
link named after a dart run towards the tail of the dart. -/
def folding : RectangleSurface.Folding (spineMap g.toWalkMap) where
  length := R.len
  width := R.wid
  length_pos := R.len_pos
  width_pos := R.wid_pos
  length_reverse := R.isLength_len.2
  width_reverse := R.isLength_wid.2
  faces := faces R.toRectangles
  vertices := vertices R.toRectangles
  eq_of_folds i j h := R.corner_unique i j ((rel_iff_folds R.wid_pos R.cross
    (left_mem_Icc.2 (R.wid_pos i).le) (left_mem_Icc.2 (R.wid_pos j).le)).2 (.inl h))
  factor := R.r
  one_lt_factor := R.one_lt
  sum_length i := by
    rw [← R.isLength_len.2, ← R.stretch_len]
    simp [spineMap, FatMap.stretch, Function.comp_def, R.isLength_len.2]
  sum_width j := by
    classical
    rw [← R.isLength_wid.2, ← R.sum_over, sum_filter_over, finsum_eq_sum_of_fintype]
    refine Fintype.sum_equiv (Function.Involutive.toPerm G.τ G.τ_τ) _ _ fun i => ?_
    have h := List.count_map_of_injective (g.word (G.τ i)) G.τ
      (Function.LeftInverse.injective G.τ_τ) (G.τ j)
    rw [G.τ_τ] at h
    change _ = R.wid (G.τ i) * ((g.word (G.τ i)).count (G.τ j) : ℝ)
    rw [← h, R.isLength_wid.2, mul_comm]
    rfl
  stretch := stretch R
  stretch_mk := exists_stretch_mk R

/-- **The surfaces glued from the rectangles are the same.** The official surface of the rectangles
is the space that the proofs glue from the panels. -/
def surfaceHomeomorph : (folding R).Surface ≃ₜ R.panels.Space :=
  gluedHomeomorph R

/-- The homeomorphism of the surfaces keeps the points of the rectangles. -/
theorem surfaceHomeomorph_mk (a : Σ i, rectangle R.len R.wid i) :
    surfaceHomeomorph R (Quot.mk _ a) = R.panels.pt (pointEquiv R a) :=
  rfl

/-- The stretched homeomorphism is the same. -/
theorem surfaceHomeomorph_stretch (x : (folding R).Surface) :
    surfaceHomeomorph R ((folding R).stretch x) = R.stretch (surfaceHomeomorph R x) :=
  (gluedHomeomorph R).apply_symm_apply _

end Published2.Links.RectangleSurface
