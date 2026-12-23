import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.BodyCoordinates
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.BodyLevels
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.VertexSurface

/-!
# The neighbourhood of the one-skeleton laid onto the bodies of a drawing

A vertex surface gives a map of the points of a cellulated space whose last two coordinates add up
to at most `1 / 2` onto the bodies of a drawing: the sum tells the level, the half of a tetrahedron
at the vertex is a cone in the box of the vertex and the other half lies in the box of the edge.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.cellLevel`: the sum of the last two coordinates.
* `LatticeConjectures.Skein.ThickGraph.bodyMap`: the map.

## Main results

* `LatticeConjectures.Skein.ThickGraph.bodyMap_vertex`,
  `LatticeConjectures.Skein.ThickGraph.bodyMap_edge`: the two formulas.
* `LatticeConjectures.Skein.ThickGraph.bodyMap_mem_bodyAt_iff`,
  `LatticeConjectures.Skein.ThickGraph.bodyMap_mem_closedBodyAt_iff`: the levels.
* `LatticeConjectures.Skein.ThickGraph.continuousOn_bodyMap`: continuity.
-/

open CombinatorialMapB Function Set Topology Filter

noncomputable section

namespace LatticeConjectures

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*}

namespace PlaquetteCurves

variable (L : PlaquetteCurves Γ P)

/-- The sum of the coordinates of two-cell and three-cell of a point of the cellulated space. -/
def cellLevel (y : L.cellulatedSpace) : ℝ :=
  SimplexGluing.coordinate (c := L.change) 2 y + SimplexGluing.coordinate (c := L.change) 3 y

/-- The sum at a point of a tetrahedron. -/
theorem cellLevel_mk (f : L.Flag) (t : stdSimplex ℝ (Fin 4)) :
    L.cellLevel (L.toCellulatedSpace f t) = Skein.levelSum t :=
  rfl

/-- The sum is continuous. -/
theorem continuous_cellLevel : Continuous L.cellLevel :=
  (SimplexGluing.continuous_coordinate 2).add (SimplexGluing.continuous_coordinate 3)

end PlaquetteCurves

namespace Skein

open Classical in
/-- The point of the link below a point of the cone at a vertex, as a point of the triangle. -/
def linkPoint (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 3) :=
  if h : linkVector x ∈ stdSimplex ℝ (Fin 3) then ⟨_, h⟩
  else ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩

/-- The coordinates of the point of the link. -/
theorem IsVertexHalf.linkPoint_val {x : stdSimplex ℝ (Fin 4)} (hx : IsVertexHalf x) :
    (linkPoint x).1 = linkVector x := by
  rw [linkPoint, dif_pos hx.linkVector_mem]

/-- The middle of the box of a vertex. -/
def boxCentre : ℝ × ℝ × ℝ :=
  (0, 1 / 2, 0)

/-- The gauge of the box of a vertex about its middle. -/
def boxGauge (c : ℝ × ℝ × ℝ) : ℝ :=
  max (8 / 15 * |c.1|) (max |2 * c.2.1 - 1| |c.2.2|)

/-- The gauge tells the box and its inside. -/
theorem boxGauge_iff (c : ℝ × ℝ × ℝ) :
    (boxGauge c ≤ 1 ↔ c ∈ bodyBox) ∧ (boxGauge c < 1 ↔ c ∈ bodyBoxOpen) := by
  simp only [boxGauge, bodyBox, bodyBoxOpen, mem_prod, mem_Icc, mem_Ioo, max_le_iff, max_lt_iff,
    abs_le, abs_lt]
  constructor <;> constructor
  · rintro ⟨h₁, ⟨a, b⟩, h₃⟩
    have := abs_le.1 (show |c.1| ≤ 15 / 8 by linarith)
    exact ⟨this, ⟨by linarith, by linarith⟩, h₃⟩
  · rintro ⟨h₁, ⟨a, b⟩, h₃⟩
    have := abs_le.2 h₁
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, h₃⟩
  · rintro ⟨h₁, ⟨a, b⟩, h₃⟩
    have := abs_lt.1 (show |c.1| < 15 / 8 by linarith)
    exact ⟨this, ⟨by linarith, by linarith⟩, h₃⟩
  · rintro ⟨h₁, ⟨a, b⟩, h₃⟩
    have := abs_lt.2 h₁
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, h₃⟩

/-- The gauge is multiplied by the factor of a point moved towards the middle. -/
theorem boxGauge_cone {σ : ℝ} (hσ : 0 ≤ σ) (b : ℝ × ℝ × ℝ) :
    boxGauge (boxCentre + σ • (b - boxCentre)) = σ * boxGauge b := by
  simp only [boxGauge, boxCentre, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_zero, zero_add, mul_max_of_nonneg _ _ hσ]
  rw [abs_mul, abs_mul, abs_of_nonneg hσ,
    show 2 * (1 / 2 + σ * (b.2.1 - 1 / 2)) - 1 = σ * (2 * b.2.1 - 1) by ring, abs_mul,
    abs_of_nonneg hσ]
  ring_nf

/-- The gauge on the frontier of the box. -/
theorem boxGauge_eq_one {c : ℝ × ℝ × ℝ} (hc : c ∈ bodyBox \ bodyBoxOpen) : boxGauge c = 1 :=
  ((boxGauge_iff c).1.2 hc.1).antisymm (not_lt.1 fun h => hc.2 ((boxGauge_iff c).2.1 h))

namespace ThickGraph

variable (G : ThickGraph Γ) (L : PlaquetteCurves Γ P) (H : L.LinkSpace → ℝ × ℝ × ℝ)

/-- The cone coordinates of a point of the inner body at a vertex. -/
def conePoint (f : L.Flag) (x : stdSimplex ℝ (Fin 4)) : ℝ × ℝ × ℝ :=
  boxCentre + vertexRadius x •
    (H (SimplexGluing.mk (fun i : Fin 3 => L.change i.succ) f (linkPoint x)) - boxCentre)

/-- The point of space at a point of the half of a tetrahedron at the vertex. -/
def vertexHalfPoint (f : L.Flag) (t : stdSimplex ℝ (Fin 4)) : ℝ × ℝ × ℝ :=
  G.vertexMap (Γ.vert f.1.1.1)
    (bodyPoint (bodyLevel (levelSum t)) (conePoint L H f (loweredPoint t)))

/-- The point of space at a point of the half of a tetrahedron at the edge. -/
def edgeHalfPoint (f : L.Flag) (t : stdSimplex ℝ (Fin 4)) : ℝ × ℝ × ℝ :=
  G.bandMap (Γ.edge f.1.1.1) (bandPoint (bodyLevel (levelSum t))
    (L.edgeCellPoint G.tail (G.mouthOffset L) f (t.1 0 / (t.1 0 + t.1 1))
      (planeCoords (loweredPoint t))))

/-- The point of space at a point of a tetrahedron. -/
def flagPoint (f : L.Flag) (t : stdSimplex ℝ (Fin 4)) : ℝ × ℝ × ℝ :=
  if t.1 1 ≤ t.1 0 then G.vertexHalfPoint L H f t else G.edgeHalfPoint L f t

/-- The map of the cellulated space, meant up to the sum `1 / 2` of the last two coordinates. -/
def bodyMap (y : L.cellulatedSpace) : ℝ × ℝ × ℝ :=
  G.flagPoint L H (Quot.out y).1 (Quot.out y).2

variable {G L H}

/-- Below the sum one half a point moved down is in a tetrahedron below the inner level, and at
the vertex if it was there. -/
theorem isVertexHalf_loweredPoint {t : stdSimplex ℝ (Fin 4)} (hs : levelSum t ≤ 1 / 2)
    (h : t.1 1 ≤ t.1 0) : IsVertexHalf (loweredPoint t) := by
  have h1 : levelSum t < 1 := by linarith
  exact ⟨(levelSum_loweredPoint h1).trans_le (min_le_right _ _), (loweredPoint_le_iff h1).2 h⟩

/-- The coordinates of the edge half lie in the box, on an outer face from the inner level on. -/
theorem edgeCellPoint_mem (f : L.Flag) {t : stdSimplex ℝ (Fin 4)} (hs : levelSum t ≤ 1 / 2)
    (h : t.1 0 ≤ t.1 1) :
    let c := L.edgeCellPoint G.tail (G.mouthOffset L) f (t.1 0 / (t.1 0 + t.1 1))
      (planeCoords (loweredPoint t))
    c ∈ bandBox ∧ (innerLevel ≤ levelSum t → |c.2.1| = 7 / 8 ∨ |c.2.2| = 1) ∧
      (levelSum t < innerLevel → |c.2.1| < 7 / 8 ∧ |c.2.2| < 1) := by
  intro c
  have h1 : levelSum t < 1 := by linarith
  obtain ⟨hp, hq⟩ := planeCoords_nonneg (loweredPoint t)
  have hg := PlaquetteCurves.gauge_mouthPoint (L := L)
    (fun d top => G.isRimOffset_mouthOffset L d top) f hp hq
  rw [planeCoords_add, levelSum_loweredPoint h1] at hg
  set m := L.mouthPoint (G.mouthOffset L) f (planeCoords (loweredPoint t)) with hm
  set π' := min (levelSum t) innerLevel / innerLevel with hπ
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  have hπ1 : π' ≤ 1 := (div_le_one h0).2 (min_le_right _ _)
  have hsum : 0 < t.1 0 + t.1 1 := by linarith [coordinates_add t]
  have hl₀ : 0 ≤ t.1 0 / (t.1 0 + t.1 1) := div_nonneg (t.2.1 0) hsum.le
  have hl₁ : t.1 0 / (t.1 0 + t.1 1) ≤ 1 / 2 := by rw [div_le_iff₀ hsum]; linarith
  have hc : |c.2.1| = 4 * |m.1| ∧ |c.2.2| = |m.2| ∧ c.1 ∈ Icc (0 : ℝ) 1 := by
    simp only [c, PlaquetteCurves.edgeCellPoint, ← hm]
    split_ifs
    · exact ⟨by simp [abs_mul], rfl, by constructor <;> linarith⟩
    · exact ⟨by simp [abs_mul], rfl, by constructor <;> linarith⟩
  obtain ⟨hc₁, hc₂, hc₀⟩ := hc
  obtain ⟨hX, hZ⟩ := max_le_iff.1 hg.le
  refine ⟨⟨hc₀, abs_le.1 (by rw [hc₁]; linarith), abs_le.1 (by rw [hc₂]; linarith)⟩, fun hge => ?_,
    fun hlt => ?_⟩
  · have hone : π' = 1 := by rw [hπ, min_eq_right hge, div_self h0.ne']
    rw [hone] at hg
    rcases max_choice (32 / 7 * |m.1|) |m.2| with e | e <;> rw [e] at hg
    · exact Or.inl (by rw [hc₁]; linarith)
    · exact Or.inr (by rw [hc₂]; linarith)
  · have hlt' : π' < 1 := by rw [hπ, min_eq_left hlt.le, div_lt_one h0]; exact hlt
    exact ⟨by rw [hc₁]; linarith, by rw [hc₂]; linarith⟩

/-- The two formulas agree between the halves. -/
theorem vertexHalfPoint_eq_edgeHalfPoint (hH : G.IsVertexSurface L H) (f : L.Flag)
    {t : stdSimplex ℝ (Fin 4)} (hs : levelSum t ≤ 1 / 2) (h : t.1 0 = t.1 1) :
    G.vertexHalfPoint L H f t = G.edgeHalfPoint L f t := by
  have h1 : levelSum t < 1 := by linarith
  have hx := isVertexHalf_loweredPoint hs h.ge
  have h01 : (loweredPoint t).1 0 = (loweredPoint t).1 1 := by
    rw [loweredPoint_val h1, loweredPoint_val h1, h]
    rfl
  obtain ⟨hr, hu⟩ := hx.mouth h01
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  have hπ : levelSum (loweredPoint t) / innerLevel ≤ 1 := (div_le_one h0).2 hx.levelSum_le
  have hval := hH.mouth f (linkPoint (loweredPoint t)) (by
    change _ ≤ (linkPoint (loweredPoint t)).1 0
    rw [hx.linkPoint_val, hu, Matrix.cons_val_zero]
    linarith)
  change _ = (_ + (L.mouthPoint _ f (2 * (linkPoint (loweredPoint t)).1 1,
    2 * (linkPoint (loweredPoint t)).1 2)).1, 1, (L.mouthPoint _ f
      (2 * (linkPoint (loweredPoint t)).1 1, 2 * (linkPoint (loweredPoint t)).1 2)).2) at hval
  have hp : ((2 : ℝ) * (linkPoint (loweredPoint t)).1 1,
      (2 : ℝ) * (linkPoint (loweredPoint t)).1 2) = planeCoords (loweredPoint t) := by
    rw [hx.linkPoint_val, hu]
    simp [Prod.ext_iff]
    constructor <;> ring
  rw [hp] at hval
  obtain ⟨hmem, -, -⟩ := edgeCellPoint_mem (G := G) f hs h.le
  have hsum : 0 < t.1 0 + t.1 1 := by linarith [coordinates_add t]
  have hlam : t.1 0 / (t.1 0 + t.1 1) = 1 / 2 := by
    rw [div_eq_iff hsum.ne']
    linarith
  have hh : bodyLevel (levelSum t) ∈ bodyLevels := bodyLevel_mem hs
  simp only [vertexHalfPoint, edgeHalfPoint, conePoint, hr, one_smul, add_sub_cancel, hval, hlam]
  rw [hlam] at hmem
  simp only [PlaquetteCurves.edgeCellPoint] at hmem ⊢
  split_ifs with ht
  · rw [if_pos ht] at hmem
    rw [sub_self]
    refine (Eq.trans (G.bandMap_bandPoint_tail hh hmem.2.1 hmem.2.2 _) ?_).symm
    rw [ht]
    congr 2
    ring_nf
  · rw [if_neg ht] at hmem
    have ht' : Γ.flip (G.tail (Γ.edge f.1.1.1)) = f.1.1.1 := by
      rcases (Γ.edge_eq_iff f.1.1.1 (G.tail (Γ.edge f.1.1.1))).1 (G.edge_tail _).symm with e | e
      · exact absurd e ht
      · rw [e, Γ.flip_flip]
    norm_num
    norm_num at hmem
    refine (Eq.trans (G.bandMap_bandPoint_head hh hmem.2.1 hmem.2.2 _) ?_).symm
    rw [ht']
    congr 2
    ring_nf

/-- The point of a tetrahedron is the same for a flag changed at a vanishing coordinate. -/
theorem flagPoint_change (i : Fin 4) (f : L.Flag) {t : stdSimplex ℝ (Fin 4)}
    (hs : levelSum t ≤ 1 / 2) (hi : t.1 i = 0) :
    G.flagPoint L H (L.change i f) t = G.flagPoint L H f t := by
  have h1 : levelSum t < 1 := by linarith
  have hsum := coordinates_add t
  have hδ : ∀ d top, 0 < L.mid (Γ.edge d) top →
      IsRimOffset (G.mouthOffset L) (L.mid (Γ.edge d) top) := fun d top =>
    G.isRimOffset_mouthOffset L d top
  by_cases hv : t.1 1 ≤ t.1 0
  · rw [flagPoint, flagPoint, if_pos hv, if_pos hv]
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, i = k.succ := by
      refine ⟨i.pred ?_, (Fin.succ_pred _ _).symm⟩
      rintro rfl
      linarith [t.2.1 1]
    simp only [vertexHalfPoint, conePoint, L.vert_change_succ k f]
    have hx := isVertexHalf_loweredPoint hs hv
    rcases hx.radius_mem.1.1.lt_or_eq with hr | hr
    · have hu : (linkPoint (loweredPoint t)).1 k = 0 := by
        rw [hx.linkPoint_val, hx.eq_zero_of_linkVector hr, loweredPoint_eq_zero_iff h1]
        exact hi
      rw [(SimplexGluing.mk_eq_iff (fun j : Fin 3 => L.change j.succ) f (L.change k.succ f)
        (linkPoint (loweredPoint t)) _).2
        ⟨rfl, SimplexGluing.changeSetoid_change (fun j : Fin 3 => L.change j.succ) hu f⟩]
    · simp only [← hr, zero_smul]
  · rw [flagPoint, flagPoint, if_neg hv, if_neg hv]
    simp only [edgeHalfPoint]
    fin_cases i
    · change t.1 0 = 0 at hi
      change G.bandMap (Γ.edge (L.otherEnd f).1.1.1) _ = _
      rw [PlaquetteCurves.dart_otherEnd, Γ.edge_flip_apply, hi, zero_div]
      exact congrArg (fun z => G.bandMap _ (bandPoint _ z))
        (L.edgeCellPoint_otherEnd G.tail G.edge_tail _ f _)
    · change t.1 1 = 0 at hi
      linarith [t.2.1 0]
    · change t.1 2 = 0 at hi
      have hp : (planeCoords (loweredPoint t)).1 = 0 := by
        rw [planeCoords, (loweredPoint_eq_zero_iff h1 2).2 hi, zero_div]
      obtain ⟨hp₁, hp₂⟩ := planeCoords_nonneg (loweredPoint t)
      have hm := (PlaquetteCurves.mouthPoint_eq_iff hδ (f := f) (g := L.change 2 f)
        (L.otherCell_dart f) hp₁ hp₂ hp₁ hp₂).2 ⟨rfl, Or.inr (Or.inr (Or.inl ⟨hp, rfl⟩))⟩
      change G.bandMap (Γ.edge (L.otherCell f).1.1.1) (bandPoint _
        (L.edgeCellPoint G.tail _ (L.otherCell f) _ _)) = _
      simp only [PlaquetteCurves.edgeCellPoint, L.otherCell_dart]
      rw [show L.otherCell f = L.change 2 f from rfl, ← hm]
    · change t.1 3 = 0 at hi
      have hp : (planeCoords (loweredPoint t)).2 = 0 := by
        rw [planeCoords, (loweredPoint_eq_zero_iff h1 3).2 hi, zero_div]
      obtain ⟨hp₁, hp₂⟩ := planeCoords_nonneg (loweredPoint t)
      have hm := (PlaquetteCurves.mouthPoint_eq_iff hδ (f := f) (g := L.change 3 f)
        rfl hp₁ hp₂ hp₁ hp₂).2 ⟨rfl, Or.inr (Or.inl ⟨hp, rfl⟩)⟩
      change G.bandMap (Γ.edge f.1.1.1) (bandPoint _
        (L.edgeCellPoint G.tail _ (L.change 3 f) _ _)) = _
      simp only [PlaquetteCurves.edgeCellPoint, show (L.change 3 f).1 = f.1 from rfl]
      rw [← hm]

/-- The map is given by the formula of a tetrahedron. -/
theorem bodyMap_eq (f : L.Flag) {t : stdSimplex ℝ (Fin 4)} (hs : levelSum t ≤ 1 / 2) :
    G.bodyMap L H (L.toCellulatedSpace f t) = G.flagPoint L H f t := by
  have he : L.toCellulatedSpace (Quot.out (L.toCellulatedSpace f t)).1
      (Quot.out (L.toCellulatedSpace f t)).2 = L.toCellulatedSpace f t :=
    Quot.out_eq _
  obtain ⟨ht, hc⟩ := (L.toCellulatedSpace_eq_iff _ _ _ _).1 he
  rw [bodyMap, ht]
  rw [ht] at hc
  exact SimplexGluing.changeSetoid_induction L.change (fun g => G.flagPoint L H g t)
    (fun i hi g => flagPoint_change i g hs hi) hc

/-- **The formula at the vertex.** -/
theorem bodyMap_vertex (f : L.Flag) {t : stdSimplex ℝ (Fin 4)} (hs : levelSum t ≤ 1 / 2)
    (h : t.1 1 ≤ t.1 0) :
    G.bodyMap L H (L.toCellulatedSpace f t) = G.vertexHalfPoint L H f t := by
  rw [bodyMap_eq f hs, flagPoint, if_pos h]

/-- **The formula at the edge.** -/
theorem bodyMap_edge (hH : G.IsVertexSurface L H) (f : L.Flag) {t : stdSimplex ℝ (Fin 4)}
    (hs : levelSum t ≤ 1 / 2) (h : t.1 0 ≤ t.1 1) :
    G.bodyMap L H (L.toCellulatedSpace f t) = G.edgeHalfPoint L f t := by
  rw [bodyMap_eq f hs, flagPoint]
  split_ifs with h'
  · exact vertexHalfPoint_eq_edgeHalfPoint hH f hs (le_antisymm h h')
  · rfl

/-- The surface of a vertex lies on the frontier of its box. -/
theorem surface_mem (hH : G.IsVertexSurface L H) (f : L.Flag) (u : stdSimplex ℝ (Fin 3)) :
    H (SimplexGluing.mk _ f u) ∈ bodyBox \ bodyBoxOpen :=
  (hH.image (Γ.vert f.1.1.1)).subset (mem_image_of_mem H rfl)

/-- A point of a link is in an open mouth exactly when the coordinate of the edge exceeds one
half. -/
theorem isMouth_iff (hH : G.IsVertexSurface L H) (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)
    (f : L.Flag) (u : stdSimplex ℝ (Fin 3)) :
    G.IsMouth (Γ.vert f.1.1.1) (H (SimplexGluing.mk _ f u)) ↔ 1 / 2 < u.1 0 := by
  have hsum : u.1 0 + u.1 1 + u.1 2 = 1 := by rw [← Fin.sum_univ_three]; exact u.2.2
  have hδ : ∀ d top, 0 < L.mid (Γ.edge d) top →
      IsRimOffset (G.mouthOffset L) (L.mid (Γ.edge d) top) := fun d top =>
    G.isRimOffset_mouthOffset L d top
  constructor
  · intro hm
    obtain ⟨hy, hz, d, hd, hx⟩ := hm
    have hmid : ∃ top, 0 < L.mid (Γ.edge d) top :=
      (hmid (Γ.edge d)).imp fun _ => Nat.pos_of_ne_zero
    obtain ⟨g, p, hg, hp₁, hp₂, hp, hgp⟩ := L.exists_mouthPoint_eq (G.mouthOffset L) hmid
      (X := (H (SimplexGluing.mk _ f u)).1 - legPosition Γ G.base d)
      (Z := (H (SimplexGluing.mk _ f u)).2.2) hx.le hz.le
    have hlt : p.1 + p.2 < 1 := by
      rw [← PlaquetteCurves.gauge_mouthPoint hδ g hp₁ hp₂, hgp]
      exact max_lt (by linarith) hz
    let w : stdSimplex ℝ (Fin 3) := ⟨![1 - (p.1 + p.2) / 2, p.1 / 2, p.2 / 2], fun i => by
      fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]; ring⟩
    have hw : H (SimplexGluing.mk _ g w) = H (SimplexGluing.mk _ f u) := by
      rw [hH.mouth g w (by change _ ≤ w.1 0; simp [w]; linarith), hg]
      change (_ + (L.mouthPoint _ g (2 * w.1 1, 2 * w.1 2)).1, 1,
        (L.mouthPoint _ g (2 * w.1 1, 2 * w.1 2)).2) = _
      have e : ((2 : ℝ) * w.1 1, (2 : ℝ) * w.1 2) = p := by
        ext <;> simp [w] <;> ring
      rw [e, hgp]
      ext <;> simp [hy]
    obtain ⟨rfl, -⟩ := (SimplexGluing.mk_eq_iff _ _ _ _ _).1
      (hH.injOn _ _ (by rw [L.linkVertex_mk, L.linkVertex_mk, hg, hd]) hw)
    simp [w]
    linarith
  · intro hu
    obtain ⟨hp₁, hp₂⟩ : (0 : ℝ) ≤ 2 * u.1 1 ∧ (0 : ℝ) ≤ 2 * u.1 2 :=
      ⟨by linarith [u.2.1 1], by linarith [u.2.1 2]⟩
    have hg := PlaquetteCurves.gauge_mouthPoint hδ f (p := (2 * u.1 1, 2 * u.1 2)) hp₁ hp₂
    dsimp only at hg
    obtain ⟨hX, hZ⟩ := max_le_iff.1 hg.le
    rw [hH.mouth f u hu.le]
    change G.IsMouth _ (_ + (L.mouthPoint _ f (2 * u.1 1, 2 * u.1 2)).1, 1,
      (L.mouthPoint _ f (2 * u.1 1, 2 * u.1 2)).2)
    refine ⟨rfl, ?_, f.1.1.1, rfl, ?_⟩ <;> dsimp only
    · linarith
    · rw [add_sub_cancel_left]
      linarith

/-- The cone coordinates lie in the box. -/
theorem conePoint_mem (hH : G.IsVertexSurface L H) (f : L.Flag) {x : stdSimplex ℝ (Fin 4)}
    (hx : IsVertexHalf x) :
    conePoint L H f x ∈ bodyBox ∧ (vertexRadius x < 1 → conePoint L H f x ∈ bodyBoxOpen) ∧
      boxGauge (conePoint L H f x) = vertexRadius x := by
  obtain ⟨hr₀, hr₁⟩ := hx.radius_mem.1
  have hg : boxGauge (conePoint L H f x) = vertexRadius x := by
    rw [conePoint, boxGauge_cone hr₀, boxGauge_eq_one (surface_mem hH f _), mul_one]
  exact ⟨(boxGauge_iff _).1.1 (hg.trans_le hr₁), fun h => (boxGauge_iff _).2.1 (hg.trans_lt h), hg⟩

/-- A point of a tetrahedron lands in the closed body of its level, in the open one below the
inner level and outside the open one from there on. -/
theorem flagPoint_level (hH : G.IsVertexSurface L H) (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)
    (f : L.Flag) {t : stdSimplex ℝ (Fin 4)} (hs : levelSum t ≤ 1 / 2) :
    G.flagPoint L H f t ∈ G.closedBodyAt (bodyLevel (levelSum t)) ∧
      (levelSum t < innerLevel → G.flagPoint L H f t ∈ G.bodyAt (5 / 8)) ∧
      (innerLevel ≤ levelSum t → G.flagPoint L H f t ∉ G.bodyAt (bodyLevel (levelSum t))) := by
  have hh : bodyLevel (levelSum t) ∈ bodyLevels := bodyLevel_mem hs
  have h1 : levelSum t < 1 := by linarith
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  rw [flagPoint]
  split_ifs with hv
  · have hx := isVertexHalf_loweredPoint hs hv
    obtain ⟨hmem, hopen, hg⟩ := conePoint_mem hH f hx
    refine ⟨(mem_closedBodyAt_iff hh).2 (Or.inl ⟨_, _, hmem, rfl⟩), fun hlt => ?_, fun hge => ?_⟩
    · have hl := bodyLevel_of_le hlt.le
      simp only [vertexHalfPoint, hl]
      have h58 : (5 / 8 : ℝ) ∈ bodyLevels := ⟨le_rfl, by norm_num⟩
      rcases hx.radius_mem.1.2.lt_or_eq with hr | hr
      · exact vertexMap_bodyPoint_mem_of_open h58 _ (hopen hr)
      · refine vertexMap_bodyPoint_mem h58 ?_
        rw [conePoint, hr, one_smul, add_sub_cancel, isMouth_iff hH hmid, hx.linkPoint_val]
        have hπ : levelSum (loweredPoint t) / innerLevel < 1 := by
          rw [levelSum_loweredPoint h1, min_eq_left hlt.le, div_lt_one h0]
          exact hlt
        have hB : 1 - (loweredPoint t).1 0 + (loweredPoint t).1 1 = 1 := by
          rcases max_choice (levelSum (loweredPoint t) / innerLevel)
            (1 - (loweredPoint t).1 0 + (loweredPoint t).1 1) with e | e
          · rw [vertexRadius, e] at hr; linarith
          · rwa [vertexRadius, e] at hr
        obtain ⟨-, hu⟩ := hx.mouth (by linarith)
        rw [hu, Matrix.cons_val_zero]
        linarith
    · have hπ : levelSum (loweredPoint t) / innerLevel = 1 := by
        rw [levelSum_loweredPoint h1, min_eq_right hge, div_self h0.ne']
      have hr : vertexRadius (loweredPoint t) = 1 :=
        hx.radius_mem.1.2.antisymm (hπ.symm.trans_le (le_max_left _ _))
      refine vertexMap_bodyPoint_notMem hh hmem (fun h => ?_) ?_
      · rw [← (boxGauge_iff _).2, hg, hr] at h
        exact lt_irrefl _ h
      · rw [conePoint, hr, one_smul, add_sub_cancel, isMouth_iff hH hmid, hx.linkPoint_val]
        simp only [linkVector, Matrix.cons_val_zero, hπ, hr]
        linarith [hx.linkShare_mem.2]
  · obtain ⟨hmem, hface, hin⟩ := edgeCellPoint_mem (G := G) f hs (le_of_not_ge hv)
    refine ⟨(mem_closedBodyAt_iff hh).2 (Or.inr ⟨_, _, hmem, rfl⟩), fun hlt => ?_, fun hge =>
      bandMap_bandPoint_notMem hh _ hmem (hface hge)⟩
    simp only [edgeHalfPoint, bodyLevel_of_le hlt.le]
    exact bandMap_bandPoint_mem ⟨le_rfl, by norm_num⟩ _ hmem.1 (hin hlt).1 (hin hlt).2

/-- **The map carries the sums below `r` into the open body of their level.** -/
theorem bodyMap_mem_bodyAt_iff (hH : G.IsVertexSurface L H) (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)
    {y : L.cellulatedSpace}
    (hy : L.cellLevel y ≤ 1 / 2) {r : ℝ} (hr : r ∈ Icc innerLevel (1 / 2)) :
    G.bodyMap L H y ∈ G.bodyAt (bodyLevel r) ↔ L.cellLevel y < r := by
  obtain ⟨f, t, rfl⟩ : ∃ f t, L.toCellulatedSpace f t = y := SimplexGluing.exists_mk_eq _ y
  rw [PlaquetteCurves.cellLevel_mk] at hy ⊢
  rw [bodyMap_eq f hy]
  obtain ⟨hc, hin, hout⟩ := flagPoint_level hH hmid f hy
  have hlr := bodyLevel_mem hr.2
  have hls := bodyLevel_mem hy
  constructor
  · intro hmem
    by_contra hle
    exact hout (hr.1.trans (not_lt.1 hle)) (G.bodyAt_mono (bodyLevels_subset hlr)
      (bodyLevels_subset hls) (monotone_bodyLevel (not_lt.1 hle)) hmem)
  · intro hlt
    rcases le_or_gt innerLevel (levelSum t) with h | h
    · exact G.closedBodyAt_subset_bodyAt (bodyLevels_subset hls) (bodyLevels_subset hlr)
        (bodyLevel_lt h hlt) hc
    · refine G.bodyAt_mono ⟨by norm_num, by norm_num⟩ (bodyLevels_subset hlr) hlr.1 (hin h)

/-- **The map carries the sums up to `r` into the closed body of their level.** -/
theorem bodyMap_mem_closedBodyAt_iff (hH : G.IsVertexSurface L H)
    (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)
    {y : L.cellulatedSpace}
    (hy : L.cellLevel y ≤ 1 / 2) {r : ℝ} (hr : r ∈ Icc innerLevel (1 / 2)) :
    G.bodyMap L H y ∈ G.closedBodyAt (bodyLevel r) ↔ L.cellLevel y ≤ r := by
  obtain ⟨f, t, rfl⟩ : ∃ f t, L.toCellulatedSpace f t = y := SimplexGluing.exists_mk_eq _ y
  rw [PlaquetteCurves.cellLevel_mk] at hy ⊢
  rw [bodyMap_eq f hy]
  obtain ⟨hc, -, hout⟩ := flagPoint_level hH hmid f hy
  have hlr := bodyLevel_mem hr.2
  have hls := bodyLevel_mem hy
  constructor
  · intro hmem
    by_contra hle
    exact hout (hr.1.trans (not_le.1 hle).le) (G.closedBodyAt_subset_bodyAt (bodyLevels_subset hlr)
      (bodyLevels_subset hls) (bodyLevel_lt hr.1 (not_le.1 hle)) hmem)
  · intro hle
    rcases (monotone_bodyLevel hle).lt_or_eq with h | h
    · exact G.bodyAt_subset_closedBodyAt (bodyLevels_subset hlr)
        (G.closedBodyAt_subset_bodyAt (bodyLevels_subset hls) (bodyLevels_subset hlr) h hc)
    · rwa [← h]

/-- The cone coordinates are continuous. -/
theorem continuousOn_conePoint (hH : G.IsVertexSurface L H) (f : L.Flag) :
    ContinuousOn (conePoint L H f) {x | IsVertexHalf x} := by
  have hco : ∀ i : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val (p := (· ∈ stdSimplex ℝ (Fin 4))))
  intro x hx
  rcases hx.radius_mem.1.1.lt_or_eq with hr | hr
  · have hd : vertexRadius x - levelSum x ≠ 0 := by
      have : innerLevel < 1 := by norm_num [innerLevel]
      nlinarith [hx.radius_mem.2.1]
    have hshare : ContinuousAt linkShare x :=
      (hco 1).continuousAt.div
        (continuous_vertexRadius.sub continuous_levelSum).continuousAt hd
    have hvec : ContinuousAt linkVector x := by
      refine continuousAt_pi.2 fun i => ?_
      have hrad := continuous_vertexRadius.continuousAt (x := x)
      have hone : ContinuousAt (fun x => 1 - linkShare x) x := continuousAt_const.sub hshare
      fin_cases i
      · exact continuousAt_const.sub
          ((hone.mul (continuous_levelSum.div_const _).continuousAt).div hrad hr.ne')
      · exact (hone.mul ((hco 2).div_const _).continuousAt).div hrad hr.ne'
      · exact (hone.mul ((hco 3).div_const _).continuousAt).div hrad hr.ne'
    have hlink : ContinuousWithinAt linkPoint {x | IsVertexHalf x} x := by
      rw [IsInducing.subtypeVal.continuousWithinAt_iff]
      exact hvec.continuousWithinAt.congr (fun z hz => hz.linkPoint_val) hx.linkPoint_val
    exact continuousWithinAt_const.add (continuous_vertexRadius.continuousWithinAt.smul
      ((hH.continuous.continuousAt.comp_continuousWithinAt
        ((SimplexGluing.continuous_mk _ f).continuousAt.comp_continuousWithinAt hlink)).sub
          continuousWithinAt_const))
  · have hval : conePoint L H f x = boxCentre := by simp [conePoint, ← hr]
    rw [ContinuousWithinAt, hval, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun z => vertexRadius z * 3) (Eventually.of_forall fun z =>
      norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩, -⟩ := surface_mem hH f (linkPoint z)
      rw [conePoint, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hz.radius_mem.1.1]
      refine mul_le_mul_of_nonneg_left ?_ hz.radius_mem.1.1
      simp only [Prod.norm_def, Real.norm_eq_abs, boxCentre, Prod.fst_sub, Prod.snd_sub, sub_zero]
      refine max_le (abs_le.2 ⟨by linarith, by linarith⟩)
        (max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
    · have := (continuous_vertexRadius.mul (continuous_const (y := (3 : ℝ)))).tendsto x
      simp only [Pi.mul_apply, ← hr, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds

/-- The formula of a tetrahedron is continuous. -/
theorem continuousOn_flagPoint (hH : G.IsVertexSurface L H) (f : L.Flag) :
    ContinuousOn (G.flagPoint L H f) {t | levelSum t ≤ 1 / 2} := by
  have hco : ∀ i : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val (p := (· ∈ stdSimplex ℝ (Fin 4))))
  set A : Set (stdSimplex ℝ (Fin 4)) := {t | levelSum t ≤ 1 / 2 ∧ t.1 1 ≤ t.1 0}
  set B : Set (stdSimplex ℝ (Fin 4)) := {t | levelSum t ≤ 1 / 2 ∧ t.1 0 ≤ t.1 1}
  have hA : IsClosed A :=
    (isClosed_le continuous_levelSum continuous_const).inter (isClosed_le (hco 1) (hco 0))
  have hB : IsClosed B :=
    (isClosed_le continuous_levelSum continuous_const).inter (isClosed_le (hco 0) (hco 1))
  have hlev : Continuous fun t => bodyLevel (levelSum t) :=
    continuous_bodyLevel.comp continuous_levelSum
  have hlow : ∀ {S : Set (stdSimplex ℝ (Fin 4))}, (∀ t ∈ S, levelSum t ≤ 1 / 2) →
      ContinuousOn loweredPoint S := fun hS =>
    continuousOn_loweredPoint.mono fun t ht => (hS t ht).trans_lt (by norm_num)
  have hfA : ContinuousOn (G.vertexHalfPoint L H f) A := by
    refine (continuousOn_vertexPoint (G := G) (Γ.vert f.1.1.1)).comp
      (hlev.continuousOn.prodMk ((continuousOn_conePoint hH f).comp (hlow fun t ht => ht.1)
        fun t ht => isVertexHalf_loweredPoint ht.1 ht.2)) fun t ht => ⟨bodyLevel_mem ht.1, ?_⟩
    exact (conePoint_mem hH f (isVertexHalf_loweredPoint ht.1 ht.2)).1
  have hfB : ContinuousOn (G.edgeHalfPoint L f) B := by
    refine (continuousOn_edgePoint (G := G) (Γ.edge f.1.1.1)).comp
      (hlev.continuousOn.prodMk ?_) fun t ht =>
        ⟨bodyLevel_mem ht.1, (edgeCellPoint_mem f ht.1 ht.2).1⟩
    have hlam : ContinuousOn (fun t : stdSimplex ℝ (Fin 4) => t.1 0 / (t.1 0 + t.1 1)) B :=
      (hco 0).continuousOn.div ((hco 0).add (hco 1)).continuousOn fun t ht => by
        linarith [ht.1, coordinates_add t]
    have hplane : Continuous planeCoords :=
      ((hco 2).div_const _).prodMk ((hco 3).div_const _)
    have hm : ContinuousOn (fun t =>
        L.mouthPoint (G.mouthOffset L) f (planeCoords (loweredPoint t))) B :=
      (PlaquetteCurves.continuousOn_mouthPoint (fun d top => G.isRimOffset_mouthOffset L d top)
        f).comp (hplane.comp_continuousOn (hlow fun t ht => ht.1))
          fun t _ => planeCoords_nonneg _
    by_cases hc : G.tail (Γ.edge f.1.1.1) = f.1.1.1
    · exact ((continuousOn_const.sub hlam).prodMk ((continuousOn_const.mul hm.fst).prodMk
        hm.snd)).congr fun t _ => if_pos hc
    · exact ((continuousOn_const.add hlam).prodMk ((continuousOn_const.mul hm.fst).prodMk
        hm.snd)).congr fun t _ => if_neg hc
  refine (ContinuousOn.union_of_isClosed (s := A) (t := B) ?_ ?_ hA hB).mono fun t ht =>
    (le_total (t.1 1) (t.1 0)).imp (fun h => ⟨ht, h⟩) fun h => ⟨ht, h⟩
  · exact hfA.congr fun t ht => if_pos ht.2
  · refine hfB.congr fun t ht => ?_
    rw [flagPoint]
    split_ifs with h
    · exact vertexHalfPoint_eq_edgeHalfPoint hH f ht.1 (le_antisymm ht.2 h)
    · rfl

/-- **The map is continuous up to the sum `1 / 2`.** -/
theorem continuousOn_bodyMap (hH : G.IsVertexSurface L H) :
    ContinuousOn (G.bodyMap L H) {y | L.cellLevel y ≤ 1 / 2} := by
  have := Fintype.ofFinite D
  set K : Set L.cellulatedSpace := {y | L.cellLevel y ≤ 1 / 2}
  let A : Type _ := Σ _ : L.Flag, {t : stdSimplex ℝ (Fin 4) // levelSum t ≤ 1 / 2}
  have : CompactSpace {t : stdSimplex ℝ (Fin 4) // levelSum t ≤ 1 / 2} :=
    isCompact_iff_compactSpace.1 (isClosed_le continuous_levelSum continuous_const).isCompact
  let π : A → K := fun a => ⟨L.toCellulatedSpace a.1 a.2.1, a.2.2⟩
  have hval : Continuous fun a : A => L.toCellulatedSpace a.1 a.2.1 :=
    continuous_sigma fun f => Continuous.comp (g := SimplexGluing.mk L.change f)
      (SimplexGluing.continuous_mk L.change f) continuous_subtype_val
  have hπ : Continuous π := hval.subtype_mk _
  have hsurj : Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨f, t, rfl⟩ : ∃ f t, L.toCellulatedSpace f t = y := SimplexGluing.exists_mk_eq _ y
    exact ⟨⟨f, ⟨t, hy⟩⟩, rfl⟩
  have hq : IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ hsurj
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  refine continuous_sigma fun f => ?_
  exact (continuousOn_iff_continuous_domRestrict.1 (continuousOn_flagPoint hH f)).congr
    fun t => (bodyMap_eq f t.2).symm

end ThickGraph

end Skein

end LatticeConjectures
