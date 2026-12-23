/-
States as coupons in the boxes of the vertices with straight lanes outside them.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.LaneOuter
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Band
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.SquareProfiles
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.VertexRow

/-!
# States as coupons in boxes

Outside the boxes of the vertices a state consists of one straight lane along the middle of each
band. These lanes are data outside the boxes, and with the coupons of a state drawn in the boxes
they give a graph that differs from the graph of the state only in the widths of the squares, so
is isotopic to it in the core.

## Main results

* `LatticeConjectures.Skein.ThickGraph.isBoxes_vertexBox`: the boxes of the vertices.
* `LatticeConjectures.Skein.ThickGraph.exists_laneShape`: the lanes are data outside them.
* `LatticeConjectures.Skein.ThickGraph.isLooseIsotopic_boxGraph_stateShape`: coupons in the
  boxes give the state.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open Filter RibbonGraphB.Exists
open scoped ContDiff Topology Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

namespace BoxProfile

variable (P : BoxProfile)

/-- Near the top of the cube and above it the rows of a box are not bent. -/
theorem coords_top {y h : ℝ} (hh : 8 / 9 ≤ h) :
    P.coords (1 / 2, y, h) = (P.across y, P.height h, 0) := by
  have h1 : smoothStep (1 / 3) (2 / 3) (3 * h - 2) = 1 :=
    smoothStep_of_ge (by norm_num) (by linarith)
  simp only [coords, unbend, bendWeight, h1, P.depth_half, sub_self, zero_div, sub_zero, div_one]

/-- Across the middle plane the coordinates have the derivative of the depth. -/
theorem fderiv_coords_middle (y h : ℝ) :
    fderiv ℝ P.coords (1 / 2, y, h) (1, 0, 0) = (0, 0, deriv P.depth (1 / 2)) :=
  P.fderiv_coords_depth _

end BoxProfile

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace ThickGraph

variable (G : ThickGraph Γ)

/-- Near an end of an edge its middle line runs along the leg of the vertex. -/
theorem core_near (e : E) (b : Bool) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 2) :
    G.corePoint e (endLength b y) =
        G.vertexMap (Γ.vert (G.endDart e b)) (legPosition Γ G.base (G.endDart e b), y, 0) ∧
      G.coreFraming e (endLength b y) = fderiv ℝ (G.vertexMap (Γ.vert (G.endDart e b)))
        (legPosition Γ G.base (G.endDart e b), y, 0) (0, 0, 1) := by
  have h1 : 1 + 4 * ((y - 1) / 4) = y := by ring
  have h2 : 1 + 4 * (1 - (1 - (y - 1) / 4)) = y := by ring
  cases b <;>
    simp only [endLength, endDart, corePoint, coreFraming, lanePoint, laneFraming, cond_false,
      cond_true, zero_div, sub_zero, add_zero]
  · by_cases h : (y - 1) / 4 ≤ 0
    · rw [if_pos h, if_pos h, h1]
      exact ⟨rfl, rfl⟩
    · have hf := G.band_start_frame e (u := 0) (by norm_num) (t := (y - 1) / 4)
        ⟨not_le.1 h, by linarith [hy.2]⟩
      rw [zero_div, sub_zero, h1] at hf
      rw [if_neg h, if_pos (by linarith [hy.2]), if_neg h, if_pos (by linarith [hy.2])]
      exact hf
  · by_cases h : 1 - (y - 1) / 4 < 1
    · have hf := G.band_end_frame e (u := 0) (by norm_num) (t := 1 - (y - 1) / 4)
        ⟨by linarith [hy.2], h⟩
      rw [zero_div, add_zero, h2] at hf
      rw [if_neg (by linarith [hy.2]), if_pos h, if_neg (by linarith [hy.2]), if_pos h]
      exact hf
    · rw [if_neg (by linarith [hy.2]), if_neg h, if_neg (by linarith [hy.2]), if_neg h, h2]
      exact ⟨rfl, rfl⟩

variable [Fintype V]

/-- The box of the `j`-th vertex. -/
abbrev stateBox (P : V → BoxProfile) (j : Fin (Fintype.card V)) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  (P ((Fintype.equivFin V).symm j)).vertexBox G ((Fintype.equivFin V).symm j)

/-- **The boxes of the vertices** are disjoint boxes. -/
theorem isBoxes_vertexBox (P : V → BoxProfile) : IsBoxes (G.stateBox P) where
  contDiff _ := contDiffOn_univ.1 ((P _).isPositiveMap_vertexBox G _).contDiffOn
  det_pos _ x := ((P _).isPositiveMap_vertexBox G _).det_pos x (mem_univ x)
  injOn _ := ((P _).isPositiveMap_vertexBox G _).injOn.mono (subset_univ _)
  disjoint i j h := by
    refine (G.vertexMap_disjoint ((Fintype.equivFin V).symm.injective.ne h)).mono ?_ ?_ <;>
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨_, vertexCoreDom_subset ((P _).coords_mem x), rfl⟩

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (up : E → Bool) (col : E → C) {P : V → BoxProfile}
  (hP : ∀ v, (P v).across (1 / 4) = -1 ∧ (P v).across (5 / 8) = 0 ∧ (P v).across (7 / 8) = 1)

/-- The leg at an index of the row of a vertex. -/
def rowDart (v : V) (j : Fin (ends (G.vertexRow up col v)).length) : D :=
  (G.legDarts v)[j.1]'(j.2.trans_eq ((G.length_ends_vertexRow up col v).trans rfl))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Fintype V] in
include hP in
/-- The points of the row of a vertex lie over its legs and carry their signed colours. -/
theorem rowDart_spec (hΓ : Γ.IsTrivalent) (v : V)
    (j : Fin (ends (G.vertexRow up col v)).length) :
    Γ.vert (G.rowDart up col v j) = v ∧
      (P v).across (rowY (G.vertexRow up col v) j) = legPosition Γ G.base (G.rowDart up col v j) ∧
      rowEnd (G.vertexRow up col v) j = G.legEnd up col (G.rowDart up col v j) := by
  have he : rowEnd (G.vertexRow up col v) j = G.legEnd up col (G.rowDart up col v j) := by
    rw [rowEnd, List.getElem_of_eq (G.ends_vertexRow up col v) j.2, List.getElem_map]
    rfl
  obtain ⟨hp1, hp0, hp2⟩ := G.legPosition_values hΓ v
  obtain ⟨ha, hb, hc⟩ := hP v
  refine ⟨?_, ?_, he⟩ <;> rw [rowDart] <;> rcases j with ⟨j, hj⟩ <;>
    rw [G.length_ends_vertexRow] at hj
  · rcases j with _ | _ | _ | j <;>
      first | omega | simp [legDarts, Γ.vert_rot_apply, G.vert_base]
  · rw [G.rowY_vertexRow]
    rcases j with _ | _ | _ | j <;>
      first | omega | simp only [legDarts, List.getD_cons_zero, List.getD_cons_succ,
        List.getElem_cons_zero, List.getElem_cons_succ, ha, hb, hc, hp0, hp1, hp2]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Fintype V] in
/-- Every dart is a leg of its vertex. -/
theorem exists_rowDart_eq (hΓ : Γ.IsTrivalent) (d : D) :
    ∃ j, G.rowDart up col (Γ.vert d) j = d := by
  have hmem : d ∈ G.legDarts (Γ.vert d) := by
    simp only [legDarts, List.mem_cons, List.not_mem_nil, or_false]
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := G.base (Γ.vert d)) (d := d) (G.vert_base _).symm
      with e | e | e <;> tauto
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem hmem
  exact ⟨⟨i, by rw [G.ends_vertexRow, List.length_map]; exact hi⟩, h⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Fintype V] in
include hP in
/-- The vertical line of a box over a point of the row, near the top and above it, runs along
the middle line of the edge. -/
theorem stateBox_line (hΓ : Γ.IsTrivalent) {v : V}
    (j : Fin (ends (G.vertexRow up col v)).length) {e : E} {b : Bool}
    (hd : G.rowDart up col v j = G.endDart e b) {h : ℝ} (hh : 8 / 9 ≤ h) :
    (P v).vertexBox G v (1 / 2, rowY (G.vertexRow up col v) j, h) =
        G.corePoint e (endLength b ((P v).height h)) ∧
      fderiv ℝ ((P v).vertexBox G v) (1 / 2, rowY (G.vertexRow up col v) j, h) (1, 0, 0) =
        deriv (P v).depth (1 / 2) • G.coreFraming e (endLength b ((P v).height h)) := by
  obtain ⟨hv, ha, -⟩ := G.rowDart_spec up col hP hΓ v j
  rw [hd] at hv ha
  have hm : (2 / 3 : ℝ) < h := by linarith
  have hy : (P v).height h ∈ Ioo (0 : ℝ) 2 := by
    have := strictMono_of_deriv_pos (P v).deriv_height_pos hm
    rw [(P v).height_twoThirds] at this
    exact ⟨by linarith, by linarith [((P v).height_mem h).2]⟩
  obtain ⟨h1, h2⟩ := G.core_near e b hy
  rw [hv] at h1 h2
  have hc : (P v).coords (1 / 2, rowY (G.vertexRow up col v) j, h) =
      (legPosition Γ G.base (G.endDart e b), (P v).height h, 0) := by
    rw [(P v).coords_top hh, ha]
  refine ⟨by rw [BoxProfile.vertexBox, comp_apply, hc, h1], ?_⟩
  rw [BoxProfile.vertexBox, fderiv_comp _
    (((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (vertexCoreDom_subset ((P v).coords_mem _)))).differentiableAt (by simp))
    ((P v).contDiff_coords.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    (P v).fderiv_coords_middle, hc, h2,
    show ((0, 0, deriv (P v).depth (1 / 2)) : ℝ × ℝ × ℝ) =
      deriv (P v).depth (1 / 2) • (0, 0, 1) by simp, map_smul]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Fintype V] in
include hP in
/-- The middle line of an edge goes on vertically in the box of each of its ends, through the
top. -/
theorem exists_stateEnd (hΓ : Γ.IsTrivalent) {v : V}
    (i : Fin (ends (G.vertexRow up col v)).length) {e : E} {b : Bool}
    (hd : G.rowDart up col v i = G.endDart e b) :
    ∃ (φ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧
      φ (level b) = endLength b (19 / 16) ∧ 0 < c ∧
      IsOuterEnd ((P v).vertexBox G v) (fun s => G.corePoint e (φ s))
        (fun s => c • G.coreFraming e (φ s)) b true
        (1 / 2, rowY (G.vertexRow up col v) i) (1, 0) := by
  refine ⟨fun s => endLength b ((P v).height (1 - toEnd b s)), deriv (P v).depth (1 / 2), ?_,
    fun s => ?_, by simp [toEnd, (P v).height_one], (P v).deriv_depth_pos _, ?_⟩
  · have hd : ContDiff ℝ ∞ fun s => (P v).height (1 - toEnd b s) :=
      (P v).contDiff_height.comp (contDiff_const.sub (by unfold toEnd; fun_prop))
    cases b <;> simp only [endLength, cond_false, cond_true]
    exacts [(hd.sub contDiff_const).div_const _,
      contDiff_const.sub ((hd.sub contDiff_const).div_const _)]
  · have hp := (P v).deriv_height_pos (1 - toEnd b s)
    have h : HasDerivAt (fun s => (P v).height (1 - toEnd b s))
        (deriv (P v).height (1 - toEnd b s) * -outward b) s :=
      ((P v).contDiff_height.differentiable (by simp) _).hasDerivAt.comp s
        (by simpa [toEnd] using (((hasDerivAt_id s).sub_const (level b)).const_mul
          (outward b)).const_sub 1)
    cases b <;> simp only [endLength, cond_false, cond_true]
    · rw [((h.sub_const 1).div_const 4).deriv]
      simpa [outward] using hp
    · rw [(((h.sub_const 1).div_const 4).const_sub 1).deriv]
      simpa [outward, neg_div] using hp
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 9 by norm_num)] with τ hτ
    have hl : level true - outward true * τ = 1 - τ := by simp [level, outward]
    obtain ⟨h1, h2⟩ := G.stateBox_line up col hP hΓ i hd
      (h := 1 - τ) (by linarith [show τ < 1 / 9 from hτ])
    simp only [toEnd_fromEnd, hl, h1, h2, and_self]

variable [Fintype E]

include hP in
/-- **The lanes are data outside the boxes**: one straight lane along the middle of each band,
between the boxes of its two ends. -/
theorem exists_laneShape (hΓ : Γ.IsTrivalent) :
    ∃ S₀ : Shape C,
      IsOuter (G.stateBox P) (fun _ => boundary FreeMonoidalCategory.unit)
          (fun j => boundary (G.vertexRow up col ((Fintype.equivFin V).symm j))) S₀ ∧
        shapePoints S₀ ⊆ G.core ∧
        shapeFigure S₀ = ⨆ e, curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e)
          (G.coreFraming e) (outward (up e)) (col e) := by
  obtain ⟨S₀, h1, h2, h3⟩ := G.exists_laneOuter (σ := G.stateBox P)
    (A := fun _ => boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
    (B := fun j => boundary (G.vertexRow up col ((Fintype.equivFin V).symm j)))
    id (fun _ => 0) (fun _ => by norm_num) up col (fun _ b => endLength b (19 / 16))
    (fun _ => by norm_num [endLength])
    (fun e e' he _ _ _ _ => he)
    (fun e b => by
      obtain ⟨j, hj⟩ := (Fintype.equivFin V).symm.surjective (Γ.vert (G.endDart e b))
      obtain ⟨i, hi⟩ : ∃ i, G.rowDart up col ((Fintype.equivFin V).symm j) i = G.endDart e b := by
        rw [hj]
        exact G.exists_rowDart_eq up col hΓ _
      obtain ⟨φ, c, hφ, hφ', hφl, hc, ho⟩ := G.exists_stateEnd up col hP hΓ i hi
      refine ⟨j, true, _, φ, c, ?_, hφ, hφ', hφl, hc, ho⟩
      obtain ⟨-, -, he⟩ := G.rowDart_spec up col hP hΓ _ i
      rw [hi] at he
      simp only [if_true]
      exact (mem_boundary_pts_iff _).2
        ⟨i, by rw [he]; simp [legEnd, edge_endDart, isHead_endDart]⟩)
    (fun j top a ha => by
      cases top
      · simp [boundary, Boundary.empty] at ha
      simp only [if_true] at ha
      obtain ⟨i, rfl⟩ := (mem_boundary_pts_iff _).1 ha
      set d := G.rowDart up col ((Fintype.equivFin V).symm j) i with hd
      obtain ⟨φ, c, -, -, hφl, -, ho⟩ := G.exists_stateEnd up col hP hΓ i
        (e := Γ.edge d) (b := G.isHead d) (by rw [G.endDart_isHead])
      exact ⟨Γ.edge d, G.isHead d, by simpa [hφl] using ho.apply_level⟩)
    (fun e j t ht h => by
      simp only [endLength, cond_false, cond_true] at ht ⊢
      obtain ⟨x, hx, hxe⟩ := h
      set v := (Fintype.equivFin V).symm j
      have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have he : G.corePoint e t = G.bandMap e (t, 0, 0) := by
        simp [corePoint, lanePoint, not_le.2 htI.1, htI.2]
      change G.vertexMap v ((P v).coords x) = G.corePoint e t at hxe
      have hdom := vertexCoreDom_subset ((P v).coords_mem x)
      have hy : ((P v).coords x).2.1 ≤ 19 / 16 := by
        rw [← (P v).height_one]
        exact (strictMono_of_deriv_pos (P v).deriv_height_pos).monotone hx.2.2.2
      rcases G.overlap e _ (midLine_mem_bandDom htI) v _ hdom (he ▸ hxe.symm) with
        ⟨ha, -⟩ | ⟨ha, -⟩
      · have hy' : 1 + 4 * t ∈ Ioo (0 : ℝ) 2 :=
          ⟨by linarith [htI.1], by linarith [show t < 1 / 4 from ha]⟩
        have hn := (G.core_near e false hy').1
        rw [show endLength false (1 + 4 * t) = t by simp [endLength]] at hn
        obtain ⟨-, hp⟩ := G.vertexMap_inj hdom
          (G.legLine_mem_vertexDom ⟨by linarith [hy'.1], hy'.2⟩) (hxe.trans hn)
        rw [hp] at hy
        exact Or.inl (le_antisymm (by linarith) ht.1)
      · have hy' : 1 + 4 * (1 - t) ∈ Ioo (0 : ℝ) 2 :=
          ⟨by linarith [htI.2], by linarith [show 3 / 4 < t from ha]⟩
        have hn := (G.core_near e true hy').1
        rw [show endLength true (1 + 4 * (1 - t)) = t by simp [endLength]] at hn
        obtain ⟨-, hp⟩ := G.vertexMap_inj hdom
          (G.legLine_mem_vertexDom ⟨by linarith [hy'.1], hy'.2⟩) (hxe.trans hn)
        rw [hp] at hy
        exact Or.inr (le_antisymm ht.2 (by linarith)))
  refine ⟨S₀, h1, h2, ?_⟩
  rw [h3]
  norm_num [endLength]

omit [Fintype V] in
include hP in
/-- The row profiles of the boxes are profiles of rectangles. -/
theorem isSquareProfiles_box :
    IsSquareProfiles (fun v => (P v).across) fun v y => (P v).height (1 / 3 + y / 3) where
  contDiff_fst v := (P v).contDiff_across
  contDiff_snd v := (P v).contDiff_height.comp (contDiff_const.add (contDiff_id.div_const _))
  deriv_fst_pos v x _ := (P v).deriv_across_pos x
  deriv_snd_pos v x _ := by
    have h : HasDerivAt (fun y => (P v).height (1 / 3 + y / 3))
        (deriv (P v).height (1 / 3 + x / 3) * (1 / 3)) x :=
      ((P v).contDiff_height.differentiable (by simp) _).hasDerivAt.comp x
        (((hasDerivAt_id x).div_const 3).const_add (1 / 3))
    rw [h.deriv]
    exact mul_pos ((P v).deriv_height_pos _) (by norm_num)
  fst_mem v x := (P v).across_mem x
  snd_mem v x := (P v).height_mem _
  fst_zero v := (strictMono_of_deriv_pos (P v).deriv_across_pos
    (show (0 : ℝ) < 1 / 4 by norm_num)).trans_eq (hP v).1
  fst_one v := (hP v).2.2.symm.trans_lt (strictMono_of_deriv_pos (P v).deriv_across_pos
    (show (7 / 8 : ℝ) < 1 by norm_num))
  snd_one v := by norm_num [(P v).height_twoThirds]

omit [MonoidalCategory C] [RightRigidCategory C] [Fintype V] [Fintype E] in
include hP in
/-- The image in the box of a leg of a coupon is the middle line of its edge next to the box. -/
theorem map_legFigure (hΓ : Γ.IsTrivalent) {v : V}
    (j : Fin (ends (G.vertexRow up col v)).length) :
    (curveFigureOn (Icc (0 : ℝ) 1) (leg true (rowY (G.vertexRow up col v) j))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (rowEnd (G.vertexRow up col v) j).2)
        (rowEnd (G.vertexRow up col v) j).1).map ((P v).vertexBox G v) =
      curveFigureOn
        (bif G.isHead (G.rowDart up col v j) then Icc (61 / 64) (17 / 16)
          else Icc (-(1 / 16)) (3 / 64))
        (G.corePoint (Γ.edge (G.rowDart up col v j)))
        (G.coreFraming (Γ.edge (G.rowDart up col v j)))
        (outward (up (Γ.edge (G.rowDart up col v j)))) (col (Γ.edge (G.rowDart up col v j))) := by
  obtain ⟨hv, ha, he⟩ := G.rowDart_spec up col hP hΓ v j
  set d := G.rowDart up col v j
  set y := rowY (G.vertexRow up col v) j
  set e := Γ.edge d
  set b := G.isHead d
  have hd : G.endDart e b = d := G.endDart_isHead d
  set ψ := fun s => endLength b ((P v).height (2 / 3 + s / 3)) with hψ
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, (P v).height (2 / 3 + s / 3) ∈ Icc (3 / 4 : ℝ) (19 / 16) :=
    fun s hs => by
      have hm := (strictMono_of_deriv_pos (P v).deriv_height_pos).monotone
      exact ⟨(P v).height_twoThirds ▸ hm (by linarith [hs.1]),
        (P v).height_one ▸ hm (by linarith [hs.2])⟩
  have hbox : Differentiable ℝ ((P v).vertexBox G v) :=
    (contDiffOn_univ.1 ((P v).isPositiveMap_vertexBox G v).contDiffOn).differentiable (by simp)
  rw [he, curveFigureOn_map hbox ((contDiff_leg true y).differentiable (by simp))]
  have hval : ∀ s, (P v).height (2 / 3 + s / 3) ∈ Ioo (0 : ℝ) 2 →
      (P v).vertexBox G v (leg true y s) = G.corePoint e (ψ s) ∧
      fderiv ℝ ((P v).vertexBox G v) (leg true y s) (1, 0, 0) =
        deriv (P v).depth (leg true y s).1 • G.coreFraming e (ψ s) := fun s hs => by
    obtain ⟨h1, h2⟩ := G.core_near e b hs
    rw [hd, hv] at h1 h2
    have hc : (P v).coords (leg true y s) =
        (legPosition Γ G.base d, (P v).height (2 / 3 + s / 3), 0) := by rw [(P v).coords_leg, ha]
    refine ⟨by rw [BoxProfile.vertexBox, Function.comp_apply, hc, hψ, h1], ?_⟩
    rw [BoxProfile.vertexBox, fderiv_comp _
      (((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
        (vertexCoreDom_subset ((P v).coords_mem _)))).differentiableAt (by simp))
      ((P v).contDiff_coords.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
      (P v).fderiv_coords_depth, hc, hψ, h2, show ((0, 0, deriv (P v).depth (leg true y s).1) :
        ℝ × ℝ × ℝ) = deriv (P v).depth (leg true y s).1 • (0, 0, 1) by simp, map_smul]
  refine curveFigureOn_eq_of_change (h := ψ) ?_ _ fun s hs => ?_
  · have himg : (fun s : ℝ => (P v).height (2 / 3 + s / 3)) '' Icc 0 1 =
        Icc (3 / 4) (19 / 16) := by
      have hc : Continuous fun s : ℝ => (P v).height (2 / 3 + s / 3) :=
        (P v).contDiff_height.continuous.comp (by fun_prop)
      rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one fun a _ a' _ h =>
        (strictMono_of_deriv_pos (P v).deriv_height_pos).monotone (by linarith)]
      norm_num [(P v).height_twoThirds, (P v).height_one]
    rw [hψ, ← image_image (endLength b), himg]
    ext T
    cases b <;> simp only [endLength, cond_true, cond_false, mem_image, mem_Icc]
    · refine ⟨?_, fun hT => ⟨4 * T + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rintro ⟨a, ha', rfl⟩
      constructor <;> linarith
    · refine ⟨?_, fun hT => ⟨4 * (1 - T) + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rintro ⟨a, ha', rfl⟩
      constructor <;> linarith
  obtain ⟨hlo, hhi⟩ := hy s hs
  have hs' : (P v).height (2 / 3 + s / 3) ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  refine ⟨(hval s hs').1, ⟨-outward b * (deriv (P v).height (2 / 3 + s / 3) / 3 / 4), ?_, ?_⟩,
    _, (P v).deriv_depth_pos _, (hval s hs').2⟩
  · have := (P v).deriv_height_pos (2 / 3 + s / 3)
    cases hb : b <;> cases hu : up e <;> simp [legEnd, outward, b, e, hb, hu, this] at *
  · have hev : (fun s => (P v).vertexBox G v (leg true y s)) =ᶠ[𝓝 s]
        fun s => G.corePoint e (ψ s) := by
      have hcont : Continuous fun s => (P v).height (2 / 3 + s / 3) :=
        (P v).contDiff_height.continuous.comp (by fun_prop)
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hs'.1 hs'.2)] with t ht
      exact (hval t ht).1
    rw [show (P v).vertexBox G v ∘ leg true y = fun s => (P v).vertexBox G v (leg true y s)
      from rfl, hev.deriv_eq]
    have hψd : HasDerivAt ψ (-outward b * (deriv (P v).height (2 / 3 + s / 3) / 3 / 4)) s := by
      have h0 : HasDerivAt (fun s => (P v).height (2 / 3 + s / 3))
          (deriv (P v).height (2 / 3 + s / 3) / 3) s :=
        (((P v).contDiff_height.differentiable (by simp) (2 / 3 + s / 3)).hasDerivAt.comp s
          (((hasDerivAt_id s).div_const 3).const_add (2 / 3))).congr_deriv
            (by simp [div_eq_mul_inv])
      cases hb : b
      · simpa [hψ, endLength, hb, outward] using (h0.sub_const 1).div_const 4
      · simpa [hψ, endLength, hb, outward] using ((h0.sub_const 1).div_const 4).const_sub 1
    refine (HasDerivAt.scomp (g₁ := G.corePoint e) (g₁' := deriv (G.corePoint e) (ψ s)) s
      (DifferentiableAt.hasDerivAt ?_) hψd).deriv
    refine (G.contDiffAt_lane e (u := 0) (by norm_num) ?_).1.differentiableAt (by simp)
    cases hb : b <;> simp only [hψ, hb, endLength, cond_true, cond_false] <;>
      constructor <;> linarith

variable {hΓ : Γ.IsTrivalent} (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)

omit [MonoidalCategory C] [RightRigidCategory C] [Fintype V] [Fintype E] in
/-- The strand of a state along an edge consists of the middle part of the edge and of the two
parts next to the coupons. -/
theorem curveFigure_core_eq (e : E) :
    curveFigure (fun s => G.corePoint e (edgeParam s))
      (fun s => G.coreFraming e (edgeParam s)) (outward (up e)) (col e) =
        curveFigureOn (Icc (-(1 / 16)) (3 / 64)) (G.corePoint e) (G.coreFraming e)
            (outward (up e)) (col e) ⊔
          curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e) (G.coreFraming e)
            (outward (up e)) (col e) ⊔
          curveFigureOn (Icc (61 / 64) (17 / 16)) (G.corePoint e) (G.coreFraming e)
            (outward (up e)) (col e) := by
  rw [← curveFigureOn_union, ← curveFigureOn_union, Icc_union_Icc_eq_Icc (by norm_num)
    (by norm_num), Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  refine curveFigureOn_eq_of_change ?_ _ fun s hs => ⟨rfl, ?_, 1, one_pos, (one_smul ℝ _).symm⟩
  · rw [show Icc (-(1 / 16) : ℝ) (17 / 16) = Icc (edgeParam 0) (edgeParam 1) by
      rw [edgeParam_zero_one.1, edgeParam_zero_one.2]]
    refine ContinuousOn.image_Icc_of_monotoneOn zero_le_one ?_
      strictMonoOn_edgeParam.monotoneOn
    have := contDiff_bend.continuous
    exact (by unfold edgeParam; fun_prop : Continuous edgeParam).continuousOn
  · obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_edgeParam hs
    refine ⟨δ, by cases up e <;> simp [outward, hδ], ?_⟩
    exact (((G.contDiffAt_lane e (u := 0) (by norm_num) (edgeParam_mem s)).1.differentiableAt
      (by simp)).hasDerivAt.scomp s hd).deriv

omit [Fintype V] [Fintype E] in
include hP in
/-- A coupon in the box of a vertex consists of the parts of the edges next to it and of the
rectangle of the vertex. -/
theorem map_couponFigure (hΓ : Γ.IsTrivalent) (v : V) (ψ : 𝟙_ C ⟶ obj (G.vertexRow up col v))
    {χ : 𝟙_ C ⟶ G.coupColour up col v} (hψ : ψ ≫ eqToHom (G.obj_vertexRow up col v) = χ) :
    (RibbonDiagramB.coupon FreeMonoidalCategory.unit (G.vertexRow up col v) ψ).figure.map
        ((P v).vertexBox G v) =
      (⨆ j, curveFigureOn
        (bif G.isHead (G.rowDart up col v j) then Icc (61 / 64) (17 / 16)
          else Icc (-(1 / 16)) (3 / 64))
        (G.corePoint (Γ.edge (G.rowDart up col v j)))
        (G.coreFraming (Γ.edge (G.rowDart up col v j)))
        (outward (up (Γ.edge (G.rowDart up col v j))))
        (col (Γ.edge (G.rowDart up col v j)))) ⊔
      (∅, {(unitSquare.domRestrict fun q => G.vertexMap v ((P v).across q.1,
        (P v).height (1 / 3 + q.2 / 3), 0), Arrow.mk χ)}) := by
  have harrow : Arrow.mk ((rowIso (FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool))).hom ≫ ψ ≫ (rowIso (G.vertexRow up col v)).inv) =
        Arrow.mk χ := by
    have e1 : (rowIso (G.vertexRow up col v)).inv = 𝟙 _ := by
      change (Iso.refl _ ≪≫ (Iso.refl _ ⊗ᵢ (Iso.refl _ ≪≫ (Iso.refl _ ⊗ᵢ Iso.refl _)))).inv = _
      simp
      rfl
    rw [← hψ, e1]
    refine (congrArg Arrow.mk ?_).trans (Arrow.arrow_mk_comp_eqToHom _ _).symm
    exact (Category.id_comp _).trans (Category.comp_id _)
  simp only [RibbonDiagramB.figure, Figure.map_sup]
  rw [show (⨆ z ∈ (places (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).zip
        (ends FreeMonoidalCategory.unit), legFigure (C := C) false z.1 z.2) = ⊥ by
      simp [places, RibbonDiagramB.ends], iSup_legFigure_eq true]
  simp only [Figure.map_iSup]
  rw [show Figure.map ((P v).vertexBox G v) (⊥ : Figure C) = ⊥ from
      Prod.ext (image_empty _) (image_empty _), bot_sup_eq]
  congr 1
  · exact iSup_congr fun j => G.map_legFigure up col hP hΓ j
  · refine Prod.ext (image_empty _) ?_
    simp only [Figure.map, image_singleton]
    refine congrArg (fun w => ({w} : Set _)) (Prod.ext (funext fun q => ?_) harrow)
    change G.vertexMap v ((P v).coords (square q.1)) = _
    rw [(P v).coords_square q.2.2.2]
    rfl

include hP in
/-- **Coupons in the boxes and the lanes outside them form the state with rectangles.** -/
theorem lanes_sup_coupons (ψ : ∀ v, 𝟙_ C ⟶ obj (G.vertexRow up col v))
    (hψ : ∀ v, ψ v ≫ eqToHom (G.obj_vertexRow up col v) = φ v) :
    (⨆ e, curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e) (G.coreFraming e)
        (outward (up e)) (col e)) ⊔
      ⨆ j, (RibbonDiagramB.coupon FreeMonoidalCategory.unit
        (G.vertexRow up col ((Fintype.equivFin V).symm j))
        (ψ ((Fintype.equivFin V).symm j))).figure.map (G.stateBox P j) =
      shapeFigure (G.squareShape hΓ up col φ (fun v => (P v).across)
        fun v y => (P v).height (1 / 3 + y / 3)) := by
  simp only [G.map_couponFigure up col hP hΓ _ _ (hψ _)]
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · have hfst : (shapeFigure (G.squareShape hΓ up col φ (fun v => (P v).across)
        fun v y => (P v).height (1 / 3 + y / 3))).1 = ⋃ e, (curveFigure
          (fun s => G.corePoint e (edgeParam s)) (fun s => G.coreFraming e (edgeParam s))
            (outward (up e)) (col e)).1 := by
      ext z
      simp only [shapeFigure, curveFigure, curveFigureOn, mem_iUnion, mem_ofPred_eq]
      exact (Fintype.equivFin E).symm.exists_congr fun r => Iff.rfl
    rw [hfst]
    simp only [G.curveFigure_core_eq up col, Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion,
      sup_eq_union, mem_union, mem_iUnion, mem_empty_iff_false, or_false]
    constructor
    · rintro (⟨e, h⟩ | ⟨j, i, h⟩)
      · exact ⟨e, Or.inl (Or.inr h)⟩
      · refine ⟨Γ.edge (G.rowDart up col _ i), ?_⟩
        cases hb : G.isHead (G.rowDart up col _ i) <;> simp only [hb, cond_true, cond_false] at h
        exacts [Or.inl (Or.inl h), Or.inr h]
    · have key : ∀ e b, z ∈ (curveFigureOn
          (bif b then Icc (61 / 64 : ℝ) (17 / 16) else Icc (-(1 / 16) : ℝ) (3 / 64))
          (G.corePoint e) (G.coreFraming e) (outward (up e)) (col e)).1 →
          ∃ j i, z ∈ (curveFigureOn
            (bif G.isHead (G.rowDart up col ((Fintype.equivFin V).symm j) i)
              then Icc (61 / 64 : ℝ) (17 / 16) else Icc (-(1 / 16) : ℝ) (3 / 64))
            (G.corePoint (Γ.edge (G.rowDart up col ((Fintype.equivFin V).symm j) i)))
            (G.coreFraming (Γ.edge (G.rowDart up col ((Fintype.equivFin V).symm j) i)))
            (outward (up (Γ.edge (G.rowDart up col ((Fintype.equivFin V).symm j) i))))
            (col (Γ.edge (G.rowDart up col ((Fintype.equivFin V).symm j) i)))).1 := by
        intro e b h
        obtain ⟨j, hj⟩ := (Fintype.equivFin V).symm.surjective (Γ.vert (G.endDart e b))
        refine ⟨j, ?_⟩
        rw [hj]
        obtain ⟨i, hi⟩ := G.exists_rowDart_eq up col hΓ (G.endDart e b)
        refine ⟨i, ?_⟩
        rwa [hi, edge_endDart, isHead_endDart]
      rintro ⟨e, (h | h) | h⟩
      · exact Or.inr (key e false h)
      · exact Or.inl ⟨e, h⟩
      · exact Or.inr (key e true h)
  · have hc : ∀ c, Arrow.mk ((G.stateShape hΓ up col φ).colouring.coupon c) =
        Arrow.mk (φ ((Fintype.equivFin V).symm c)) := fun c => Arrow.arrow_mk_comp_eqToHom _ _
    simp only [Prod.snd_sup, Prod.snd_iSup, curveFigureOn, shapeFigure, iSup_eq_iUnion,
      sup_eq_union, iUnion_empty, empty_union, iUnion_singleton_eq_range]
    exact congrArg range (funext fun c => Prod.ext rfl (hc c).symm)

include hP in
/-- **Coupons in boxes give the state.** The graph of coupons in the boxes of the vertices with
the lanes outside them is isotopic in the core to the graph of the state. -/
theorem isLooseIsotopic_boxGraph_stateShape {N : Set (ℝ × ℝ × ℝ)}
    (hid : IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) id N)
    (hcore : G.core ⊆ N) {S₀ : Shape C}
    (hfig : shapeFigure S₀ = ⨆ e, curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e)
      (G.coreFraming e) (outward (up e)) (col e))
    {hσ : IsBoxes (G.stateBox P)} {hσN : ∀ j, range (G.stateBox P j) ⊆ N}
    {hS : IsOuter (G.stateBox P) (fun _ => boundary FreeMonoidalCategory.unit)
      (fun j => boundary (G.vertexRow up col ((Fintype.equivFin V).symm j))) S₀}
    {hN : shapePoints S₀ ⊆ N} (ψ : ∀ v, 𝟙_ C ⟶ obj (G.vertexRow up col v))
    (hψ : ∀ v, ψ v ≫ eqToHom (G.obj_vertexRow up col v) = φ v)
    {T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)}
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (shapeFigure (G.stateShape hΓ up col φ))) :
    IsLooseIsotopic G.core
      (boxGraph hid hσ hσN hS hN fun j => RibbonDiagramB.coupon FreeMonoidalCategory.unit
        (G.vertexRow up col ((Fintype.equivFin V).symm j)) (ψ ((Fintype.equivFin V).symm j))) T :=
  G.isLooseIsotopic_squareShape hΓ up col φ (isSquareProfiles_box hP)
    isSquareProfiles_couponSquare hid hcore
    (by rw [figure_boxGraph, hfig, G.lanes_sup_coupons up col hP φ ψ hψ]) hT

end ThickGraph

end LatticeConjectures.Skein
