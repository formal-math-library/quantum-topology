/-
Pieces of lanes read in the boxes of vertices and of edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StateBoxes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.SingleLane

/-!
# Pieces of lanes in boxes

A piece of the middle line of an edge is drawn in two ways by straight vertical ribbons: over the
centre of the box of the edge, and, next to a vertex, over a point of the row of the vertex in the
upper half of its content box. Both draw the figure of the piece with the colour and the direction
of the edge.

## Main results

* `LatticeConjectures.Skein.BandProfile.column_map_bandBox`: pieces in the boxes of edges.
* `LatticeConjectures.Skein.ThickGraph.iSup_cylinder_map_contentBox`: pieces in the content boxes.
-/

open CategoryTheory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open Filter
open scoped ContDiff Topology

universe u v w

noncomputable section

namespace LatticeConjectures.Skein

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {C : Type w} [Category.{v} C] {G : ThickGraph Γ}

/-! ### In the boxes of edges -/

/-- The column of one signed colour at some heights is a straight ribbon over the centre. -/
theorem column_single_eq_curveFigureOn (a : C × Bool) (J : Set ℝ) :
    (({z ∈ (boundary (FreeMonoidalCategory.of a)).column | z.1.2.2 ∈ J}, ∅) : Figure C) =
      curveFigureOn J (fun τ => ((1 / 2 : ℝ), (1 / 2 : ℝ), τ))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward a.2) a.1 := by
  have hd : ∀ t : ℝ, deriv (fun τ : ℝ => (((1 / 2 : ℝ), (1 / 2 : ℝ), τ) : ℝ × ℝ × ℝ)) t =
      (0, 0, 1) := fun t =>
    ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨⟨b, hb, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩, hJ⟩
    obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff _).1 hb
    obtain ⟨hj1, hj2⟩ := rowY_single j
    simp only [hj1, hj2] at e1 e2 e5 e6 e7 e8
    refine ⟨z.1.2.2, hJ, x, hx, y, hy, z.2.2.1.2.2, ?_⟩
    rw [hd]
    refine Prod.ext (Prod.ext e1 (Prod.ext e2 rfl)) (Prod.ext ?_ (Prod.ext ?_ e8))
    · exact Prod.ext (by simp [e3]) (Prod.ext (by simp [e4]) (by simp [e5]))
    · exact Prod.ext (by simp [e6]) (Prod.ext (by simp [e7]) (by simp))
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    have hj : (ends (FreeMonoidalCategory.of a)).length = 1 := rfl
    obtain ⟨hj1, hj2⟩ := rowY_single (a := a) ⟨0, by omega⟩
    refine ⟨⟨_, (mem_boundary_pts_iff _).2 ⟨⟨0, by omega⟩, rfl⟩, x, hx, y, hy, ?_⟩, ht⟩
    simp only [hd]
    simp [hj1, hj2]

/-- **Pieces of lanes in the boxes of edges**: the column over the centre at some heights is the
middle line along the positions of these heights. -/
theorem BandProfile.column_map_bandBox (up : E → Bool) (col : E → C) (e : E) {P : BandProfile}
    (h0 : P.across (1 / 2) = 0) (J : Set ℝ) :
    Figure.map (P.bandBox G e)
        ({z ∈ (boundary (FreeMonoidalCategory.of (col e, up e))).column | z.1.2.2 ∈ J}, ∅) =
      curveFigureOn (P.along '' J) (G.corePoint e) (G.coreFraming e) (outward (up e)) (col e) := by
  rw [column_single_eq_curveFigureOn, curveFigureOn_map
    ((contDiffOn_univ.1 (P.isPositiveMap_bandBox G e).contDiffOn).differentiable (by simp))
    (by fun_prop)]
  have hval : ∀ h, P.bandBox G e (1 / 2, 1 / 2, h) = G.corePoint e (P.along h) ∧
      fderiv ℝ (G.bandMap e) (P.coords (1 / 2, 1 / 2, h)) (0, 0, 1) =
        G.coreFraming e (P.along h) := fun h => by
    obtain ⟨h1, h2⟩ := P.along_mem h
    rw [BandProfile.bandBox, comp_apply, P.coords_middle h0]
    simp only [ThickGraph.corePoint, ThickGraph.coreFraming, ThickGraph.lanePoint,
      ThickGraph.laneFraming, if_neg (not_le.2 h1), if_pos h2, and_self]
  refine curveFigureOn_eq_of_change rfl _ fun s _ =>
    ⟨(hval s).1, ⟨deriv P.along s, ?_, ?_⟩, deriv bandDepth (1 / 2), deriv_bandDepth_pos _, ?_⟩
  · have := P.deriv_along_pos s
    cases up e <;> simpa [outward] using this
  · rw [show P.bandBox G e ∘ (fun τ => ((1 / 2 : ℝ), (1 / 2 : ℝ), τ)) =
      G.corePoint e ∘ P.along from funext fun h => (hval h).1]
    refine HasDerivAt.deriv (HasDerivAt.scomp s (DifferentiableAt.hasDerivAt ?_)
      ((P.contDiff_along.differentiable (by simp) s).hasDerivAt))
    obtain ⟨h1, h2⟩ := P.along_mem s
    exact (G.contDiffAt_lane e (u := 0) (by norm_num)
      ⟨by linarith, by linarith⟩).1.differentiableAt (by simp)
  · rw [P.fderiv_bandBox, P.fderiv_coords, ← (hval s).2, ← map_smul]
    simp

/-! ### In the content boxes of vertices -/

namespace ThickGraph

variable (up : E → Bool) (col : E → C) {P : V → BoxProfile}
  (hP : ∀ v, (P v).across (1 / 4) = -1 ∧ (P v).across (5 / 8) = 0 ∧ (P v).across (7 / 8) = 1)
  (hP₂ : ∀ v, (P v).height 2 = 39 / 32)

include hP hP₂ in
/-- A line over a point of the row in the upper half of the content box is a piece of the middle
line of its edge. -/
theorem map_column_contentBox (hΓ : Γ.IsTrivalent) {v : V}
    (j : Fin (ends (G.vertexRow up col v)).length) :
    ((curveFigure (fun τ => ((1 / 2 : ℝ), rowY (G.vertexRow up col v) j, τ))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (rowEnd (G.vertexRow up col v) j).2)
        (rowEnd (G.vertexRow up col v) j).1).map (squeeze true)).map ((P v).contentBox G v) =
      curveFigureOn
        (bif G.isHead (G.rowDart up col v j) then Icc (121 / 128) (61 / 64)
          else Icc (3 / 64) (7 / 128))
        (G.corePoint (Γ.edge (G.rowDart up col v j)))
        (G.coreFraming (Γ.edge (G.rowDart up col v j)))
        (outward (up (Γ.edge (G.rowDart up col v j)))) (col (Γ.edge (G.rowDart up col v j))) := by
  obtain ⟨-, -, he⟩ := G.rowDart_spec up col hP hΓ v j
  set d := G.rowDart up col v j
  set y := rowY (G.vertexRow up col v) j
  set e := Γ.edge d
  set b := G.isHead d
  have hd : G.rowDart up col v j = G.endDart e b := (G.endDart_isHead d).symm
  have hline := fun h (hh : (8 / 9 : ℝ) ≤ h) => G.stateBox_line up col hP hΓ j hd hh
  have hcd := (P v).contDiff_height.differentiable (by simp)
  have hgam : Differentiable ℝ fun τ : ℝ => (((1 / 2 : ℝ), y, τ) : ℝ × ℝ × ℝ) := by fun_prop
  have hsq : ∀ τ : ℝ, heightMap (fun w => 2 * w) (squeeze true ((1 / 2 : ℝ), y, τ)) =
      (1 / 2, y, 1 + τ) := fun τ => by
    simp [heightMap, squeeze, level]
    ring
  have hbox : Differentiable ℝ ((P v).contentBox G v) :=
    (contDiffOn_univ.1 ((P v).isPositiveMap_contentBox G v).contDiffOn).differentiable (by simp)
  have hsqd : Differentiable ℝ (squeeze true) := fun p =>
    (hasFDerivAt_squeeze true p).differentiableAt
  have hframe : ∀ p, fderiv ℝ ((P v).contentBox G v) p (1, 0, 0) =
      fderiv ℝ ((P v).vertexBox G v) (heightMap (fun w => 2 * w) p) (1, 0, 0) := fun p => by
    have hc : DifferentiableAt ℝ (fun w : ℝ => 2 * w) p.2.2 := by fun_prop
    rw [BoxProfile.contentBox, fderiv_comp p
      ((contDiffOn_univ.1 ((P v).isPositiveMap_vertexBox G v).contDiffOn).differentiable
        (by simp) _) (hasFDerivAt_heightMap hc).differentiableAt,
      ContinuousLinearMap.comp_apply, fderiv_heightMap hc]
    simp [heightLin]
  rw [he, curveFigure, curveFigureOn_map_squeeze _ hgam, curveFigureOn_map hbox
    (hsqd.comp hgam)]
  refine curveFigureOn_eq_of_change (h := fun s => endLength b ((P v).height (1 + s))) ?_ _
    fun s hs => ?_
  · have himg : (fun s : ℝ => (P v).height (1 + s)) '' Icc 0 1 = Icc (19 / 16) (39 / 32) := by
      have hc : Continuous fun s : ℝ => (P v).height (1 + s) :=
        (P v).contDiff_height.continuous.comp (by fun_prop)
      rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one fun a _ a' _ h =>
        (strictMono_of_deriv_pos (P v).deriv_height_pos).monotone (by linarith)]
      norm_num [(P v).height_one, hP₂ v]
    rw [← image_image (endLength b), himg]
    ext T
    cases b <;> simp only [endLength, cond_true, cond_false, mem_image, mem_Icc]
    · refine ⟨?_, fun hT => ⟨4 * T + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rintro ⟨a, ha', rfl⟩
      constructor <;> linarith
    · refine ⟨?_, fun hT => ⟨4 * (1 - T) + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rintro ⟨a, ha', rfl⟩
      constructor <;> linarith
  have hpt : ∀ t : ℝ, -(1 / 9) ≤ t →
      (P v).contentBox G v (squeeze true (1 / 2, y, t)) =
        G.corePoint e (endLength b ((P v).height (1 + t))) := fun t ht => by
    rw [BoxProfile.contentBox, comp_apply, hsq]
    exact (hline _ (by linarith)).1
  refine ⟨hpt s (by linarith [hs.1]),
    ⟨-outward b * (deriv (P v).height (1 + s) / 4), ?_, ?_⟩, _, (P v).deriv_depth_pos (1 / 2), ?_⟩
  · have := (P v).deriv_height_pos (1 + s)
    cases hb : b <;> cases hu : up e <;> simp [legEnd, outward, b, e, d, hb, hu, this] at *
  · have hev : (fun t => (P v).contentBox G v (squeeze true (1 / 2, y, t))) =ᶠ[𝓝 s]
        fun t => G.corePoint e (endLength b ((P v).height (1 + t))) :=
      eventually_of_mem (Ioi_mem_nhds (show -(1 / 9) < s by linarith [hs.1]))
        fun t ht => hpt t (le_of_lt ht)
    rw [show ((P v).contentBox G v ∘ squeeze true ∘ fun τ => ((1 / 2 : ℝ), y, τ)) =
      fun t => (P v).contentBox G v (squeeze true (1 / 2, y, t)) from rfl, hev.deriv_eq]
    have h0 : HasDerivAt (fun s => (P v).height (1 + s)) (deriv (P v).height (1 + s)) s :=
      (((hcd (1 + s)).hasDerivAt).comp s ((hasDerivAt_id s).const_add 1)).congr_deriv (mul_one _)
    have hψd : HasDerivAt (fun s => endLength b ((P v).height (1 + s)))
        (-outward b * (deriv (P v).height (1 + s) / 4)) s := by
      cases hb : b
      · simpa [endLength, outward] using (h0.sub_const 1).div_const 4
      · simpa [endLength, outward] using ((h0.sub_const 1).div_const 4).const_sub 1
    refine (HasDerivAt.scomp (g₁ := G.corePoint e) s (DifferentiableAt.hasDerivAt ?_) hψd).deriv
    refine (G.contDiffAt_lane e (u := 0) (by norm_num) ?_).1.differentiableAt (by simp)
    obtain ⟨-, h2⟩ := (P v).height_mem (1 + s)
    have h1 := (strictMono_of_deriv_pos (P v).deriv_height_pos).monotone
      (show 1 ≤ 1 + s by linarith [hs.1])
    rw [(P v).height_one] at h1
    cases b <;> simp only [endLength, cond_true, cond_false] <;> constructor <;> linarith
  · simp only [comp_apply, zero_div]
    rw [hframe, hsq, (hline _ (by linarith [hs.1])).2]

include hP hP₂ in
/-- **Pieces of lanes in the content boxes**: the upper halves of the content boxes hold the two
end pieces of every lane. -/
theorem iSup_cylinder_map_contentBox (hΓ : Γ.IsTrivalent) :
    (⨆ v, (((boundary (G.vertexRow up col v)).cylinder).map (squeeze true)).map
        ((P v).contentBox G v)) =
      ⨆ e, curveFigureOn (Icc (3 / 64) (7 / 128) ∪ Icc (121 / 128) (61 / 64)) (G.corePoint e)
        (G.coreFraming e) (outward (up e)) (col e) := by
  have hrow : ∀ v, (((boundary (G.vertexRow up col v)).cylinder).map (squeeze true)).map
      ((P v).contentBox G v) = ⨆ j, curveFigureOn
        (bif G.isHead (G.rowDart up col v j) then Icc (121 / 128 : ℝ) (61 / 64)
          else Icc (3 / 64 : ℝ) (7 / 128))
        (G.corePoint (Γ.edge (G.rowDart up col v j)))
        (G.coreFraming (Γ.edge (G.rowDart up col v j)))
        (outward (up (Γ.edge (G.rowDart up col v j))))
        (col (Γ.edge (G.rowDart up col v j))) := fun v => by
    have hp : (boundary (G.vertexRow up col v)).pts = range fun j =>
        (((1 / 2 : ℝ), rowY (G.vertexRow up col v) j), ((1 : ℝ), (0 : ℝ)),
          (rowEnd (G.vertexRow up col v) j).1, (rowEnd (G.vertexRow up col v) j).2) :=
      Set.ext fun a => (mem_boundary_pts_iff _).trans (exists_congr fun _ => eq_comm)
    rw [Boundary.cylinder_eq_iSup_curveFigure, hp, iSup_range, Figure.map_iSup, Figure.map_iSup]
    exact iSup_congr fun j => G.map_column_contentBox up col hP hP₂ hΓ j
  simp only [hrow, curveFigureOn_union]
  refine le_antisymm (iSup_le fun v => iSup_le fun j => ?_)
    (iSup_le fun e => sup_le ?_ ?_)
  · refine le_iSup_of_le (Γ.edge (G.rowDart up col v j)) ?_
    cases G.isHead (G.rowDart up col v j)
    exacts [le_sup_left, le_sup_right]
  all_goals
    first
    | (obtain ⟨j, hj⟩ := G.exists_rowDart_eq up col hΓ (G.endDart e false)
       refine le_iSup_of_le _ (le_iSup_of_le j ?_)
       rw [hj, edge_endDart, isHead_endDart]
       exact le_rfl)
    | (obtain ⟨j, hj⟩ := G.exists_rowDart_eq up col hΓ (G.endDart e true)
       refine le_iSup_of_le _ (le_iSup_of_le j ?_)
       rw [hj, edge_endDart, isHead_endDart]
       exact le_rfl)

end ThickGraph

end LatticeConjectures.Skein
