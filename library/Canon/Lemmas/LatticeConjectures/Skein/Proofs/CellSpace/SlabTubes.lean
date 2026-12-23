import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.BodyChart
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.Slabs
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.VertexStrips
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarLines

/-!
# The angles of the collars in the cellulated space

A vertex surface that follows the visits on the strips carries the points near a two-cell, between
the inner level and one half, onto the lines of the collar of its curve: the share of the edge
gives the time and the signed share of the three-cell the offset. Conversely every line is met.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_isCollarLine_bodyMap`: points near two-cells are on
  lines of collars.
* `LatticeConjectures.Skein.ThickGraph.exists_bodyMap_eq_collarTube`: every line is met.
* `LatticeConjectures.Skein.ThickGraph.exists_isSlabAngle`: the angles of slabs.
-/

open CombinatorialMapB Function Set Real
open RibbonGraphB (outward outward_not)
open scoped unitInterval

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The level of a point of a shell is the share given for it. -/
theorem levelSum_shellPoint (s a q : I) : levelSum (shellPoint s a q) = s :=
  shellPoint_sum s a q

/-- A point moved down to the inner level keeps the share of the edge and that of the
three-cell. -/
theorem loweredPoint_shellPoint (a q : I) {s : I} (hs : innerLevel ≤ (s : ℝ))
    (hs' : (s : ℝ) < 1) : loweredPoint (shellPoint s a q) = shellPoint innerShare a q := by
  have hl : levelSum (shellPoint s a q) = s := levelSum_shellPoint s a q
  have h0 : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
  have h1 : (1 : ℝ) - s ≠ 0 := (sub_pos.2 hs').ne'
  have h2 : (s : ℝ) ≠ 0 := (h0.trans_le hs).ne'
  refine Subtype.ext (funext fun i => ?_)
  rw [loweredPoint_val (hl.trans_lt hs'), hl, lowerFactor, min_eq_right hs, max_eq_left hs]
  fin_cases i <;> simp [shellPoint, innerShare] <;> field_simp

/-- At the inner level the plane holds the shares of two-cell and three-cell. -/
theorem planeCoords_shellPoint (a q : I) :
    planeCoords (shellPoint innerShare a q) = (1 - (q : ℝ), (q : ℝ)) := by
  have h0 : innerLevel ≠ 0 := by norm_num [innerLevel]
  simp [planeCoords, shellPoint, innerShare, h0]

/-- At the inner level the half at the vertex has radius one and the share of the edge in the
link. -/
theorem vertex_shellPoint {a : I} (q : I) (ha : (a : ℝ) ≤ 1 / 2) :
    IsVertexHalf (shellPoint innerShare a q) ∧ vertexRadius (shellPoint innerShare a q) = 1 ∧
      linkVector (shellPoint innerShare a q) =
        ![(a : ℝ), (1 - a) * (1 - q), (1 - a) * q] := by
  set x := shellPoint innerShare a q
  have hi : innerLevel < 1 := by norm_num [innerLevel]
  have h0 : innerLevel ≠ 0 := by norm_num [innerLevel]
  have hl : levelSum x = innerLevel := levelSum_shellPoint innerShare a q
  have hx0 : x.1 0 = (1 - innerLevel) * (1 - a) := rfl
  have hx1 : x.1 1 = (1 - innerLevel) * a := rfl
  have hle : x.1 1 ≤ x.1 0 := by rw [hx0, hx1]; nlinarith
  have hr : vertexRadius x = 1 := by
    rw [vertexRadius, hl, div_self h0]
    exact max_eq_left (by linarith)
  refine ⟨⟨hl.le, hle⟩, hr, ?_⟩
  have hshare : linkShare x = a := by
    rw [linkShare, hr, hl, hx1, mul_div_cancel_left₀ _ (sub_pos.2 hi).ne']
  simp only [linkVector, hshare, hr, hl, div_self h0, planeCoords_shellPoint, div_one,
    x, mul_one, sub_sub_cancel]

/-- An offset is a share of the three-cell, signed by the side. -/
theorem exists_share_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ q : I, (q : ℝ) < 1 / 2 ∧ outward (decide (0 ≤ t)) * (2 * (q : ℝ)) = t := by
  refine ⟨⟨|t| / 2, by positivity, by linarith [abs_lt.2 ht]⟩, by
    linarith [abs_lt.2 ht], ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero, outward]
  rcases le_or_gt 0 t with h | h
  · simp [h, abs_of_nonneg h]
  · simp [h.not_ge, abs_of_neg h]

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P}

/-- The chords along a curve, counted from one of its points. -/
theorem loopPoint_add_nat (p : P) (k : ℤ) :
    ∀ m : ℕ, ThickGraph.loopPoint L p (k + m) = L.next^[m] (ThickGraph.loopPoint L p k)
  | 0 => by simp
  | m + 1 => by
    rw [iterate_succ_apply', ← loopPoint_add_nat p k m, ← ThickGraph.loopPoint_add_one]
    push_cast
    ring_nf

/-- Every chord of a curve is in a visit that starts along it. -/
theorem exists_visit_loopPoint (p : P) (k : ℤ) :
    ∃ x : {x : Γ.SidePoint L.mid L.corner // x.2.1 = false},
      EntersAt L.chord joinPoint L.start p x.1 ∧
        ∃ m ≤ visitCorners L x.1, L.next^[m] x.1 = ThickGraph.loopPoint L p k := by
  suffices ∀ n : ℕ, ∃ x : {x : Γ.SidePoint L.mid L.corner // x.2.1 = false},
      EntersAt L.chord joinPoint L.start p x.1 ∧
        ∃ m ≤ visitCorners L x.1, L.next^[m] x.1 = L.next^[n] (L.start p) from this _
  intro n
  induction n with
  | zero => exact ⟨⟨_, L.start_mid p⟩, ⟨0, rfl⟩, 0, Nat.zero_le _, rfl⟩
  | succ n ih =>
    rcases Bool.eq_false_or_eq_true (L.next^[n + 1] (L.start p)).2.1 with hc | hc
    · obtain ⟨x, hx, m, hm, e⟩ := ih
      have e' : L.next^[m + 1] x.1 = L.next^[n + 1] (L.start p) := by
        rw [iterate_succ_apply', e, ← iterate_succ_apply' L.next]
      refine ⟨x, hx, m + 1, hm.lt_of_ne (fun h => ?_), e'⟩
      have hend := visitCorners_spec x.2
      rw [← h, e', hc] at hend
      exact Bool.false_ne_true hend.symm
    · exact ⟨⟨_, hc⟩, ⟨n + 1, rfl⟩, 0, Nat.zero_le _, rfl⟩

/-- Both sides of a two-cell occur at each point. -/
theorem exists_flag_cellSide (x : {x : Γ.SidePoint L.mid L.corner // x.2.1 = false}) (b : Bool) :
    ∃ f : L.Flag, f.1 = x ∧ L.cellSide f = b := by
  rcases Bool.eq_or_eq_not b (L.cellSide (x, true)) with e | e
  · exact ⟨(x, true), rfl, e.symm⟩
  · refine ⟨(x, false), rfl, ?_⟩
    rw [e, ← (PlaquetteCurves.cell_otherSide _).2]
    rfl

namespace ThickGraph

variable {G : ThickGraph Γ}

/-- The offset of a strip by the side of its flag. -/
theorem stripOffset_eq (f : L.Flag) (q : ℝ) :
    stripOffset L f q = outward (L.flagSide f) * (2 * q) :=
  rfl

/-- A part of a visit that begins along a curve is on the lines of its collar. -/
theorem isCollarLine_visit_along (p : P) {x : Γ.SidePoint L.mid L.corner}
    (hx : x.2.1 = false) (he : EntersAt L.chord joinPoint L.start p x) {θ t : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * visitCorners L x + 1)) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    G.IsCollarLine L p t fun h => G.vertexMap (Γ.vert x.1) (bodyPoint h (G.visitPath L x θ t)) := by
  obtain ⟨j, hj⟩ := exists_loopPoint_eq he
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, loopPoint L p k = x := ⟨_, hj⟩
  rcases visitPath_cases (G := G) hθ t with ⟨m, hm, a, ha, -, e⟩ |
    ⟨m, hm, w, hw, -, -, -, e⟩
  · have hc := chord_visit_corner hm
    have hk := loopPoint_add_nat (L := L) p k m
    rw [← hk] at hc e
    obtain ⟨θ', h'⟩ := isCollarLine_roll (G := G) p (k + m) hc ha ht
    refine ⟨θ', fun h hh => ?_⟩
    rw [← h' h hh]
    simp only [e, L.chord_vert, hk, vert_iterate_next _ m hm.le]
  · have hk := loopPoint_add_nat (L := L) p k m
    rw [← hk] at e
    obtain ⟨θ', h'⟩ := isCollarLine_chord (G := G) p (k + m) hw ht
    refine ⟨θ', fun h hh => ?_⟩
    rw [← h' h hh]
    simp only [e, bodyPoint_boxChord _ (level_mem hh) hw (Ioo_subset_Icc_self ht), chordPiece, hk,
      vert_iterate_next _ m hm]

/-- A part of a visit is on the lines of the collar of its curve, the offset seen along it. -/
theorem isCollarLine_visit (f : L.Flag) {θ : ℝ} {q : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * visitCorners L f.1.1 + 1)) (hq : q ∈ Ico (0 : ℝ) (1 / 2)) :
    G.IsCollarLine L (L.cellOf f) (outward (L.cellSide f) * (2 * q)) fun h =>
      G.vertexMap (Γ.vert f.1.1.1) (bodyPoint h (G.visitPath L f.1.1 θ (stripOffset L f q))) := by
  have ht : ∀ b, outward b * (2 * q) ∈ Ioo (-1 : ℝ) 1 := fun b => by
    refine abs_lt.1 ?_
    rw [abs_outward_mul b (by linarith [hq.1])]
    linarith [hq.2]
  rw [stripOffset_eq]
  by_cases ha : L.IsAlong f
  · rw [PlaquetteCurves.cellSide_of_along ha]
    exact isCollarLine_visit_along _ f.1.2 ha hθ (ht _)
  · rw [PlaquetteCurves.cellSide_of_against ha, outward_not, neg_mul]
    obtain ⟨hx, -⟩ := change_one_eq f
    set k := visitCorners L f.1.1
    set y := L.chord (L.next^[k] f.1.1) with hy
    have hlen : visitCorners L y = k := visitCorners_reverse f.1.2
    have hv : Γ.vert y.1 = Γ.vert f.1.1.1 := by
      rw [hy, L.chord_vert, vert_iterate_next _ k le_rfl]
    have henters : EntersAt L.chord joinPoint L.start (L.cellOf f) y := by
      obtain ⟨hp, hside⟩ := PlaquetteCurves.cell_otherEdge f
      rcases PlaquetteCurves.cellOf_spec (L.otherEdge f) with h | h
      · rw [hp, show (L.otherEdge f).1.1 = y from hx] at h
        exact h
      · exfalso
        have e : L.chord (L.otherEdge f).1.1 = L.next^[k] f.1.1 := by
          rw [show (L.otherEdge f).1.1 = y from hx, hy, L.chord_chord]
        rw [hp, e] at h
        exact ha ((PlaquetteCurves.entersAt_iterate_next_iff _ _ k).1 h)
    have hθ' : 2 * (k : ℝ) + 1 - θ ∈ Icc (0 : ℝ) (2 * visitCorners L y + 1) := by
      rw [hlen]
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have h := isCollarLine_visit_along (G := G) (L.cellOf f) (chord_visit_mid f.1.2) henters hθ'
      (t := -(outward (L.flagSide f) * (2 * q)))
      (by
        have := ht (!L.flagSide f)
        rwa [outward_not, neg_mul] at this)
    rw [visitPath_reverse (G := G) f.1.2 hθ, hv] at h
    exact h

/-- The mouth of a flag on a strip is at the place of its point moved by the offset. -/
theorem mouthPoint_strip (f : L.Flag) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (1 / 2)) :
    L.mouthPoint (G.mouthOffset L) f (1 - q, q) =
      (G.placeAt L f.1.1 (-stripOffset L f q) - legPosition Γ G.base f.1.1.1,
        sheetSign f.1.1) := by
  set u : Fin 3 → ℝ := ![1 / 2, (1 - q) / 2, q / 2] with hu
  have humem : u ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => ?_, by simp [u, Fin.sum_univ_three]; ring⟩
    fin_cases i <;> simp [u] <;> linarith [hq.1, hq.2]
  have h := mouthPlace_eq_stripPlace (G := G) f humem rfl (by simp [u]; linarith [hq.2])
  simp only [mouthPlace, stripPlace, u, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  rw [show ((2 : ℝ) * ((1 - q) / 2), (2 : ℝ) * (q / 2)) = (1 - q, q) by
      ext <;> simp <;> ring,
    show q / 2 / ((1 - q) / 2 + q / 2) = q by field_simp; ring,
    show (1 - 2 * (1 / 2 : ℝ)) * ((visitCorners L f.1.1 : ℝ) + 1 / 2) = 0 by ring,
    visitPath_zero] at h
  simp only [Prod.mk.injEq] at h
  refine Prod.ext ?_ h.2.2
  simp only [placeAt]
  linarith [h.1]

/-- The half at the edge is on the straight part of the line. -/
theorem isCollarLine_edge (f : L.Flag) {lam q : ℝ} (hl : lam ∈ Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Ico (0 : ℝ) (1 / 2)) :
    G.IsCollarLine L (L.cellOf f) (outward (L.cellSide f) * (2 * q)) fun h =>
      G.bandMap (Γ.edge f.1.1.1) (bandPoint h
        (L.edgeCellPoint G.tail (G.mouthOffset L) f lam (1 - q, q))) := by
  let := Fintype.ofFinite D
  have ht : ∀ b, outward b * (2 * q) ∈ Ioo (-1 : ℝ) 1 := fun b => by
    refine abs_lt.1 ?_
    rw [abs_outward_mul b (by linarith [hq.1])]
    linarith [hq.2]
  set x := f.1.1 with hx
  obtain ⟨hjd, hjc, hjs⟩ := joinPoint_mid f.1.2
  have hcell : L.edgeCellPoint G.tail (G.mouthOffset L) f lam (1 - q, q) =
      (if G.tail (Γ.edge x.1) = x.1 then 1 / 2 - lam else 1 / 2 + lam,
        (if G.tail (Γ.edge x.1) = x.1 then -4 else 4) *
          (G.placeAt L x (-stripOffset L f q) - legPosition Γ G.base x.1), sheetSign x) := by
    simp only [PlaquetteCurves.edgeCellPoint, mouthPoint_strip (G := G) f ⟨hq.1, hq.2.le⟩, hx]
    split_ifs <;> rfl
  by_cases ha : L.IsAlong f
  · obtain ⟨j, hj⟩ := exists_loopPoint_eq ha
    obtain ⟨k, hk⟩ : ∃ k : ℤ, loopPoint L (L.cellOf f) k = x := ⟨_, hj⟩
    have hy : L.chord (loopPoint L (L.cellOf f) (k - 1)) = joinPoint x := by
      rw [← hk, ← joinPoint_joinPoint (L.chord (loopPoint L (L.cellOf f) (k - 1))),
        joinPoint_chord_loopPoint, sub_add_cancel]
    have h := isCollarLine_band (G := G) (L.cellOf f) (k - 1) (by rw [hy]; exact hjc)
      (τ := 1 / 2 + lam) ⟨by linarith [hl.1], by linarith [hl.2]⟩ (ht (L.cellSide f))
    rw [hy] at h
    have hedge : Γ.edge (joinPoint x).1 = Γ.edge x.1 := by rw [hjd, Γ.edge_flip_apply]
    have hsign : sheetSign (joinPoint x) = sheetSign x := by
      rw [hx]; simp only [sheetSign, hjs]
    have hp := G.pointAcross_joinPoint_mid f.1.2
    rw [hedge] at h
    obtain ⟨θ, hθ⟩ := h
    refine ⟨θ, fun h hh => ?_⟩
    rw [← hθ h hh]
    dsimp only
    refine congrArg _ (congrArg _ ?_)
    rw [hcell, PlaquetteCurves.cellSide_of_along ha, bandLinePoint, stripOffset_eq, hedge, hjd,
      hsign]
    have hne := Γ.flip_ne x.1
    rcases (Γ.edge_eq_iff x.1 (G.tail (Γ.edge x.1))).1 (G.edge_tail _).symm with e | e
    · rw [if_pos e, if_pos e, if_neg (by rw [e]; exact hne.symm),
        if_neg (by rw [e]; exact hne.symm)]
      refine Prod.ext (by simp only; ring) (Prod.ext ?_ rfl)
      simp only [placeAt, hsign]
      linear_combination -4 * hp
    · rw [if_neg (by rw [e]; exact hne), if_neg (by rw [e]; exact hne), if_pos e, if_pos e]
      refine Prod.ext (by simp only) (Prod.ext ?_ rfl)
      simp only [placeAt, hsign]
      linear_combination 4 * hp
  · have he : EntersAt L.chord joinPoint L.start (L.cellOf f) (L.chord x) :=
      (PlaquetteCurves.cellOf_spec f).resolve_left ha
    obtain ⟨j, hj⟩ := exists_loopPoint_eq he
    obtain ⟨k, hk⟩ : ∃ k : ℤ, loopPoint L (L.cellOf f) k = L.chord x := ⟨_, hj⟩
    have hy : L.chord (loopPoint L (L.cellOf f) k) = x := by rw [hk, L.chord_chord]
    have h := isCollarLine_band (G := G) (L.cellOf f) k (by rw [hy]; exact f.1.2)
      (τ := 1 / 2 - lam) ⟨by linarith [hl.2], by linarith [hl.1]⟩ (ht (L.cellSide f))
    rw [hy] at h
    obtain ⟨θ, hθ⟩ := h
    refine ⟨θ, fun h hh => ?_⟩
    rw [← hθ h hh]
    dsimp only
    refine congrArg _ (congrArg _ ?_)
    rw [hcell, PlaquetteCurves.cellSide_of_against ha, bandLinePoint, stripOffset_eq, outward_not,
      neg_mul]
    split_ifs <;> (refine Prod.ext ?_ rfl; simp only)
    all_goals ring

variable {H : L.LinkSpace → ℝ × ℝ × ℝ}
  (hstrip : EqOn H (G.linkPlace L) (SimplexGluing.mouthStrips fun i : Fin 3 => L.change i.succ))

include hstrip

/-- Near a two-cell the half at the vertex goes to the visit. -/
theorem bodyMap_shell_vertex (f : L.Flag) {s a q : I} (hs : innerLevel ≤ (s : ℝ))
    (hs' : (s : ℝ) ≤ 1 / 2) (ha : (a : ℝ) ≤ 1 / 2) (hq : (q : ℝ) ≤ 1 / 2) :
    G.bodyMap L H (L.shellMap f s a q) = G.vertexMap (Γ.vert f.1.1.1) (bodyPoint (bodyLevel s)
      (G.visitPath L f.1.1 ((1 - 2 * (a : ℝ)) * ((visitCorners L f.1.1 : ℝ) + 1 / 2))
        (stripOffset L f q))) := by
  obtain ⟨hhalf, hr, hlink⟩ := vertex_shellPoint q ha
  obtain ⟨h₀, h₁, -, -⟩ := shellPoint_val s a q
  have hle : (shellPoint s a q).1 1 ≤ (shellPoint s a q).1 0 := by
    rw [h₀, h₁]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 s.2.2)
  rw [PlaquetteCurves.shellMap, bodyMap_vertex f (by rw [levelSum_shellPoint]; exact hs') hle,
    vertexHalfPoint, conePoint, levelSum_shellPoint, loweredPoint_shellPoint a q hs (by linarith),
    hr, one_smul, add_sub_cancel]
  set u := linkPoint (shellPoint innerShare a q) with hu
  have hval : u.1 = ![(a : ℝ), (1 - a) * (1 - q), (1 - a) * q] := by
    rw [hu, hhalf.linkPoint_val, hlink]
  have h21 : u.1 2 ≤ u.1 1 := by
    rw [hval]
    simp only [Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hu0 : u.1 0 ≤ 1 / 2 := by rw [hval]; exact ha
  have hmem : SimplexGluing.mk (fun i : Fin 3 => L.change i.succ) f u ∈
      SimplexGluing.mouthStrips fun i : Fin 3 => L.change i.succ := Or.inr h21
  rw [hstrip hmem, linkPlace_strip f u hu0 h21, stripPlace]
  simp only [hval, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [show (1 - (a : ℝ)) * (1 - q) + (1 - a) * q = 1 - a by ring,
    mul_div_cancel_left₀ _ (by linarith : (1 : ℝ) - a ≠ 0)]

variable (hH : G.IsVertexSurface L H)

include hH

omit hstrip in
/-- Near a two-cell the half at the edge goes to the band. -/
theorem bodyMap_shell_edge (f : L.Flag) {s a q : I} (hs : innerLevel ≤ (s : ℝ))
    (hs' : (s : ℝ) ≤ 1 / 2) (ha : 1 / 2 ≤ (a : ℝ)) :
    G.bodyMap L H (L.shellMap f s a q) = G.bandMap (Γ.edge f.1.1.1) (bandPoint (bodyLevel s)
      (L.edgeCellPoint G.tail (G.mouthOffset L) f (1 - (a : ℝ)) (1 - (q : ℝ), (q : ℝ)))) := by
  obtain ⟨h₀, h₁, -, -⟩ := shellPoint_val s a q
  have hle : (shellPoint s a q).1 0 ≤ (shellPoint s a q).1 1 := by
    rw [h₀, h₁]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 s.2.2)
  rw [PlaquetteCurves.shellMap, bodyMap_edge hH f (by rw [levelSum_shellPoint]; exact hs') hle,
    edgeHalfPoint, levelSum_shellPoint, loweredPoint_shellPoint a q hs (by linarith),
    planeCoords_shellPoint, h₀, h₁]
  rw [show (1 - (s : ℝ)) * (1 - a) / ((1 - s) * (1 - a) + (1 - s) * a) = 1 - a by
    rw [← mul_add, sub_add_cancel, mul_one, mul_div_cancel_left₀ _ (by linarith)]]

/-- **Points near a two-cell are on the lines of its collar.** -/
theorem exists_isCollarLine_bodyMap (f : L.Flag) (a : I) {q : I} (hq : (q : ℝ) < 1 / 2) :
    ∃ θ, ∀ s : I, innerLevel ≤ (s : ℝ) → (s : ℝ) ≤ 1 / 2 →
      G.bodyMap L H (L.shellMap f s a q) =
        G.collarTube L (L.cellOf f) (θ, bodyLevel s, outward (L.cellSide f) * (2 * (q : ℝ))) := by
  have hlev : ∀ s : I, (s : ℝ) ≤ 1 / 2 → bodyLevel s ∈ bodyLevels := fun s h => bodyLevel_mem h
  rcases le_total (a : ℝ) (1 / 2) with ha | ha
  · obtain ⟨θ, hθ⟩ := isCollarLine_visit (G := G) f
      (θ := (1 - 2 * (a : ℝ)) * ((visitCorners L f.1.1 : ℝ) + 1 / 2))
      ⟨mul_nonneg (by linarith) (by positivity), by
        nlinarith [a.2.1, (Nat.cast_nonneg _ : (0 : ℝ) ≤ visitCorners L f.1.1)]⟩ ⟨q.2.1, hq⟩
    exact ⟨θ, fun s hs hs' =>
      (bodyMap_shell_vertex hstrip f hs hs' ha hq.le).trans (hθ _ (hlev s hs'))⟩
  · obtain ⟨θ, hθ⟩ := isCollarLine_edge (G := G) f (lam := 1 - (a : ℝ))
      ⟨by linarith [a.2.2], by linarith⟩ ⟨q.2.1, hq⟩
    exact ⟨θ, fun s hs hs' => (bodyMap_shell_edge hH f hs hs' ha).trans (hθ _ (hlev s hs'))⟩

omit hH in
/-- A part of a visit along a curve is met at the inner level, from one of its two ends. -/
theorem exists_bodyMap_eq_visit (p : P) {x : {x : Γ.SidePoint L.mid L.corner // x.2.1 = false}}
    (he : EntersAt L.chord joinPoint L.start p x.1) {θ t : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * visitCorners L x.1 + 1)) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ (f : L.Flag) (a q : I), L.cellOf f = p ∧ (q : ℝ) < 1 / 2 ∧
      outward (L.cellSide f) * (2 * (q : ℝ)) = t ∧
      G.bodyMap L H (L.shellMap f innerShare a q) =
        G.vertexMap (Γ.vert x.1.1) (bodyPoint (5 / 8) (G.visitPath L x.1 θ t)) := by
  have hi : innerLevel ≤ 1 / 2 := by norm_num [innerLevel]
  have hlevel : bodyLevel (innerShare : ℝ) = 5 / 8 := bodyLevel_of_le le_rfl
  obtain ⟨f, hf, hside⟩ := exists_flag_cellSide x (decide (0 ≤ t))
  obtain ⟨q, hq2, hval⟩ := exists_share_eq ht
  rw [← hside] at hval
  obtain ⟨hp, halong⟩ : L.cellOf f = p ∧ L.IsAlong f :=
    PlaquetteCurves.isAlong_of_entersAt (hf ▸ he)
  set k : ℝ := (visitCorners L x.1 : ℝ) + 1 / 2 with hk
  have hk0 : 0 < k := by positivity
  rcases le_total θ k with hθk | hθk
  · obtain ⟨a, ha⟩ : ∃ a : I, (a : ℝ) = (1 - θ / k) / 2 := by
      refine ⟨⟨(1 - θ / k) / 2, ?_, ?_⟩, rfl⟩
      · linarith [(div_le_one hk0).2 hθk]
      · linarith [div_nonneg hθ.1 hk0.le]
    refine ⟨f, a, q, hp, hq2, hval, ?_⟩
    rw [bodyMap_shell_vertex hstrip f le_rfl hi
      (by rw [ha]; linarith [div_nonneg hθ.1 hk0.le]) hq2.le, hlevel, stripOffset_eq,
      ← PlaquetteCurves.cellSide_of_along halong, hval, hf, ← hk, ha,
      show (1 - 2 * ((1 - θ / k) / 2)) * k = θ by field_simp; ring]
  · obtain ⟨hx, -⟩ := change_one_eq f
    obtain ⟨hp', hs'⟩ := PlaquetteCurves.cell_otherEdge f
    have hlen : visitCorners L (L.otherEdge f).1.1 = visitCorners L x.1 := by
      rw [show (L.otherEdge f).1.1 = _ from hx, visitCorners_reverse f.1.2, hf]
    have hagainst : ¬L.IsAlong (L.otherEdge f) := by
      refine (PlaquetteCurves.not_isAlong_of_entersAt (f := L.otherEdge f) (p := p) ?_).2
      rw [show (L.otherEdge f).1.1 = _ from hx, L.chord_chord,
        PlaquetteCurves.entersAt_iterate_next_iff, hf]
      exact he
    have hoff : stripOffset L (L.otherEdge f) q = -t := by
      rw [stripOffset_eq, ← hval, ← hs', PlaquetteCurves.cellSide_of_against hagainst, outward_not]
      ring
    set θ' := 2 * (visitCorners L x.1 : ℝ) + 1 - θ with hθ'
    have hθ'k : θ' / k ≤ 1 := (div_le_one hk0).2 (by linarith)
    have hθ'0 : 0 ≤ θ' / k := div_nonneg (by linarith [hθ.2]) hk0.le
    obtain ⟨a, ha⟩ : ∃ a : I, (a : ℝ) = (1 - θ' / k) / 2 :=
      ⟨⟨(1 - θ' / k) / 2, by linarith, by linarith⟩, rfl⟩
    refine ⟨L.otherEdge f, a, q, hp'.trans hp, hq2, by rw [hs']; exact hval, ?_⟩
    rw [bodyMap_shell_vertex hstrip _ le_rfl hi (by rw [ha]; linarith) hq2.le, hlevel, hoff,
      hlen, ← hk, ha, show (1 - 2 * ((1 - θ' / k) / 2)) * k = θ' by field_simp; ring,
      show (L.otherEdge f).1.1 = L.chord (L.next^[visitCorners L x.1] x.1) from hf ▸ hx,
      hθ', visitPath_reverse (G := G) x.2 hθ, L.chord_vert, vert_iterate_next _ _ le_rfl]

omit hstrip in
/-- A line of the straight part of a collar is met at the inner level, from one of its two ends. -/
theorem exists_bodyMap_eq_bandLine (p : P) (k : ℤ)
    (hc : (L.chord (loopPoint L p k)).2.1 = false) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ (f : L.Flag) (a q : I), L.cellOf f = p ∧ (q : ℝ) < 1 / 2 ∧
      outward (L.cellSide f) * (2 * (q : ℝ)) = t ∧
      G.bodyMap L H (L.shellMap f innerShare a q) = G.bandMap (Γ.edge (L.chord (loopPoint L p k)).1)
        (bandPoint (5 / 8) (G.bandLinePoint L (L.chord (loopPoint L p k)) τ t)) := by
  let := Fintype.ofFinite D
  set y := L.chord (loopPoint L p k) with hy
  have hen : EntersAt L.chord joinPoint L.start p (loopPoint L p k) := entersAt_loopPoint p k
  obtain ⟨q, hq2, hval'⟩ := exists_share_eq ht
  have hval : ∀ f : L.Flag, L.cellSide f = decide (0 ≤ t) →
      outward (L.cellSide f) * (2 * (q : ℝ)) = t := fun f hside => hside ▸ hval'
  have hlevel : bodyLevel (innerShare : ℝ) = 5 / 8 := bodyLevel_of_le le_rfl
  have hi : innerLevel ≤ 1 / 2 := by norm_num [innerLevel]
  obtain ⟨hjd, hjc, hjs⟩ := joinPoint_mid hc
  rcases le_total τ (1 / 2) with hτ' | hτ'
  · obtain ⟨f, hf, hside⟩ := exists_flag_cellSide ⟨y, hc⟩ (decide (0 ≤ t))
    have hf' : f.1.1 = y := congrArg Subtype.val hf
    obtain ⟨hp, hag⟩ : L.cellOf f = p ∧ ¬L.IsAlong f :=
      PlaquetteCurves.not_isAlong_of_entersAt (by rw [hf', hy, L.chord_chord]; exact hen)
    obtain ⟨a, ha⟩ : ∃ a : I, (a : ℝ) = 1 / 2 + τ :=
      ⟨⟨1 / 2 + τ, by linarith [hτ.1], by linarith⟩, rfl⟩
    refine ⟨f, a, q, hp, hq2, hval f hside, ?_⟩
    rw [bodyMap_shell_edge hH f le_rfl hi (by rw [ha]; linarith [hτ.1]), hlevel, hf']
    refine congrArg _ (congrArg _ ?_)
    simp only [PlaquetteCurves.edgeCellPoint, mouthPoint_strip (G := G) f ⟨q.2.1, hq2.le⟩, hf',
      bandLinePoint, ha]
    rw [show stripOffset L f q = -t by
      rw [stripOffset_eq, ← hval f hside, PlaquetteCurves.cellSide_of_against hag, outward_not]
      ring, neg_neg]
    split_ifs <;> refine Prod.ext ?_ rfl <;> simp only <;> ring
  · obtain ⟨f, hf, hside⟩ := exists_flag_cellSide ⟨joinPoint y, hjc⟩ (decide (0 ≤ t))
    have hf' : f.1.1 = joinPoint y := congrArg Subtype.val hf
    obtain ⟨hp, hal⟩ : L.cellOf f = p ∧ L.IsAlong f := by
      refine PlaquetteCurves.isAlong_of_entersAt ?_
      rw [hf', hy, joinPoint_chord_loopPoint]
      exact entersAt_loopPoint p (k + 1)
    obtain ⟨a, ha⟩ : ∃ a : I, (a : ℝ) = 3 / 2 - τ :=
      ⟨⟨3 / 2 - τ, by linarith [hτ.2], by linarith⟩, rfl⟩
    refine ⟨f, a, q, hp, hq2, hval f hside, ?_⟩
    have hedge : Γ.edge f.1.1.1 = Γ.edge y.1 := by rw [hf', hjd, Γ.edge_flip_apply]
    rw [bodyMap_shell_edge hH f le_rfl hi (by rw [ha]; linarith [hτ.2]), hlevel, hedge]
    refine congrArg _ (congrArg _ ?_)
    simp only [PlaquetteCurves.edgeCellPoint, mouthPoint_strip (G := G) f ⟨q.2.1, hq2.le⟩,
      bandLinePoint, ha, hedge]
    rw [show stripOffset L f q = t by
      rw [stripOffset_eq, ← PlaquetteCurves.cellSide_of_along hal, hval f hside]]
    have hs2 : f.1.1.2.2.1 = y.2.2.1 :=
      (congrArg (fun z : Γ.SidePoint _ _ => z.2.2.1) hf').trans hjs
    have hsign : sheetSign f.1.1 = sheetSign y := by simp only [sheetSign, hs2]
    have hd : f.1.1.1 = Γ.flip y.1 := by rw [hf', hjd]
    have hp' := G.pointAcross_joinPoint_mid hc
    rw [← hf'] at hp'
    have hne := Γ.flip_ne y.1
    simp only [placeAt, hsign, hd]
    rcases (Γ.edge_eq_iff y.1 (G.tail (Γ.edge y.1))).1 (G.edge_tail _).symm with e' | e'
    · rw [if_neg (by rw [e']; exact hne.symm), if_pos e', if_pos e']
      refine Prod.ext (by simp only; ring) (Prod.ext ?_ rfl)
      simp only
      linear_combination 4 * hp'
    · rw [if_pos e', if_neg (by rw [e']; exact hne), if_neg (by rw [e']; exact hne)]
      refine Prod.ext (by simp only; ring) (Prod.ext ?_ rfl)
      simp only
      linear_combination -4 * hp'

/-- **Every line of a collar is met at the inner level.** -/
theorem exists_bodyMap_eq_collarTube (p : P) (θ : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ (f : L.Flag) (a q : I), L.cellOf f = p ∧ (q : ℝ) < 1 / 2 ∧
      outward (L.cellSide f) * (2 * (q : ℝ)) = t ∧
      G.bodyMap L H (L.shellMap f innerShare a q) = G.collarTube L p (θ, 5 / 8, t) := by
  let := Fintype.ofFinite D
  have h58 : (5 / 8 : ℝ) ∈ bodyLevels := ⟨le_rfl, by norm_num⟩
  have h5 : (0 : ℝ) < √5 := sqrt_pos.2 (by norm_num)
  rcases collarLine_cases (G := G) (L := L) p θ ht with
    ⟨k, w, hw, e⟩ | ⟨k, hc, a, ha, e⟩ | ⟨k, hc, τ, hτ, e⟩
  · obtain ⟨x, hx, m, hm, hxm⟩ := exists_visit_loopPoint (L := L) p k
    have hw₀ : -1 ≤ w / √5 := by rw [le_div_iff₀ h5]; linarith [hw.1]
    have hw₁ : w / √5 ≤ 1 := (div_le_one h5).2 hw.2
    have hm' : (m : ℝ) ≤ visitCorners L x.1 := Nat.cast_le.2 hm
    obtain ⟨f, a, q, h₁, h₂, h₃, h₄⟩ := exists_bodyMap_eq_visit hstrip p hx
      (θ := 2 * m + (w / √5 + 1) / 2)
      ⟨by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], by linarith⟩ ht
    refine ⟨f, a, q, h₁, h₂, h₃, h₄.trans ?_⟩
    rw [e _ h58, chordPiece, ← hxm, vert_iterate_next _ m hm,
      ← bodyPoint_boxChord _ (level_mem h58) hw (Ioo_subset_Icc_self ht),
      visitPath_eq_visitSegment (i := 2 * m) (by omega)
        (by push_cast; constructor <;> linarith), visitSegment, if_pos (even_two_mul m),
      Nat.mul_div_cancel_left m two_pos]
    congr 4
    push_cast
    field_simp
    ring
  · obtain ⟨x, hx, m, hm, hxm⟩ := exists_visit_loopPoint (L := L) p k
    have hlt : m < visitCorners L x.1 := hm.lt_of_ne fun h => by
      have h' := chord_visit_mid x.2
      rw [← h, hxm, hc] at h'
      exact Bool.false_ne_true h'.symm
    have hm' : (m : ℝ) + 1 ≤ visitCorners L x.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
    obtain ⟨f, b, q, h₁, h₂, h₃, h₄⟩ := exists_bodyMap_eq_visit hstrip p hx
      (θ := 2 * m + 1 + (a + 1) / 2)
      ⟨by linarith [ha.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)], by linarith [ha.2]⟩ ht
    refine ⟨f, b, q, h₁, h₂, h₃, h₄.trans ?_⟩
    rw [e _ h58, L.chord_vert, ← hxm, vert_iterate_next _ m hm,
      visitPath_eq_visitSegment (i := 2 * m + 1) (by omega)
        (by push_cast; constructor <;> linarith [ha.1, ha.2]), visitSegment, if_neg (by simp),
      show (2 * m + 1) / 2 = m by omega]
    congr 4
    push_cast
    ring
  · obtain ⟨f, a, q, h₁, h₂, h₃, h₄⟩ := exists_bodyMap_eq_bandLine hH p k hc hτ ht
    exact ⟨f, a, q, h₁, h₂, h₃, h₄.trans (e _ h58).symm⟩

/-- **The angles of the slabs**, for a chart that undoes the map onto the bodies. -/
theorem exists_isSlabAngle {j : ℝ × ℝ × ℝ → L.cellulatedSpace}
    (hleft : ∀ y, L.cellLevel y < 1 / 2 → j (G.bodyMap L H y) = y) :
    ∃ ang, G.IsSlabAngle L j ang := by
  choose time htime using fun (f : L.Flag) (a : I) (q : {q : I // (q : ℝ) < 1 / 2}) =>
    exists_isCollarLine_bodyMap hstrip hH f a (q := q.1) q.2
  classical
  set ang : L.Flag → I → I → ℝ := fun f a q =>
    if h : (q : ℝ) < 1 / 2 then time f a ⟨q, h⟩ / (loopPeriod L (L.cellOf f) / (2 * π)) else 0
    with hang
  have hlevel : ∀ {f : L.Flag} {s a q : I}, (s : ℝ) < 1 / 2 →
      L.cellLevel (L.shellMap f s a q) < 1 / 2 := fun {f s a q} hs => by
      rw [PlaquetteCurves.shellMap, L.cellLevel_mk, levelSum_shellPoint]
      exact hs
  refine ⟨ang, fun f a q hq s hs hs' => ?_, fun p φ w hw => ?_⟩
  · have hk : 0 < loopPeriod L (L.cellOf f) / (2 * π) :=
      div_pos (loopPeriod_pos _) (by positivity)
    have hρ : 0 < shellRadius (s : ℝ) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [← hleft (L.shellMap f s a q) (hlevel hs'), htime f a ⟨q, hq⟩ s hs hs'.le,
      slabTube_polar _ hρ, bodyLevel_eq_shellRadius hs hs'.le]
    simp only [ang, dif_pos hq, mul_div_cancel₀ _ hk.ne', shellHeight]
    rw [show 2 * (3 * (outward (L.cellSide f) * (q : ℝ))) / 3 =
      outward (L.cellSide f) * (2 * (q : ℝ)) by ring]
  · obtain ⟨f, a, q, hp, hq, hval, hpoint⟩ := exists_bodyMap_eq_collarTube hstrip hH p
      (loopPeriod L p / (2 * π) * φ) (t := 2 * w / 3)
      ⟨by linarith [hw.1], by linarith [hw.2]⟩
    refine ⟨(f, innerShare, a, q), ⟨hp, le_rfl, hq⟩, rfl, ?_, ?_⟩
    · simp only [shellHeight]
      linarith
    · have hi : (innerShare : ℝ) < 1 / 2 := by norm_num [innerShare, innerLevel]
      have hpol := slabTube_polar (G := G) (L := L) p (ρ := 1) one_pos φ w
      rw [one_mul, one_mul, show (3 : ℝ) / 4 - 1 / 8 = 5 / 8 by norm_num] at hpol
      rw [hpol, ← hpoint, hleft _ (hlevel hi)]

end ThickGraph

end LatticeConjectures.Skein
