/-
The unknot of the cut knot moved beside the knot.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RectangleObstacle
import Canon.Lemmas.Khovanov.Mutation.TurnedMap
import Canon.Lemmas.FurtherProofs.HaydenSundberg.CloseRounding
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FusionRun
import Canon.Lemmas.FurtherProofs.HaydenSundberg.StackedTwist

/-!
# The unknot beside the knot

After the band of the fused knot is cut, the first two rings go round the unknot alone.  It runs
near their common axis, so turns pass from one ring to the other, and turns at the other rings do
nothing.  The twisted unknot stays in a column that the knot avoids, so it can be lifted out and put
beside the knot.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isotopicB_beside`
-/

noncomputable section

open Set Metric Function Knot Knot.PolygonChain PolyLink
open FarFloer.HaydenSundberg (IsRoundedWithin IsotopicWithin)
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Edges and boxes with integer corners -/

/-- The coordinates of a point. -/
def pointCoord (p : Point) : Fin 3 → ℤ := ![p.1, p.2.1, p.2.2]

theorem point_apply (p : Point) (k : Fin 3) : point 1 p k = pointCoord p k := by
  fin_cases k <;> simp [pointCoord]

/-- The points of an edge and those close to its first end. -/
def nearEdge (e : Point × Point) : Set E3 :=
  segment ℝ (point 1 e.1) (point 1 e.2) ∪ closedBall (point 1 e.1) (1 / 2)

/-- The box with the opposite corners `a` and `b`. -/
def latticeBox (a b : Point) : Set E3 :=
  {x | ∀ k, x k ∈ Icc (pointCoord a k : ℝ) (pointCoord b k)}

/-- The ends of the edge lie inside the box. -/
abbrev LiesInside (a b : Point) (e : Point × Point) : Prop :=
  ∀ k, (pointCoord a k < pointCoord e.1 k ∧ pointCoord a k < pointCoord e.2 k) ∧
    pointCoord e.1 k < pointCoord b k ∧ pointCoord e.2 k < pointCoord b k

/-- The ends of the edge lie beyond a face of the box. -/
abbrev LiesBeyond (a b : Point) (e : Point × Point) : Prop :=
  ∃ k, (pointCoord e.1 k < pointCoord a k ∧ pointCoord e.2 k < pointCoord a k) ∨
    pointCoord b k < pointCoord e.1 k ∧ pointCoord b k < pointCoord e.2 k

variable {e : Point × Point} {x : E3} {a b a' b' : Point} {k : Fin 3} {m : ℤ}

/-- An upper bound for the ends is one for the points near the edge. -/
theorem lt_of_mem_nearEdge (hx : x ∈ nearEdge e) (h : pointCoord e.1 k < m)
    (h' : pointCoord e.2 k < m) : x k < m := by
  have h1 : (pointCoord e.1 k : ℝ) + 1 ≤ m := by exact_mod_cast h
  have h2 : (pointCoord e.2 k : ℝ) + 1 ≤ m := by exact_mod_cast h'
  rcases hx with ⟨u, v, hu, hv, huv, rfl⟩ | hx
  · obtain rfl : v = 1 - u := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_apply]
    nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hv]
  · have := (abs_le.1 ((PiLp.norm_apply_le _ k).trans (mem_closedBall_iff_norm.1 hx))).2
    rw [PiLp.sub_apply, point_apply] at this
    linarith

/-- A lower bound for the ends is one for the points near the edge. -/
theorem gt_of_mem_nearEdge (hx : x ∈ nearEdge e) (h : m < pointCoord e.1 k)
    (h' : m < pointCoord e.2 k) : m < x k := by
  have h1 : (m : ℝ) + 1 ≤ pointCoord e.1 k := by exact_mod_cast h
  have h2 : (m : ℝ) + 1 ≤ pointCoord e.2 k := by exact_mod_cast h'
  rcases hx with ⟨u, v, hu, hv, huv, rfl⟩ | hx
  · obtain rfl : v = 1 - u := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_apply]
    nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hv]
  · have := (abs_le.1 ((PiLp.norm_apply_le _ k).trans (mem_closedBall_iff_norm.1 hx))).1
    rw [PiLp.sub_apply, point_apply] at this
    linarith

theorem LiesInside.mem (h : LiesInside a b e) (hx : x ∈ nearEdge e) : x ∈ latticeBox a b := fun k =>
  ⟨(gt_of_mem_nearEdge hx (h k).1.1 (h k).1.2).le, (lt_of_mem_nearEdge hx (h k).2.1 (h k).2.2).le⟩

theorem LiesBeyond.notMem (h : LiesBeyond a b e) (hx : x ∈ nearEdge e) : x ∉ latticeBox a b :=
  fun hb => by
    obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · exact (hb k).1.not_gt (lt_of_mem_nearEdge hx h1 h2)
    · exact (hb k).2.not_gt (gt_of_mem_nearEdge hx h1 h2)

/-- Boxes separated by a coordinate are disjoint. -/
theorem disjoint_latticeBox (k : Fin 3) (h : pointCoord b k < pointCoord a' k) :
    Disjoint (latticeBox a b) (latticeBox a' b') :=
  disjoint_left.2 fun _ hx hx' => ((hx' k).1.trans (hx k).2).not_gt (Int.cast_lt.2 h)

/-- A box in another one. -/
theorem latticeBox_subset
    (h : ∀ k, pointCoord a' k ≤ pointCoord a k ∧ pointCoord b k ≤ pointCoord b' k) :
    latticeBox a b ⊆ latticeBox a' b' := fun _ hx k =>
  Icc_subset_Icc (Int.cast_le.2 (h k).1) (Int.cast_le.2 (h k).2) (hx k)

/-! ### The rings -/

/-- The cylinders over the rings lie in boxes. -/
theorem ringSite_mem_latticeBox (i : Fin 4) {h : ℤ} {p : ℂ × ℝ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc 0 (h : ℝ)) : ringSite i p ∈ latticeBox
      ((ringCentre i).1 - ringRadius i, (ringCentre i).2.1 - ringRadius i, (ringCentre i).2.2)
      ((ringCentre i).1 + ringRadius i, (ringCentre i).2.1 + ringRadius i,
        (ringCentre i).2.2 + h) := by
  have h1 := abs_le.1 (p.1.abs_re_le_norm.trans (mem_closedBall_zero_iff.1 hp.1))
  have h2 := abs_le.1 (p.1.abs_im_le_norm.trans (mem_closedBall_zero_iff.1 hp.1))
  have hr : ∀ i, 0 < ringRadius i := by decide
  have hr : (0 : ℝ) < ringRadius i := Int.cast_pos.2 (hr i)
  intro k
  fin_cases k
  · suffices -ringRadius i ≤ ringRadius i * p.1.re ∧ ringRadius i * p.1.re ≤ ringRadius i by
      simpa [ringSite, flatSite, pointCoord, sub_eq_add_neg]
    constructor <;> nlinarith
  · suffices -ringRadius i ≤ ringRadius i * p.1.im ∧ ringRadius i * p.1.im ≤ ringRadius i by
      simpa [ringSite, flatSite, pointCoord, sub_eq_add_neg]
    constructor <;> nlinarith
  · simpa [ringSite, flatSite, pointCoord] using hp.2

/-- The cylinder of the first ring lies in a box. -/
theorem ringSite_zero_mem {p : ℂ × ℝ} (hp : p ∈ twistCylinder) :
    ringSite 0 p ∈ latticeBox (-32, -32, 3) (32, 32, 4) :=
  ringSite_mem_latticeBox 0 (h := 1) (by simpa [twistCylinder] using hp)

/-- The cylinders of the last two rings lie in boxes. -/
theorem ringSite_mem_or {i : Fin 4} (hi : i ≠ 0) (hi' : i ≠ 1) {p : ℂ × ℝ}
    (hp : p ∈ twistCylinder) :
    i = 2 ∧ ringSite i p ∈ latticeBox (38, 10, 3) (62, 34, 4) ∨
      i = 3 ∧ ringSite i p ∈ latticeBox (-9, 15, 1) (-1, 23, 2) := by
  have h := ringSite_mem_latticeBox i (h := 1) (p := p) (by simpa [twistCylinder] using hp)
  fin_cases i
  exacts [absurd rfl hi, absurd rfl hi', .inl ⟨rfl, h⟩, .inr ⟨rfl, h⟩]

/-- Turns at the first ring move points in its box only. -/
theorem twist_eq_or_mem_latticeBox (m : ℤ) (x : E3) : twist ringSite ![m, 0, 0, 0] x = x ∨
    x ∈ latticeBox (-32, -32, 3) (32, 32, 4) ∧
      twist ringSite ![m, 0, 0, 0] x ∈ latticeBox (-32, -32, 3) (32, 32, 4) := by
  rcases exists_mem_twistCylinder_or ringSite x with ⟨i, p, hp, rfl⟩ | h
  · rw [isTwistSites_ringSite.twist_apply _ i hp]
    induction i using Fin.cases with
    | zero =>
      exact .inr ⟨ringSite_zero_mem hp,
        ringSite_zero_mem ((discTwist_mem_twistCylinder_iff _).2 hp)⟩
    | succ i =>
      have h : ![m, 0, 0, 0] i.succ = 0 := by fin_cases i <;> rfl
      rw [h, discTwist_zero]
      exact .inl rfl
  · exact .inl (twist_of_notMem _ h)

/-! ### The knot and the unknot in position -/

/-- The edges of the knot run round a column, and one of them is in the axis of the third ring. -/
theorem liesBeyond_knot : ∀ e ∈ edgesOf (splitPolygons.getD 0 []),
    LiesInside (-41, -43, -1) (79, 55, 9) e ∧ LiesBeyond (-33, -39, -1) (49, 39, 9) e ∧
      (LiesBeyond (38, 10, 3) (62, 34, 4) e ∨ e = ((50, 22, 0), (50, 22, 8))) := by
  decide +kernel

/-- The edges of the unknot lie in the column, and the first two rings go round two of them. -/
theorem liesInside_unknot : ∀ e ∈ edgesOf (splitPolygons.getD 1 []),
    LiesInside (-3, -39, -1) (47, 3, 9) e ∧
      (LiesBeyond (-32, -32, 3) (32, 32, 7) e ∨ LiesInside (-3, -3, -1) (3, 3, 9) e) := by
  decide +kernel

/-- The knot and the unknot are embedded. -/
theorem embedded_splitPolygons : (polyLink 2 1 splitPolygons).Embedded :=
  isValid_splitPolygons.embedded one_pos rfl

/-- The knot and the unknot avoid the rings. -/
theorem carrier_splitPolygons_subset :
    (polyLink 2 1 splitPolygons).carrier ⊆ (twistCircles ringSite)ᶜ :=
  carrier_subset_compl_ringSite 2 (by decide +kernel)

/-- The position of the points of the knot. -/
theorem mem_of_nearEdge_knot (he : e ∈ edgesOf (splitPolygons.getD 0 [])) (hx : x ∈ nearEdge e) :
    x ∈ latticeBox (-41, -43, -1) (79, 55, 9) ∧ x ∉ latticeBox (-33, -39, -1) (49, 39, 9) ∧
      (x ∈ latticeBox (38, 10, 3) (62, 34, 4) → x 0 = 50 ∧ x 1 = 22) := by
  obtain ⟨h1, h2, h3⟩ := liesBeyond_knot e he
  refine ⟨h1.mem hx, h2.notMem hx, fun hb => ?_⟩
  rcases h3 with h3 | rfl
  · exact absurd hb (h3.notMem hx)
  rcases hx with ⟨u, v, hu, hv, huv, rfl⟩ | hx
  · simp [← add_mul, huv]
  · have h4 := (abs_le.1 ((PiLp.norm_apply_le _ 2).trans (mem_closedBall_iff_norm.1 hx))).2
    have h5 : 3 ≤ x 2 := by simpa [pointCoord] using (hb 2).1
    rw [PiLp.sub_apply, point_two] at h4
    norm_num at h4
    linarith

/-- The position of the points of the unknot. -/
theorem mem_of_nearEdge_unknot (he : e ∈ edgesOf (splitPolygons.getD 1 []))
    (hx : x ∈ nearEdge e) : x ∈ latticeBox (-3, -39, -1) (47, 3, 9) ∧
      (x ∈ latticeBox (-32, -32, 3) (32, 32, 7) → x ∈ latticeBox (-3, -3, -1) (3, 3, 9)) := by
  obtain ⟨h1, h2⟩ := liesInside_unknot e he
  exact ⟨h1.mem hx, fun hb => h2.elim (fun h => absurd hb (h.notMem hx)) fun h => h.mem hx⟩

/-- **The knot and the unknot in position.**  The cut knot is joined, off the rings, to a link near
the edges of the two polygons. -/
theorem exists_nearEdge {L : Link 𝓘(ℝ, E3) E3 2}
    (h : IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 2 1 cutPolygons) L) :
    ∃ M : Link 𝓘(ℝ, E3) E3 2,
      IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 2 1 splitPolygons) M ∧
        IsotopicWithin (twistCircles ringSite)ᶜ L M ∧
          ∀ (i : Fin 2) s, ∃ e ∈ edgesOf (splitPolygons.getD i []), M i s ∈ nearEdge e := by
  obtain ⟨M, hM, hn⟩ := exists_closeRounding isOpen_compl_ringSite embedded_splitPolygons
    carrier_splitPolygons_subset one_half_pos
  refine ⟨M, hM, (isRoundedWithin_splitPolygons h).isotopicWithin isOpen_compl_ringSite
    embedded_splitPolygons carrier_splitPolygons_subset hM, fun i s => ?_⟩
  obtain ⟨e, he, hx⟩ := hn i s
  rw [polyLink, edgeList_map, List.mem_map] at he
  obtain ⟨e, he, rfl⟩ := he
  exact ⟨e, he, hx.imp id mem_closedBall_iff_norm.2⟩

/-- The turns of a link in position can be moved to the first ring. -/
theorem isotopicB_twistedLink_of_nearEdge {M : Link 𝓘(ℝ, E3) E3 2}
    (hM : Disjoint M.carrier (twistCircles ringSite))
    (hn : ∀ (i : Fin 2) s, ∃ e ∈ edgesOf (splitPolygons.getD i []), M i s ∈ nearEdge e)
    (t : Fin 4 → ℤ) : (twistedLink isTwistSites_ringSite hM t).IsotopicB
      (twistedLink isTwistSites_ringSite hM ![t 0 + t 1, 0, 0, 0]) := by
  let e := flatSiteDiffeomorph ![(ringCentre 0).1, (ringCentre 0).2.1, (ringCentre 0).2.2]
    (a := ![ringRadius 0, ringRadius 0, 1]) (by intro j; fin_cases j <;> simp [ringRadius])
  have htall : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) (3 + 1),
      ringSite 0 p ∈ latticeBox (-32, -32, 3) (32, 32, 7) := fun p hp =>
    ringSite_mem_latticeBox 0 (h := 4) ⟨hp.1, hp.2.1, hp.2.2.trans_eq (by norm_num)⟩
  refine isotopicB_twistedLink_stacked (i := 0) (j := 1) (e := e) (h := 3) isTwistSites_ringSite
    (fun _ => rfl) (by norm_num) (fun p => ?_) (fun k hk hk' => ?_) hM (fun p hp hx => ?_)
    (by simp) fun k hk hk' => Or.inr fun p hp hx => ?_
  · show ringSite 1 p = ringSite 0 _
    ext k
    fin_cases k <;> simp [ringSite, flatSite, ringCentre, ringRadius]
    ring
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have hq : ringSite k p ∈ latticeBox (-32, -32, 3) (32, 32, 7) := hqp ▸ htall q hq
    rcases ringSite_mem_or hk hk' hp with ⟨-, h⟩ | ⟨-, h⟩
    · exact disjoint_left.1 (disjoint_latticeBox 0 (by decide)) hq h
    · exact disjoint_left.1 (disjoint_latticeBox 2 (by decide)) h hq
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
    obtain ⟨e', he', hx'⟩ := hn i s
    rw [hs] at hx'
    fin_cases i
    · exact absurd (latticeBox_subset (by decide) (htall p hp)) (mem_of_nearEdge_knot he' hx').2.1
    · have h : ringSite 0 p ∈ latticeBox (-3, -3, -1) (3, 3, 9) :=
        (mem_of_nearEdge_unknot he' hx').2 (htall p hp)
      have h0 : -3 ≤ 32 * p.1.re ∧ 32 * p.1.re ≤ 3 := by
        simpa [ringSite, flatSite, pointCoord, ringCentre, ringRadius] using h 0
      have h1 : -3 ≤ 32 * p.1.im ∧ 32 * p.1.im ≤ 3 := by
        simpa [ringSite, flatSite, pointCoord, ringCentre, ringRadius] using h 1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
    obtain ⟨e', he', hx'⟩ := hn i s
    rw [hs] at hx'
    rcases ringSite_mem_or hk hk' hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> fin_cases i
    · have h := (mem_of_nearEdge_knot he' hx').2.2 h
      have h : p.1.re = 0 ∧ p.1.im = 0 := by
        simpa [flatSite, ringSite, ringCentre, ringRadius] using h
      exact Complex.ext h.1 h.2
    · exact absurd h (disjoint_left.1 (disjoint_latticeBox 1 (by decide))
        (mem_of_nearEdge_unknot he' hx').1)
    · exact absurd (latticeBox_subset (by decide) h) (mem_of_nearEdge_knot he' hx').2.1
    · exact absurd h (disjoint_left.1 (disjoint_latticeBox 1 (by decide))
        (mem_of_nearEdge_unknot he' hx').1)

/-! ### The unknot beside the knot -/

/-- **A component moved along a line.**  If the second component of a link does not meet the first
one on its way, the link is isotopic to the one with the second component moved. -/
theorem exists_isotopicB_component_add (T : Link 𝓘(ℝ, E3) E3 2) (v : E3)
    (h : ∀ (u : ℝ) s t, T 0 s ≠ T 1 t + u • v) :
    ∃ U : Link 𝓘(ℝ, E3) E3 2, T.IsotopicB U ∧ (∀ t, U 0 t = T 0 t) ∧ ∀ t, U 1 t = T 1 t + v := by
  let γ : ℝ → Fin 2 → ℝ → E3 := fun u i t => T i t + u • (![0, v] : Fin 2 → E3) i
  have hinj : ∀ u i j s t, γ u i s = γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u i j s t hst
    fin_cases i <;> fin_cases j
    · exact T.injective (by simpa [γ] using hst)
    · exact absurd (by simpa [γ] using hst) (h u s t)
    · exact absurd (by simpa [γ] using hst.symm) (h u t s)
    · exact T.injective (by simpa [γ] using hst)
  obtain ⟨U, hU, hT⟩ := T.exists_isotopicB_of_family γ
    (fun i => ((T.contDiff i).comp contDiff_snd).add (contDiff_fst.smul contDiff_const))
    (fun u i t => congrArg (· + _) (T.periodic i t))
    (fun u i t => by rw [deriv_add_const]; exact T.deriv_ne_zero i t) hinj (by simp [γ])
  exact ⟨U, hT, by simp [hU, γ], by simp [hU, γ]⟩

/-- **The unknot beside the knot.**  The cut knot with turns at the rings is isotopic to a link with
the knot in its place and the unknot, with turns at the first ring only, moved by `a` along the
first axis. -/
theorem exists_isotopicB_beside {L : Link 𝓘(ℝ, E3) E3 2}
    (hL : Disjoint L.carrier (twistCircles ringSite))
    (h : IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 2 1 cutPolygons) L) (t : Fin 4 → ℤ)
    {a : ℝ} (ha : |a| ≤ 400) :
    ∃ (V : Link 𝓘(ℝ, E3) E3 1) (hV : Disjoint V.carrier (twistCircles ringSite))
      (U : Link 𝓘(ℝ, E3) E3 2),
      IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 1 1 [splitPolygons.getD 1 []]) V ∧
        (twistedLink isTwistSites_ringSite hL t).IsotopicB U ∧
          (∀ s, U 0 s 0 ∈ Icc (-41) 79) ∧ (∀ s, U 1 s 0 ∈ Icc (a - 32) (a + 47)) ∧
            IsRoundedBy (polyLink 1 1 [splitPolygons.getD 0 []]) (U.component 0) ∧
              (twistedLink isTwistSites_ringSite hV ![t 0 + t 1, 0, 0, 0]).IsotopicB
                (U.component 1) := by
  obtain ⟨M, hM, ⟨F, hF, rfl, rfl, hW⟩, hn⟩ := exists_nearEdge h
  have hd : ∀ u, Disjoint (F u).carrier (twistCircles ringSite) := fun u =>
    disjoint_left.2 fun x hx => by
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      exact hW u i s
  let T := twistedLink isTwistSites_ringSite (hd 1) ![t 0 + t 1, 0, 0, 0]
  have hT0 : ∀ s, T 0 s = F 1 0 s := fun s => by
    obtain ⟨e, he, hx⟩ := hn 0 s
    exact (twist_eq_or_mem_latticeBox _ _).resolve_right fun h =>
      (mem_of_nearEdge_knot he hx).2.1 (latticeBox_subset (by decide) h.1)
  have hT1 : ∀ s, T 1 s ∈ latticeBox (-32, -39, -1) (47, 32, 9) := fun s => by
    obtain ⟨e, he, hx⟩ := hn 1 s
    rcases twist_eq_or_mem_latticeBox (t 0 + t 1) (F 1 1 s) with h | h
    · exact mem_of_eq_of_mem h
        (latticeBox_subset (by decide) (mem_of_nearEdge_unknot he hx).1)
    · exact latticeBox_subset (by decide) h.2
  obtain ⟨U, hU, hU0, hU1⟩ := exists_isotopicB_component_add T !₂[a, 0, 4000] fun u s r hsr => by
    obtain ⟨e, he, hx⟩ := hn 0 s
    rw [← hT0, hsr] at hx
    obtain ⟨h1, h2, -⟩ := mem_of_nearEdge_knot he hx
    have h3 : -1 ≤ T 1 r 2 + u * 4000 ∧ T 1 r 2 + u * 4000 ≤ 9 := by simpa [pointCoord] using h1 2
    have h4 : -1 ≤ T 1 r 2 ∧ T 1 r 2 ≤ 9 := by simpa [pointCoord] using hT1 r 2
    have h5 : |u * a| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_le.2 (show -(1 / 400) ≤ u ∧ u ≤ 1 / 400 by constructor <;> linarith),
        abs_nonneg u]
    refine h2 fun k => ?_
    have hk := hT1 r k
    have h6 := abs_le.1 h5
    fin_cases k <;> simp [pointCoord] at hk ⊢ <;> constructor <;> linarith
  have hcomp := hM.component isOpen_compl_ringSite embedded_splitPolygons
    carrier_splitPolygons_subset
  have e1 : ∀ l, polyLink 1 1 [l] = fun _ => l.map (point 1) := fun l =>
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  refine ⟨(F 1).component 1, disjoint_left.2 fun x hx => ?_, U, e1 _ ▸ hcomp 1,
    (isotopicB_twistedLink isTwistSites_ringSite hF hd t).trans
      ((isotopicB_twistedLink_of_nearEdge (hd 1) hn t).trans hU), fun s => ?_, fun s => ?_, ?_,
    hU.component 1⟩
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    exact hW 1 1 s
  · obtain ⟨e, he, hx⟩ := hn 0 s
    rw [hU0, hT0]
    simpa [pointCoord] using (mem_of_nearEdge_knot he hx).1 0
  · have h1 : -32 ≤ T 1 s 0 ∧ T 1 s 0 ≤ 47 := by simpa [pointCoord] using hT1 s 0
    have h2 : U 1 s 0 = T 1 s 0 + a := by simp [hU1]
    constructor <;> linarith
  · rw [e1, show U.component 0 = (F 1).component 0 from
      Link.ext fun _ s => (hU0 s).trans (hT0 s)]
    exact (hcomp 0).isRoundedBy

end FurtherProofs.HaydenSundberg

end
