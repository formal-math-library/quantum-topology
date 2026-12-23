/-
Monodromy -1 around the marking set, and marked connections on the bifold with a singular line.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexCharts
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularEnd
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Jump

/-!
# Markings on the bifold with a singular line

On space with a singular line and chart `(t, z) ↦ (t, z²)`, the half space `Re z² > 0` is covered
by one sheet, and off the line `z² = 1` in it each bundle has a lift with monodromy `-1`: each
connection of each bundle is the connection of a marked connection whose region and curve are
non-empty.  The lift in one piece of the same bundle is no marking.

## Main results

* `GaugeAnalysis.MarkedExamples.exists_markedConnection_line`: marked connections on the singular
  bifold, with a non-empty region and curve.
* `GaugeAnalysis.MarkedExamples.exists_not_isMarking_line`: the lift without monodromy is no marking.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.Excision
open FarTopology.Excision.ParallelFrame FarTopology.Excision.CircleModel
open GaugeAnalysis.ConvexCharts

noncomputable section

namespace GaugeAnalysis.MarkedExamples

section General

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- The lift in one piece over the image of a set of free points on which the chart is
injective. -/
def pieceLift (P : BifoldBundle A) (i : A.Index) {D : Set (Coord n)} (hD : IsOpen D)
    (hreg : ∀ x ∈ D, A.IsRegularPoint i x) (hinj : InjOn (A.chart i) D) :
    SpinLift P (A.chart i '' D) where
  pieces := {(i, D)}
  isOpen_piece p hp := by
    rw [mem_singleton_iff.1 hp]
    exact ⟨hD, fun x hx => ⟨hreg x hx, x, hx, rfl⟩⟩
  exists_piece m hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨_, rfl, x, hx, rfl⟩
  lift _ _ _ _ := 1
  liftsRotation p hp q hq x hx y hy e := by
    rw [mem_singleton_iff] at hp hq
    subst hp hq
    obtain rfl : x = y := hinj hx hy e
    rw [P.transition_self _ _ (hreg x hx)]
    exact liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

end General

/-! ### The sheet over a half space -/

/-- The marked region in space with a singular line: the half space `Re z > 0`. -/
def halfSpace : Set (Coord 3) := {m | 0 < m 1}

/-- The marking curve: the line `z = 1`, in the half space. -/
def markLine : Set (Coord 3) := {m | m 1 = 1 ∧ m 2 = 0}

/-- One of the two sheets over the half space. -/
def sheet : Set (Coord 3) := {x | 0 < x 1 ∧ x 2 ^ 2 < x 1 ^ 2}

/-- The sheet less the points over one of two half planes that end on the curve. -/
def sheetSlit (σ : ℝ) : Set (Coord 3) := {x | x ∈ sheet ∧ (x 2 ≠ 0 ∨ 0 < σ * (x 1 - 1))}

/-- The region and the curve are non-empty, the curve lies in the region and off the singular
line. -/
theorem nonempty_halfSpace_markLine :
    markLine.Nonempty ∧ markLine ⊆ halfSpace \ axisLine := by
  refine ⟨⟨pt 0 1 0, rfl, rfl⟩, fun m hm => ⟨?_, fun h => ?_⟩⟩
  · show 0 < m 1
    rw [hm.1]
    exact one_pos
  · exact one_ne_zero (hm.1.symm.trans h.1)

/-- The second coordinate of the chart. -/
theorem lineSquare_one (x : Coord 3) : lineSquare x 1 = x 1 ^ 2 - x 2 ^ 2 := by
  simp [lineSquare, FarTopology.Excision.PlaneModel.square, spacePart_one, timeCons_two,
    timeCons_three]

/-- The third coordinate of the chart. -/
theorem lineSquare_two (x : Coord 3) : lineSquare x 2 = 2 * x 1 * x 2 := by
  simp [lineSquare, FarTopology.Excision.PlaneModel.square, spacePart_two, timeCons_two,
    timeCons_three]

/-- No point of the sheet lies over the singular line. -/
theorem notMem_axisLine {x : Coord 3} (hx : x ∈ sheet) : lineSquare x ∉ axisLine := fun h => by
  have h1 : lineSquare x 1 = 0 := h.1
  rw [lineSquare_one] at h1
  linarith [hx.2]

theorem isOpen_sheet : IsOpen sheet := by
  have c : ∀ k : Fin 3, Continuous fun x : Coord 3 => x k := fun k => PiLp.continuous_apply 2 _ k
  exact (isOpen_lt continuous_const (c 1)).inter (isOpen_lt ((c 2).pow 2) ((c 1).pow 2))

theorem isRegularPoint_sheet {x : Coord 3} (hx : x ∈ sheet) : singularLineAtlas.IsRegularPoint () x :=
  ⟨mem_univ _, (isFree_line_iff x).2 fun h => hx.1.ne' h.1⟩

theorem injOn_sheet : InjOn lineSquare sheet := fun x hx y hy e => by
  rcases (lineSquare_eq_iff x y).1 e with h | h
  · exact h.symm
  · have h1 : y 1 = -x 1 := by simp [h, lineTurn]
    linarith [hx.1, hy.1]

theorem image_sheet : lineSquare '' sheet = halfSpace := by
  refine Subset.antisymm ?_ fun m hm => ?_
  · rintro _ ⟨x, hx, rfl⟩
    show 0 < lineSquare x 1
    rw [lineSquare_one]
    linarith [hx.2]
  · obtain ⟨⟨⟩, x, -, rfl⟩ := singularLineAtlas.exists_chart m
    have h : 0 < x 1 ^ 2 - x 2 ^ 2 := by rw [← lineSquare_one]; exact hm
    rcases lt_trichotomy (x 1) 0 with h1 | h1 | h1
    · refine ⟨signAct lineTurn x, ⟨?_, ?_⟩, ((lineSquare_eq_iff x _).2 (Or.inr rfl)).symm⟩ <;>
        simp [lineTurn] <;> linarith
    · rw [h1] at h
      nlinarith [sq_nonneg (x 2)]
    · exact ⟨x, ⟨h1, by linarith⟩, rfl⟩

/-- On the sheet the points over the curve are those of the line `z = 1`. -/
theorem lineSquare_mem_markLine {x : Coord 3} (hx : x ∈ sheet) :
    lineSquare x ∈ markLine ↔ x 1 = 1 ∧ x 2 = 0 := by
  show lineSquare x 1 = 1 ∧ lineSquare x 2 = 0 ↔ _
  rw [lineSquare_one, lineSquare_two]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => by simp [h1, h2]⟩
  have h2' : x 2 = 0 := (mul_eq_zero.1 h2).resolve_left (by positivity [hx.1])
  rw [h2'] at h1
  exact ⟨by nlinarith [hx.1], h2'⟩

theorem isOpen_sheetSlit (σ : ℝ) : IsOpen (sheetSlit σ) := by
  have c : ∀ k : Fin 3, Continuous fun x : Coord 3 => x k := fun k => PiLp.continuous_apply 2 _ k
  exact isOpen_sheet.inter ((isOpen_ne_fun (c 2) continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul ((c 1).sub continuous_const))))

theorem lineSquare_sheetSlit {σ : ℝ} {x : Coord 3} (hx : x ∈ sheetSlit σ) :
    lineSquare x ∈ halfSpace \ (axisLine ∪ markLine) := by
  refine ⟨image_sheet.subset ⟨x, hx.1, rfl⟩, ?_⟩
  rintro (h | h)
  · exact notMem_axisLine hx.1 h
  · obtain ⟨h1, h2⟩ := (lineSquare_mem_markLine hx.1).1 h
    rcases hx.2 with e | e
    · exact e h2
    · simp [h1] at e

/-- The two pieces. -/
def sheetPiece (σ : ℝ) : singularLineAtlas.Index × Set (Coord 3) := ((), sheetSlit σ)

theorem sheetPiece_ne : sheetPiece 1 ≠ sheetPiece (-1) := fun h => by
  have h1 : pt 0 2 0 ∈ sheetSlit 1 := ⟨⟨by norm_num, by norm_num⟩, Or.inr (by norm_num)⟩
  rw [show sheetSlit 1 = sheetSlit (-1) from congrArg Prod.snd h] at h1
  rcases h1.2 with e | e <;> norm_num at e

open Classical in
/-- The lift with monodromy `-1` around the curve, of any bundle. -/
def sheetLift (P : BifoldBundle singularLineAtlas) : SpinLift P (halfSpace \ (axisLine ∪ markLine)) where
  pieces := {sheetPiece 1, sheetPiece (-1)}
  isOpen_piece := by
    rintro p (rfl | rfl) <;>
      exact ⟨isOpen_sheetSlit _, fun x hx => ⟨isRegularPoint_sheet hx.1, lineSquare_sheetSlit hx⟩⟩
  exists_piece m hm := by
    obtain ⟨x, hx, rfl⟩ := image_sheet.superset hm.1
    by_cases h2 : x 2 = 0
    · rcases lt_trichotomy (x 1) 1 with h | h | h
      · exact ⟨_, Or.inr rfl, x, ⟨hx, Or.inr (by linarith)⟩, rfl⟩
      · exact absurd (Or.inr ((lineSquare_mem_markLine hx).2 ⟨h, h2⟩)) hm.2
      · exact ⟨_, Or.inl rfl, x, ⟨hx, Or.inr (by linarith)⟩, rfl⟩
    · exact ⟨_, Or.inl rfl, x, ⟨hx, Or.inl h2⟩, rfl⟩
  lift p q x _ := if p = q then 1 else heightSign x
  liftsRotation p hp q hq x hx y hy e := by
    have : P.transition p.1 q.1 x y = 1 := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        (obtain rfl : x = y := injOn_sheet hx.1 hy.1 e;
         exact P.transition_self () x (isRegularPoint_sheet hx.1))
    rw [this]
    split_ifs
    · exact liftsRotation_one
    · unfold heightSign
      split_ifs
      · exact liftsRotation_one
      · exact liftsRotation_neg_one
  lift_comp p hp q hq o ho x hx y hy z hz h1 h2 := by
    have e : x = y := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        exact injOn_sheet hx.1 hy.1 h1
    subst e
    by_cases e1 : p = q
    · subst e1
      simp
    · by_cases e2 : q = o
      · subst e2
        simp
      · have e3 : p = o := by
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases ho with rfl | rfl <;>
            first | rfl | exact absurd rfl e1 | exact absurd rfl e2
        subst e3
        rw [if_neg e2, if_neg e1, if_pos rfl, heightSign]
        split_ifs <;> simp
  continuousOn_lift p hp q hq V ψ hl := by
    by_cases e : p = q
    · simp only [if_pos e]
      exact continuousOn_const
    · simp only [if_neg e]
      rintro r ⟨⟨hrV, hrp⟩, hrq⟩
      refine (continuousAt_heightSign fun h0 => ?_).continuousWithinAt
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact e rfl
      · have hψ : ψ r = r :=
          injOn_sheet hrq.1 hrp.1 (hl.2.2.2.2 r hrV)
        rw [hψ] at hrq
        linarith [hrp.2.resolve_left (not_not.2 h0), hrq.2.resolve_left (not_not.2 h0)]
      · have hψ : ψ r = r :=
          injOn_sheet hrq.1 hrp.1 (hl.2.2.2.2 r hrV)
        rw [hψ] at hrq
        linarith [hrp.2.resolve_left (not_not.2 h0), hrq.2.resolve_left (not_not.2 h0)]
      · exact e rfl

/-- The lift has monodromy `-1` around the curve. -/
theorem isMarking_sheetLift (P : BifoldBundle singularLineAtlas) :
    (sheetLift P).IsMarking halfSpace markLine := by
  refine isMarking_of_jump _ (fun m hm => ?_) fun m hm => ?_
  · refine Marking.isCodimTwoAt_of_coordinates (OpenPartialHomeomorph.refl _) (mem_univ _)
      (show (1 : Fin 3) ≠ 2 by decide) (Eventually.of_forall fun z => ?_) (mem_of_superset
        ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).mem_nhds hm.1.2)
        fun z hz => ⟨hz, fun h => (ne_of_gt hz) h.1⟩)
    show z ∈ markLine ↔ z 1 = m 1 ∧ z 2 = m 2
    rw [hm.1.1.1, hm.1.1.2]
    rfl
  obtain ⟨x, hx, rfl⟩ := image_sheet.superset hm.1.2
  obtain ⟨h1, h2⟩ := (lineSquare_mem_markLine hx).1 hm.1.1
  refine ⟨(), x, mem_univ _, rfl, fun O hO hxO => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_sheet) x ⟨hxO, hx⟩
  set B := Metric.ball x ε
  set δ := ε / 4 with hδ'
  have hδ : 0 < δ := by positivity
  have coord : ∀ a b, (x + pt 0 a b) 1 = 1 + a ∧ (x + pt 0 a b) 2 = b := fun a b => by
    simp [h1, h2]
  have hin : ∀ a b : ℝ, |a| ≤ δ → |b| ≤ δ → x + pt 0 a b ∈ B := fun a b ha hb => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
      Real.sqrt_lt' hε]
    simp only [Fin.sum_univ_three, pt_zero, pt_one, pt_two, Real.norm_eq_abs, abs_zero]
    nlinarith [abs_nonneg a, abs_nonneg b]
  let above : Set (Coord 3) := B ∩ {y | 0 < y 2}
  let below : Set (Coord 3) := B ∩ {y | y 2 < 0}
  let side : ℝ → Set (Coord 3) := fun σ => B ∩ {y | 0 < σ * (y 1 - 1)}
  have hconvex : ∀ σ : ℝ, Convex ℝ above ∧ Convex ℝ below ∧ Convex ℝ (side σ) := fun σ => by
    have hl : ∀ k : Fin 3, IsLinearMap ℝ fun y : Coord 3 => y k :=
      fun k => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨(convex_ball x ε).inter (convex_halfSpace_gt (hl 2) 0),
      (convex_ball x ε).inter (convex_halfSpace_lt (hl 2) 0), (convex_ball x ε).inter ?_⟩
    intro y hy z hz a b ha hb hab
    show 0 < σ * ((a • y + b • z) 1 - 1)
    rw [show σ * ((a • y + b • z) 1 - 1) = a * (σ * (y 1 - 1)) + b * (σ * (z 1 - 1)) by
      simp; linear_combination σ * hab]
    rcases ha.eq_or_lt with rfl | ha
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hz
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hy) (mul_nonneg hb (le_of_lt hz))
  let part : ℝ → Set (Coord 3) := fun σ => above ∪ side σ ∪ below
  have hd : |δ| ≤ δ := (abs_of_pos hδ).le
  have hd' : |-δ| ≤ δ := by rw [abs_neg]; exact hd
  have hpart : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsPreconnected (part σ) ∧
      part σ ⊆ O ∩ sheetSlit σ := by
    intro σ hσ
    have hs : |σ * δ| ≤ δ := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hδ]
    have hpos : 0 < σ * (σ * δ) := by rcases hσ with rfl | rfl <;> simpa
    refine ⟨IsPreconnected.union (x + pt 0 (σ * δ) (-δ)) (Or.inr ⟨hin _ _ hs hd', ?_⟩)
      ⟨hin _ _ hs hd', ?_⟩ (IsPreconnected.union (x + pt 0 (σ * δ) δ) ⟨hin _ _ hs hd, ?_⟩
        ⟨hin _ _ hs hd, ?_⟩ (hconvex σ).1.isPreconnected (hconvex σ).2.2.isPreconnected)
      (hconvex σ).2.1.isPreconnected, ?_⟩
    · show 0 < σ * ((x + pt 0 (σ * δ) (-δ)) 1 - 1)
      rw [(coord _ _).1, add_sub_cancel_left]
      exact hpos
    · show (x + pt 0 (σ * δ) (-δ)) 2 < 0
      rw [(coord _ _).2]
      linarith
    · show 0 < (x + pt 0 (σ * δ) δ) 2
      rw [(coord _ _).2]
      exact hδ
    · show 0 < σ * ((x + pt 0 (σ * δ) δ) 1 - 1)
      rw [(coord _ _).1, add_sub_cancel_left]
      exact hpos
    · rintro y ((⟨hy, hy'⟩ | ⟨hy, hy'⟩) | ⟨hy, hy'⟩)
      · exact ⟨(hball hy).1, (hball hy).2, Or.inl (ne_of_gt hy')⟩
      · exact ⟨(hball hy).1, (hball hy).2, Or.inr hy'⟩
      · exact ⟨(hball hy).1, (hball hy).2, Or.inl (ne_of_lt hy')⟩
  have ha : x + pt 0 0 δ ∈ above := ⟨hin 0 δ (by simp [hδ.le]) hd, by
    show 0 < (x + pt 0 0 δ) 2
    rw [(coord _ _).2]; exact hδ⟩
  have hb : x + pt 0 0 (-δ) ∈ below := ⟨hin 0 (-δ) (by simp [hδ.le]) hd', by
    show (x + pt 0 0 (-δ)) 2 < 0
    rw [(coord _ _).2]; linarith⟩
  refine ⟨sheetPiece 1, Or.inl rfl, sheetPiece (-1), Or.inr rfl, rfl, rfl, part 1, part (-1),
    (hpart 1 (Or.inl rfl)).1, (hpart (-1) (Or.inr rfl)).1, (hpart 1 (Or.inl rfl)).2,
    (hpart (-1) (Or.inr rfl)).2, x + pt 0 0 δ, ⟨Or.inl (Or.inl ha), Or.inl (Or.inl ha)⟩,
    x + pt 0 0 (-δ), ⟨Or.inr hb, Or.inr hb⟩, ?_⟩
  simp only [sheetLift, sheetPiece_ne, if_false, heightSign, (coord _ _).2, hδ, if_true,
    not_lt.2 (neg_nonpos.2 hδ.le)]
  intro h
  have := congrArg (fun v : ℍ[ℝ] => v.re) h
  norm_num at this

/-- **Marked connections on a bifold with a singular line.** Every connection of every bundle is
that of a marked connection with the half space as region and a non-empty curve in it. -/
theorem exists_markedConnection_line {P : BifoldBundle singularLineAtlas} {B : FrameOneForm singularLineAtlas}
    (hB : P.IsConnection B) :
    ∃ c : MarkedConnection singularLineAtlas halfSpace markLine, c.bundle = P ∧ c.form = B :=
  ⟨⟨P, B, hB, sheetLift P, isMarking_sheetLift P⟩, rfl, rfl⟩

/-- The lift in one piece, which has no monodromy, is no marking by the same data. -/
theorem exists_not_isMarking_line (P : BifoldBundle singularLineAtlas) :
    ∃ L : SpinLift P (halfSpace \ (axisLine ∪ markLine)), ¬ L.IsMarking halfSpace markLine := by
  set D := sheet ∩ lineSquare ⁻¹' markLineᶜ
  have hc : IsClosed markLine :=
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const)
  have hD : IsOpen D := isOpen_sheet.inter (hc.isOpen_compl.preimage contDiff_lineSquare.continuous)
  have hreg : ∀ x ∈ D, singularLineAtlas.IsRegularPoint () x := fun x hx => isRegularPoint_sheet hx.1
  let L₀ := pieceLift P () hD hreg (injOn_sheet.mono inter_subset_left)
  have e : singularLineAtlas.chart () '' D = halfSpace \ (axisLine ∪ markLine) := by
    refine Subset.antisymm ?_ fun m hm => ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨image_sheet.subset ⟨x, hx.1, rfl⟩, ?_⟩
      rintro (h | h)
      · exact notMem_axisLine hx.1 h
      · exact hx.2 h
    · obtain ⟨x, hx, rfl⟩ := image_sheet.superset hm.1
      exact ⟨x, ⟨hx, fun h => hm.2 (Or.inr h)⟩, rfl⟩
  refine ⟨{
    pieces := L₀.pieces
    isOpen_piece := fun p hp => ⟨(L₀.isOpen_piece p hp).1,
      fun x hx => ⟨((L₀.isOpen_piece p hp).2 x hx).1, e ▸ ((L₀.isOpen_piece p hp).2 x hx).2⟩⟩
    exists_piece := fun m hm => L₀.exists_piece m (e.symm ▸ hm)
    lift := L₀.lift
    liftsRotation := L₀.liftsRotation
    lift_comp := L₀.lift_comp
    continuousOn_lift := L₀.continuousOn_lift }, fun hM => ?_⟩
  obtain ⟨⟨m, hm⟩, hsub⟩ := nonempty_halfSpace_markLine
  have hH : IsOpen halfSpace := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have hHS : halfSpace ⊆ halfSpace \ axisLine := fun x hx => ⟨hx, fun h => hx.ne' h.1⟩
  let L' : SpinLift P (lineSquare '' sheet) :=
    pieceLift P () isOpen_sheet (fun x hx => isRegularPoint_sheet hx) injOn_sheet
  refine (hM.2 m ⟨⟨hm, (hsub hm).1⟩, (hsub hm).2⟩).2 (lineSquare '' sheet) (image_sheet ▸ hH)
    (image_sheet.superset (hsub hm).1) (image_sheet ▸ hHS) L'
    ⟨fun _ _ _ _ => 1, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => continuousOn_const⟩
  rintro p rfl q rfl x hx y hy h -
  obtain rfl : x = y := injOn_sheet hx.1 hy h
  simpa [P.transition_self () x (isRegularPoint_sheet hy)] using liftsRotation_one

end GaugeAnalysis.MarkedExamples

end
