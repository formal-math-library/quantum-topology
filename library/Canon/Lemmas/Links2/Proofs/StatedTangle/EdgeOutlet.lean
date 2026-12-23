/-
Two strands at a boundary edge and their turnback, in the coordinates of a slot.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Turnback

/-!
# Boundary triples in a slot

Two strands which run straight to a boundary edge, with both orders of the signs, and a turnback of
these strands form a boundary triple when they fill one outlet.

## Main definitions and results

* `Published2.Links.StatedTangle.strandArcs`: the two strands.
* `Published2.Links.StatedTangle.coordSet_strandArcs`, `coordSet_turnArc`: the strands and the model
  turnback in terms of the models of a boundary triple.
* `Published2.Links.StatedTangle.isBoundaryTriple_of_isFilled`: the boundary triple.
-/

noncomputable section

open Set Function Real Canon Canon.Skein Canon.Skein.Splitting
open Canon.Skein.Bigon (StripCurve coordSet graphCurve uCurve mem_coordSet_arcs endSet_two endSet_one)
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

/-- The positions of the two strands along the edge. -/
def strandPos : Fin 2 → ℝ := ![-(1 / 4), 1 / 4]

/-- Two strands which run straight to the edge, in a plane of slope `κ`. -/
def strandArcs (κ : ℝ) (i : Fin 2) : StripCurve :=
  graphCurve (fun _ => strandPos i) fun _ => 1 / 2 - κ * strandPos i

/-- The ends of the two strands far from the edge. -/
def farPoints (κ : ℝ) : Set (ℝ × ℝ × ℝ) := range fun i => (1, strandPos i, 1 / 2 - κ * strandPos i)

/-- The coordinates in a slot of a point of a half cube, whose heights are scaled by `κ`. -/
def slotPoint (κ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ := (p 0, p 1, 1 / 2 + κ * p 2)

theorem abs_strandPos (i : Fin 2) : |strandPos i| = 1 / 4 := by
  fin_cases i <;> norm_num [strandPos]

/-- The two strands are the model strands. -/
theorem coordSet_strandArcs (κ : ℝ) : coordSet (fun i : Fin 0 => i.elim0) (strandArcs κ) =
    farPoints κ ∪ slotPoint κ '' (strandsModel ∩ halfBox) := by
  ext q
  rw [mem_coordSet_arcs]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact .inl ⟨i, rfl⟩
    · have hi := abs_strandPos i
      refine .inr ⟨!₂[t, strandPos i, -strandPos i], ⟨⟨?_, by simp⟩, by simpa using ht.1,
        fun k => ?_⟩, ?_⟩
      · have : strandPos i ^ 2 = 1 / 16 := by rw [← sq_abs, hi]; norm_num
        simpa using this
      · fin_cases k
        · simpa [abs_of_nonneg ht.1] using h1
        · simp [hi]; norm_num
        · simp [hi]; norm_num
      · simp [slotPoint, StripCurve.coord, strandArcs, graphCurve, sub_eq_add_neg]
  · rintro (⟨i, rfl⟩ | ⟨p, ⟨⟨h1, h2⟩, hb⟩, rfl⟩)
    · exact ⟨i, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · have ht : p 0 ∈ Icc (0 : ℝ) 1 := ⟨hb.1, (abs_lt.1 (hb.2 0)).2.le⟩
      have h : p 1 = 1 / 4 ∨ p 1 = -(1 / 4) :=
        eq_or_eq_neg_of_sq_eq_sq _ _ (h1.trans (by norm_num))
      rcases h with h | h
      · refine ⟨1, p 0, ht, ?_⟩
        simp [slotPoint, StripCurve.coord, strandArcs, graphCurve, strandPos, h2, h]
        ring
      · refine ⟨0, p 0, ht, ?_⟩
        simp [slotPoint, StripCurve.coord, strandArcs, graphCurve, strandPos, h2, h]

theorem turnPos_eq (s : ℝ) : turnPos s = 1 - cos (π / 2 * s) / 2 := by
  rw [turnPos, show π / 2 * s = 2 * (π / 4 * s) by ring, cos_two_mul, cos_sq']
  ring

/-- The model turnback in the coordinates of a slot. -/
theorem coordSet_turnArc (κ : ℝ) : coordSet (fun i : Fin 0 => i.elim0) (turnArc κ modelTurn) =
    farPoints κ ∪ slotPoint κ '' (turnbackModel ∩ halfBox) := by
  have hπ := pi_pos
  have hY := isTurnProfile_modelTurn
  have hfar : ∀ b : Bool, ((turnPos (2 * endTime b - 1), modelTurn (2 * endTime b - 1),
      1 / 2 - κ * modelTurn (2 * endTime b - 1)) : ℝ × ℝ × ℝ) ∈ farPoints κ := fun b => by
    cases b
    · refine ⟨0, ?_⟩
      norm_num [endTime, turnPos_neg, turnPos_one, hY.low (-1), strandPos]
    · refine ⟨1, ?_⟩
      norm_num [endTime, turnPos_one, hY.high 1, strandPos]
  ext q
  rw [mem_coordSet_arcs]
  constructor
  · rintro ⟨-, t, ht, rfl⟩
    simp only [turnArc, uCurve, StripCurve.coord]
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .inl (hfar false)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact .inl (hfar true)
    have hs : 2 * t - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    generalize 2 * t - 1 = s at hs
    have h2 := hY.abs_le (Ioo_subset_Icc_self hs)
    have h3 := half_le_turnPos s
    refine .inr ⟨!₂[turnPos s, modelTurn s, -modelTurn s], ⟨⟨π / 2 * s, by simpa using turnPos_eq s,
      by simp [modelTurn], by simp⟩, by simpa using by linarith, fun k => ?_⟩, ?_⟩
    · fin_cases k
      · simpa [abs_of_pos (one_half_pos.trans_le h3)] using turnPos_lt_one hs
      · simpa using by linarith
      · simpa using by linarith
    · simp [slotPoint, sub_eq_add_neg]
  · rintro (⟨i, rfl⟩ | ⟨p, ⟨⟨θ, h0, h1, h2⟩, hb⟩, rfl⟩)
    · fin_cases i
      · refine ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        norm_num [turnArc, uCurve, StripCurve.coord, turnPos_neg, turnPos_one, hY.low (-1), strandPos]
      · refine ⟨0, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        norm_num [turnArc, uCurve, StripCurve.coord, turnPos_one, hY.high 1, strandPos]
    · have hc : 0 ≤ cos θ := by linarith [(abs_lt.1 (hb.2 0)).2]
      have ha := arcsin_mem_Icc (sin θ)
      have e : π / 2 * (2 * ((arcsin (sin θ) / (π / 2) + 1) / 2) - 1) = arcsin (sin θ) := by
        field_simp
        ring
      refine ⟨0, (arcsin (sin θ) / (π / 2) + 1) / 2, ⟨?_, ?_⟩, ?_⟩
      · have : -1 ≤ arcsin (sin θ) / (π / 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [ha.1]
        linarith
      · have : arcsin (sin θ) / (π / 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [ha.2]
        linarith
      · simp only [turnArc, uCurve, StripCurve.coord, turnPos_eq, modelTurn, e, cos_arcsin,
          sin_arcsin (neg_one_le_sin θ) (sin_le_one θ), ← cos_sq', sqrt_sq hc, ← h0, ← h1, slotPoint, h2]
        rw [mul_neg, sub_eq_add_neg]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {O : Outlet o}

/-- The ends of the two strands at the edge. -/
theorem edgeEnds_strandArcs (κ : ℝ) (ε ε' μ μ' : ℤˣ) : edgeEnds (strandArcs κ) ![ε, ε'] ![μ, μ'] =
    (fun q => (slotPoint κ q.1, q.2)) '' {(strandHighEnd, ε), (strandLowEnd, ε')} := by
  rw [edgeEnds, endSet_two, image_pair]
  ext q
  norm_num [StripCurve.coord, strandArcs, graphCurve, strandPos, slotPoint, strandHighEnd,
    strandLowEnd]
  aesop

/-- A turnback has no ends at the edge. -/
theorem edgeEnds_turnArc (κ : ℝ) (Y : ℝ → ℝ) (ν μ : Fin 1 → ℤˣ) : edgeEnds (turnArc κ Y) ν μ = ∅ :=
  edgeEnds_eq_empty fun i b h0 => by
    have := half_le_turnPos (2 * endTime b - 1)
    simp only [turnArc, uCurve] at h0
    linarith

/-- The column over the half cube in the coordinates of the slot. -/
theorem column_slotPoint (W : Slot o) (κ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    column (W.chart ∘ halfPlanePoint) W.center (W.size * κ) p = W.point (slotPoint κ p) := by
  refine Prod.ext (congrArg W.chart (Subtype.ext ?_)) ?_
  · simp [planeCoords, halfPlanePoint, slotPoint]
  · simp [column, Slot.point, Slot.height, slotPoint, mul_assoc]

/-- **A boundary triple in a slot.** -/
theorem isBoundaryTriple_of_isFilled {α α' β : Canon.Skein.StatedTangle F} {μ μ' : ℤˣ}
    {ν₀ μ₀ : Fin 1 → ℤˣ}
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (strandArcs (1 / 4)) ![-1, 1] ![μ, μ'] α)
    (h' : O.IsFilled (fun i : Fin 0 => i.elim0) (strandArcs (1 / 4)) ![1, -1] ![μ, μ'] α')
    (hβ : O.IsFilled (fun i : Fin 0 => i.elim0) (turnArc (1 / 4) modelTurn) ν₀ μ₀ β) :
    IsBoundaryTriple o α α' β := by
  have hG : ∀ p ∈ halfBox, column (O.chart ∘ halfPlanePoint) O.center (O.size / 4) p =
      O.point (slotPoint (1 / 4) p) := fun p _ => by
    rw [← column_slotPoint, mul_one_div]
  have hfar : ∀ q ∈ farPoints (1 / 4), q.1 = 1 := by
    rintro _ ⟨i, rfl⟩
    rfl
  have hends : ∀ ε ε' : ℤˣ, ∀ q ∈ ({(strandHighEnd, ε), (strandLowEnd, ε')} :
      Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)), q.1 ∈ halfBox := by
    rintro ε ε' q (rfl | rfl)
    exacts [Bigon.strandEnds_mem.1, Bigon.strandEnds_mem.2]
  have hr := O.size_pos
  refine ⟨O.chart, O.center, O.size / 4, O.rest ∪ O.frame '' farPoints (1 / 4),
    O.restEnds ∪ Prod.map O.point id '' ∅, O.positive, ⟨by positivity, by linarith [O.bottom],
      by linarith [O.top], ?_⟩, ?_,
    h.agreesInColumn hG (hends _ _) (coordSet_strandArcs _) ?_,
    h'.agreesInColumn hG (hends _ _) (coordSet_strandArcs _) ?_,
    hβ.agreesInColumn hG (by simp) (coordSet_turnArc _) ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨k, hk, rfl⟩ ⟨p, hp, e⟩
    rw [hG p hp] at e
    obtain ⟨h1, h2⟩ := abs_lt.1 (hp.2 2)
    rcases hk with hk | ⟨q, hq, rfl⟩
    · exact O.avoids k hk (e ▸ ⟨_, ⟨⟨hp.1, (abs_lt.1 (hp.2 0)).2⟩, by
        constructor <;> simp only [slotPoint] <;> linarith⟩, rfl⟩)
    · have := O.point_injOn (show 0 ≤ (slotPoint (1 / 4) p).1 from hp.1)
        (show 0 ≤ q.1 by rw [hfar q hq]; exact zero_le_one) e
      have h3 : p 0 = 1 := (congrArg Prod.fst this).trans (hfar q hq)
      linarith [(abs_lt.1 (hp.2 0)).2]
  · have e : O.chart (halfPlanePoint 0) = O.surf 0 0 := by
      refine congrArg O.chart (Subtype.ext ?_)
      simp [planeCoords, halfPlanePoint]
    rw [e]
    exact O.isHeightGap fun q hq => by
      rw [hfar q hq]
      exact one_pos
  · rw [edgeEnds_strandArcs, empty_union]
  · rw [edgeEnds_strandArcs, empty_union]
  · rw [edgeEnds_turnArc, image_empty, union_empty]

end Published2.Links.StatedTangle
