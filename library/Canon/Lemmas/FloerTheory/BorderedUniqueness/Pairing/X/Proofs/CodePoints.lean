/-
The crossings of the capped diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.CodeData

/-!
# The crossings of the capped diagram

A point where a lower and an upper curve of the capped diagram meet comes either from a crossing
of the diagram other than the puncture or from one of the points of the picture: a circle of the
diagram meets no curve of the picture, and two curves of the picture meet at translates of the
points of the picture only, all of which are fixed when pushed out, the crossing of the axes apart.

## Main results

* `FloerTheory.BorderedUniqueness.cappedPoint_spec`: the crossings and the curves through them.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open BorderedFloer.CurvePairing
open FloerTheory.DiagonalPiece (oldPoint newPoint point circleIndex loopOfSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The even ends at a point other than the crossing of the axes run on a loop. -/
theorem curveOf_false_eq {P : PicturePoint} (hP : P ≠ Sum.inr 1) :
    curveOf P false = 0 ∨ curveOf P false = 1 := by
  revert P
  decide

/-- A point of the picture is on both of its curves. -/
theorem chartMap_zero_mem_curveLine (P : PicturePoint) (b : Bool) :
    chartMap P 0 ∈ curveLine (curveOf P b) :=
  (chartMap_mem_curveLine_iff (mem_ball_self one_pos) _).2
    (by cases b <;> simp)

/-- The points of the picture on the loops are fixed when pushed out. -/
theorem pushOut_chartMap_zero {P : PicturePoint} (hP : P ≠ Sum.inr 1) :
    pushOut (chartMap P 0) = chartMap P 0 :=
  pushOut_eq_self
    (loop_outside (curveOf_false_eq hP) (chartMap_zero_mem_curveLine P false) _ _)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p₀ : Fin m}
  {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4} {low₀ : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up₀ : Fin m → Fin (H.alphaCount + 1)} {P₀ : Finset (Fin m × ZMod 4)} {pt₀ : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w₀ : H.Surface}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {push : M → M}
  {a : Fin (H.alphaCount + 1) → Circle → M} {b : Fin (H.alphaCount + 1 + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ}
  {cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {N : Circle × ℝ → M}
  (hK : IsCapping φ o e Hα Hβ turn Κ push a b l (c p₀) cT cH N)
  (hγ : ∀ s, range (γ s) = range (H.arc s))
  (h₀ : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge₀ low₀
    up₀ P₀ pt₀ c w₀)

include hK hγ h₀

/-- **The crossings of the capped diagram.** They are the extra point, on no upper curve, and the
points where the curves meet; through each other one run the curves that the code tells. -/
theorem cappedPoint_spec :
    let pt := cappedPoint φ e push p₀ pt₀
    let A : Set M := (⋃ i, range (a i)) ∪ ⋃ s, range (l s)
    let B : Set M := ⋃ j, range (b j)
    (Function.Injective pt ∧ pt (oldPoint p₀) = l 0 1 ∧ pt (oldPoint p₀) ∉ B ∧
      ∀ y, y ∈ range pt ↔ y = l 0 1 ∨ y ∈ A ∩ B) ∧
    ∀ z, z ≠ oldPoint p₀ → (∃ u, Sum.elim a l (DiagonalPiece.low up₀ z) u = pt z) ∧
      ∃ u, b (DiagonalPiece.up low₀ z) u = pt z := by
  intro pt A B
  have hφ := hK.bordered
  have hC := hK.curves
  have hP := hK.piece
  have hp := hK.isPush
  obtain ⟨⟨hinj, -, hnB, hrange⟩, hcur, hchart, -⟩ := h₀
  have hpt₀ : pt₀ p₀ = H.puncture := by
    rw [← hK.centre_right, hK.mirror_right.2.1]
    exact (hchart p₀).2.1.symm
  have hne : ∀ {p}, p ≠ p₀ → pt₀ p ≠ H.puncture := fun h h' => h (hinj (h'.trans hpt₀.symm))
  have hpiece : ∀ {P : PicturePoint}, P ≠ Sum.inr 1 →
      pt (piecePoint p₀ P) = push (φ (chartMap P 0)) := fun {P} h => by
    show cappedPoint φ e push p₀ pt₀ _ = _
    rw [cappedPoint_piece h, pushOut_chartMap_zero h]
  have hold : ∀ {p}, p ≠ p₀ → pt (oldPoint p) = push (e (pt₀ p)) := fun h => cappedPoint_old h
  have hfar : ∀ {P : PicturePoint}, P ≠ Sum.inr 1 → 1 / 4 ≤ latticeDist (chartMap P 0) :=
    fun {P} h => le_trans (by norm_num)
      (loop_outside (curveOf_false_eq h) (chartMap_zero_mem_curveLine P false) _ _)
  -- the curves through the crossings other than the extra point
  have hcurves : ∀ z, z ≠ oldPoint p₀ → (∃ u, Sum.elim a l (DiagonalPiece.low up₀ z) u = pt z) ∧
      ∃ u, b (DiagonalPiece.up low₀ z) u = pt z := by
    intro z hz
    rcases DiagonalPiece.point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · have hp0 : p ≠ p₀ := fun h => hz (congrArg oldPoint h)
      obtain ⟨hlow, hup⟩ := hcur p hp0
      obtain ⟨ha, -, hb⟩ := hC.mem_right hφ hP hp (hne hp0)
      rw [hold hp0]
      constructor
      · rw [show DiagonalPiece.low up₀ (oldPoint p) = Sum.inl (up₀ p) by
          simp [DiagonalPiece.low, oldPoint]]
        exact (ha (up₀ p)).2 hup
      · rw [show DiagonalPiece.up low₀ (oldPoint p) = circleIndex (low₀ p) by
          simp [DiagonalPiece.up, oldPoint]]
        refine (hb (low₀ p)).2 ?_
        rcases hl : low₀ p with i | s <;> rw [hl] at hlow
        · exact hlow
        · show pt₀ p ∈ range (H.arc s)
          rw [← hγ]
          exact hlow
    · have h1 : (Sum.inl q : PicturePoint) ≠ Sum.inr 1 := Sum.inl_ne_inr
      have hm := fun s => hC.mem_outside hφ hP hp s (hfar h1)
      rw [← piecePoint_inl (p₀ := p₀) q, hpiece h1, piecePoint_inl]
      constructor
      · rw [show DiagonalPiece.low up₀ (newPoint q) = Sum.inr (loopOfSide q.1.2) by
          simp [DiagonalPiece.low, newPoint]]
        exact (hm _).1.2 (by simpa [curveOf] using chartMap_zero_mem_curveLine (Sum.inl q) false)
      · rw [show DiagonalPiece.up low₀ (newPoint q) = circleIndex (Sum.inr (loopOfSide q.1.1)) by
          simp [DiagonalPiece.up, newPoint]]
        exact (hm _).2.2 (by simpa [curveOf] using chartMap_zero_mem_curveLine (Sum.inl q) true)
  -- the extra point
  have h01 : pt (oldPoint p₀) = l 0 1 := by
    have h := hC.loop 0 0
    rw [mul_zero, Circle.exp_zero] at h
    rw [h, ← piecePoint_inr_zero, hpiece (by decide), chartMap_inr_zero_eq]
    simp [axisPoint]
  have h0B : pt (oldPoint p₀) ∉ B := fun hB => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hB
    obtain ⟨i | s, rfl⟩ := (circleIndex (g := H.alphaCount)).surjective j
    all_goals rw [← piecePoint_inr_zero, hpiece (by decide)] at hj
    · exact (hC.notMem_circles hφ hP hp _).2 i hj
    · have hs := (hC.mem_outside hφ hP hp s (hfar (by decide))).2.1 hj
      rw [chartMap_mem_curveLine_iff (mem_ball_self one_pos)] at hs
      rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> revert h <;> fin_cases s <;> decide
  refine ⟨⟨?_, h01, h0B, fun y => ⟨?_, ?_⟩⟩, hcurves⟩
  · intro z z' h
    rcases piecePoint_cases p₀ z with ⟨P, hP', rfl⟩ | ⟨p, hp', rfl⟩ <;>
      rcases piecePoint_cases p₀ z' with ⟨Q, hQ', rfl⟩ | ⟨q, hq', rfl⟩
    · rw [hpiece hP', hpiece hQ'] at h
      rw [point_unique ((apply_eq_iff_isTranslate hφ _ _).1 (hp.isEmbedding.injective h))]
    · rw [hpiece hP', hold hq'] at h
      exact absurd h.symm (push_apply_ne hφ hP hp (hne hq') _)
    · rw [hold hp', hpiece hQ'] at h
      exact absurd h (push_apply_ne hφ hP hp (hne hp') _)
    · rw [hold hp', hold hq'] at h
      rw [hinj (hP.injOn (hne hp') (hne hq') (hp.isEmbedding.injective h))]
  · rintro ⟨z, rfl⟩
    by_cases hz : z = oldPoint p₀
    · exact Or.inl (hz ▸ h01)
    obtain ⟨⟨u, hu⟩, v, hv⟩ := hcurves z hz
    refine Or.inr ⟨?_, mem_iUnion.2 ⟨_, v, hv⟩⟩
    rcases hl : DiagonalPiece.low up₀ z with i | s <;> rw [hl] at hu
    exacts [Or.inl (mem_iUnion.2 ⟨i, u, hu⟩), Or.inr (mem_iUnion.2 ⟨s, u, hu⟩)]
  rintro (rfl | ⟨hA, hB⟩)
  · exact ⟨_, h01⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hB
  obtain ⟨i, rfl⟩ := (circleIndex (g := H.alphaCount)).surjective k
  rcases hA with hA | hA <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hA
  · -- an intersection on the side of the diagram
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := (hC.range_lower j).le hj
    have hx0 : x ≠ H.puncture := fun h =>
      disjoint_left.1 (H.circle_spec.1 _).2 hx (h ▸ H.endChart_spec.1)
    have hi := ((hC.mem_right hφ hP hp hx0).2.2 i).1 hk
    obtain ⟨p, rfl⟩ := (hrange x).2 (Or.inr ⟨by
      rcases i with i | s
      · exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
      · exact Or.inr (mem_iUnion.2 ⟨s, (hγ s).symm ▸ hi⟩), mem_iUnion.2 ⟨j, hx⟩⟩)
    exact ⟨oldPoint p, hold fun h => hx0 (h ▸ hpt₀)⟩
  · -- an intersection on the boundary
    rw [hC.range_loop hφ] at hj
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hj
    rcases i with i | s
    · exact absurd hk ((hC.notMem_circles hφ hP hp x).2 i)
    have hd : 1 / 4 ≤ latticeDist x :=
      le_trans (by norm_num) (loop_outside (by fin_cases j <;> simp) hx _ _)
    obtain ⟨P, hxP, hor⟩ := isTranslate_of_mem_two hx
      ((hC.mem_outside hφ hP hp s hd).2.1 hk) (by fin_cases j <;> fin_cases s <;> decide)
    have hP1 : P ≠ Sum.inr 1 := by
      rintro rfl
      revert hor
      fin_cases j <;> fin_cases s <;> decide
    exact ⟨piecePoint p₀ P, (hpiece hP1).trans
      (congrArg push ((apply_eq_iff_isTranslate hφ _ _).2 hxP.symm))⟩

end FloerTheory.BorderedUniqueness
