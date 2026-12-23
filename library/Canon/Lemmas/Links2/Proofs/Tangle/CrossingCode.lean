import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CrossingBand
import Canon.Tangle.Elementary

/-!
# The code of a crossing of two upward strands

`Canon.QuantumTrace.swapCode` is the code of one crossing between two strands that go up, the one
from the right on top.  It is the code of the plane diagram of the official elementary tangle
`TangleB.crossing false true true`, the negative crossing `X₋` of two upward strands, which is moved
to the right by one half so that its ends are the standard boundary points of the proofs.

## Main results

* `Published2.Links.CrossingCode.crossingTangle_arc`: the strands of the moved tangle.
* `Published2.Links.CrossingCode.isProjectionOf_crossingTangle`: its code.
-/

open Canon Canon.QuantumTrace Set TangleB

noncomputable section

namespace Published2.Links.CrossingCode

/-- The first coordinates of the strands of the official crossing, moved to the right by one
half. -/
def strandX (i : Fin 2) (t : ℝ) : ℝ := ((crossing false true true).arc i t).1 + 1 / 2

/-- The second coordinates of the strands of the official crossing. -/
def strandY (i : Fin 2) (t : ℝ) : ℝ := ((crossing false true true).arc i t).2.1

/-- The strand from the left goes to the right. -/
theorem strandX_zero (t : ℝ) : strandX 0 t = 1 + Curve.smoothStep t := by
  simp [strandX, crossing, Curve.directed, Curve.crossArc]
  ring

/-- The strand from the right goes to the left. -/
theorem strandX_one (t : ℝ) : strandX 1 t = 2 - Curve.smoothStep t := by
  simp [strandX, crossing, Curve.directed, Curve.crossArc]
  ring

/-- The strand from the left is behind. -/
theorem strandY_zero (t : ℝ) :
    strandY 0 t = Curve.smoothStep t * (1 - Curve.smoothStep t) := by
  simp [strandY, crossing, Curve.directed, Curve.crossArc, crossSign]

/-- The strand from the right is in front. -/
theorem strandY_one (t : ℝ) :
    strandY 1 t = -(Curve.smoothStep t * (1 - Curve.smoothStep t)) := by
  simp [strandY, crossing, Curve.directed, Curve.crossArc, crossSign]

/-- The strands of the official crossing exchange their places, the one from the right in front. -/
theorem isPushedStrands : IsPushedStrands (Equiv.swap 0 1) ![false, true] strandX strandY := by
  have hs := Curve.smoothStep_contDiff
  refine ⟨⟨fun i => ?_, ⟨1 / 3, by norm_num, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩,
    fun i j hij t _ => ?_⟩, fun i j hij hσ => ?_, fun i j hi hj t _ => ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, funext strandX_zero, funext strandY_zero]
      exact ⟨contDiff_const.add hs, hs.mul (contDiff_const.sub hs)⟩
    · simp only [Fin.mk_one, funext strandX_one, funext strandY_one]
      exact ⟨contDiff_const.sub hs, (hs.mul (contDiff_const.sub hs)).neg⟩
  · have h := Curve.smoothStep_of_le ht.le
    fin_cases i <;>
      simp [strandX_zero, strandX_one, strandY_zero, strandY_one, h]; norm_num
  · have h := Curve.smoothStep_of_ge (t := t) (by linarith)
    fin_cases i <;>
      simp [strandX_zero, strandX_one, strandY_zero, strandY_one, h]; norm_num
  · have key : strandX 0 t ≠ strandX 1 t ∨ strandY 0 t ≠ strandY 1 t := by
      rw [strandX_zero, strandX_one, strandY_zero, strandY_one]
      by_contra! h
      have h1 : Curve.smoothStep t = 1 / 2 := by linarith [h.1]
      rw [h1] at h
      norm_num at h
    obtain rfl | rfl := (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) i <;>
      obtain rfl | rfl := (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) j
    · exact absurd rfl hij
    · exact key
    · exact key.imp Ne.symm Ne.symm
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j <;> simp at hij hσ
  · have h : strandY 1 t ≤ strandY 0 t := by
      have h0 := Curve.smoothStep_nonneg t
      have h1 := Curve.smoothStep_le_one t
      rw [strandY_zero, strandY_one]
      nlinarith
    fin_cases i <;> fin_cases j <;> first | exact h | simp at hi hj

/-- The official crossing, moved to the right by one half so that it starts and ends at the standard
boundary points. -/
def crossingTangle : Canon.Tangle 2 2 := isPushedStrands.isStraightBand.tangle

/-- The strands of the moved crossing. -/
theorem crossingTangle_arc (i : Fin 2) (t : ℝ) : crossingTangle.arc i t =
    !₂[((crossing false true true).arc i t).1 + 1 / 2, ((crossing false true true).arc i t).2.1,
      ((crossing false true true).arc i t).2.2] := by
  show !₂[strandX i t, strandY i t, t] = _
  fin_cases i <;> rfl

/-- **The code of the crossing** in the proofs is the code of the plane diagram of the official
negative crossing of two upward strands. -/
theorem isProjectionOf_crossingTangle : swapCode.IsProjectionOf crossingTangle := by
  set T := crossingTangle
  have hstr := isPushedStrands
  have hs : ∀ i : Fin 2, T.shadow (.inl i) = fun t => (strandX i t, t) := fun i => by
    funext t
    show ((!₂[strandX i t, strandY i t, t] : EuclideanSpace ℝ (Fin 3)) 0,
      (!₂[strandX i t, strandY i t, t] : EuclideanSpace ℝ (Fin 3)) 2) = _
    simp
  have hhalf : Curve.smoothStep (1 / 2) = 1 / 2 := Curve.smoothStep_eq_half_iff.2 rfl
  have hx : strandX 0 (1 / 2) = strandX 1 (1 / 2) := by
    rw [strandX_zero, strandX_one, hhalf]
    norm_num
  have hxt : ∀ t, strandX 0 t = strandX 1 t → t = 1 / 2 := fun t ht => by
    rw [strandX_zero, strandX_one] at ht
    exact Curve.smoothStep_eq_half_iff.1 (by linarith)
  have hd : ∀ i : Fin 2, deriv (strandX i) (1 / 2) = if i = 0 then 6 else -6 := fun i => by
    fin_cases i
    · simp only [Fin.zero_eta, funext strandX_zero, ↓reduceIte]
      exact (Curve.smoothStep_hasDerivAt_half.const_add 1).deriv
    · simp only [Fin.mk_one, funext strandX_one, one_ne_zero, ↓reduceIte]
      exact (Curve.smoothStep_hasDerivAt_half.const_sub 2).deriv
  have hgen : T.IsGeneric := hstr.isGeneric fun i j hij t _ h => by
    obtain rfl | rfl := (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) i <;>
      obtain rfl | rfl := (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) j
    · exact absurd rfl hij
    · rw [hxt t h, hd, hd]
      norm_num
    · rw [hxt t h.symm, hd, hd]
      norm_num
    · exact absurd rfl hij
  have hds : ∀ i : Fin 2, deriv (T.shadow (.inl i)) (1 / 2) = (if i = 0 then 6 else -6, 1) :=
      fun i => by
    rw [hs, ← hd]
    exact (((hstr.contDiff i).1.differentiable (by simp) _).hasDerivAt.prodMk
      (hasDerivAt_id _)).deriv
  have hdp : ∀ (i : Fin 2) (t : ℝ), T.IsDoublePoint (.inl i, t) ↔ t = 1 / 2 := by
    intro i t
    constructor
    · rintro ⟨⟨j | j, u⟩, -, hne, hm⟩
      · obtain ⟨hm, rfl⟩ := Prod.mk.inj
          (((congrFun (hs j) u).symm.trans hm).trans (congrFun (hs i) t))
        have hij : j ≠ i := fun e => hne ⟨congrArg Sum.inl e, 0, by simp⟩
        change Fin 2 at j
        obtain rfl | rfl := (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) i <;>
          obtain rfl | rfl := (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) j
        · exact absurd rfl hij
        · exact hxt u hm.symm
        · exact hxt u hm
        · exact absurd rfl hij
      · exact j.elim0
    · rintro rfl
      refine ⟨(.inl (Equiv.swap (0 : Fin 2) 1 i), 1 / 2), ⟨by norm_num, by norm_num⟩,
        fun ⟨e, _⟩ => ?_, ?_⟩
      · have : Equiv.swap (0 : Fin 2) 1 i = i := Sum.inl_injective e
        fin_cases i <;> simp at this
      · refine (congrFun (hs _) _).trans (Eq.trans ?_ (congrFun (hs i) _).symm)
        refine Prod.ext ?_ rfl
        show strandX (Equiv.swap (0 : Fin 2) 1 i) (1 / 2) = strandX i (1 / 2)
        fin_cases i
        exacts [hx.symm, hx]
  have hbp : ∀ j : Fin (2 + 2), T.boundaryParam j =
      ((Sum.inl (![(0 : Fin 2), 1, 0, 1] j) : Fin 2 ⊕ Fin 0), (![0, 0, 1, 1] j : ℝ)) := fun j => by
    show (Sum.inl ((permEnds (Equiv.swap 0 1)).symm ((stripBoundaryEquiv 2 2).symm j)).1,
      ((((permEnds (Equiv.swap 0 1)).symm ((stripBoundaryEquiv 2 2).symm j)).2 : ℕ) : ℝ)) = _
    have hj : (permEnds (Equiv.swap 0 1)).symm ((stripBoundaryEquiv 2 2).symm j) =
        ![((0 : Fin 2), (0 : Fin 2)), (1, 0), (0, 1), (1, 1)] j := by
      revert j; decide
    rw [hj]
    fin_cases j <;> simp <;> rfl
  have hedge : (∀ k : Fin 4, swapCode.edge (.inl ((0 : Fin 1), k)) = .inr k) ∧
      ∀ k : Fin 4, swapCode.edge (.inr k) = .inl ((0 : Fin 1), k) :=
    ⟨fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
  refine ⟨hgen, fun c => ((Sum.inl (if c.2 then (1 : Fin 2) else 0) : Fin 2 ⊕ Fin 0), (1 / 2 : ℝ)),
    fun a b e => ?_, fun p => ⟨?_, ?_⟩, fun c => ⟨?_, ?_, ?_⟩, fun j => ?_, ?_, ?_⟩
  · obtain ⟨a, a'⟩ := a
    obtain ⟨b, b'⟩ := b
    refine Prod.ext (Subsingleton.elim (α := Fin 1) a b) ?_
    have e' : (if a' then (1 : Fin 2) else 0) = if b' then 1 else 0 :=
      Sum.inl_injective (congrArg Prod.fst e :)
    cases a' <;> cases b' <;> simp at e' ⊢
  · rintro ⟨c, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, (hdp _ _).2 rfl⟩
  · rintro ⟨-, hp⟩
    obtain ⟨i | i, t⟩ := p
    · obtain rfl := (hdp i t).1 hp
      change Fin 2 at i
      refine ⟨((0 : Fin 1), decide (i = (1 : Fin 2))), ?_⟩
      fin_cases i <;> simp <;> rfl
    · exact i.elim0
  · show T.shadow (.inl (1 : Fin 2)) (1 / 2) = T.shadow (.inl (0 : Fin 2)) (1 / 2)
    simp only [hs, hx]
  · show strandY 1 (1 / 2) < strandY 0 (1 / 2)
    rw [strandY_zero, strandY_one, hhalf]
    norm_num
  · refine iff_of_false Bool.false_ne_true ?_
    show ¬0 < Link.planeCross (deriv (T.shadow (.inl (1 : Fin 2))) (1 / 2))
      (deriv (T.shadow (.inl (0 : Fin 2))) (1 / 2))
    rw [hds 1, hds 0]
    norm_num [Link.planeCross]
  · rw [hbp]
    fin_cases j <;> simp [swapCode]
  · intro pos z hz
    rcases hedge with ⟨hedge₁, hedge₂⟩
    rcases z with ⟨c, k⟩ | j
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      fin_cases k <;> first | (exact absurd hz (by decide)) | skip
      all_goals
        refine ⟨?_, 1 / 2, 0, by norm_num, by norm_num, ?_, fun _ _ => rfl, fun u hu hu' => ?_⟩
        · simp only [pos]
          erw [hedge₁]
          simp only [Sum.elim_inl, Sum.elim_inr]
          rw [hbp]
          simp
          rfl
        · simp only [pos]
          erw [hedge₁]
          simp only [Sum.elim_inl, Sum.elim_inr]
          rw [hbp]
          norm_num
        · have := (hdp _ u).1 hu'
          simp [pos] at hu
          linarith [hu.1]
    · fin_cases j <;> first | (exact absurd hz (by decide)) | skip
      all_goals
        refine ⟨?_, 1 / 2, 0, by norm_num, by norm_num, ?_, fun _ _ => rfl, fun u hu hu' => ?_⟩
        · simp only [pos]
          erw [hedge₂]
          simp only [Sum.elim_inl, Sum.elim_inr]
          rw [hbp]
          simp
          rfl
        · simp only [pos]
          erw [hedge₂]
          simp only [Sum.elim_inl, Sum.elim_inr]
          rw [hbp]
          norm_num
        · simp [pos, hbp] at hu hu'
          have := (hdp _ u).1 hu'
          linarith [hu.2]
  · rw [eq_comm, Nat.card_eq_zero.2 (Or.inl ⟨fun i => i.1.elim0⟩)]
    rfl

end Published2.Links.CrossingCode
