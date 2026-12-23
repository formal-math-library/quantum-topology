import Canon.Lemmas.LatticeConjectures.Modular.LinkWeight
import Canon.Lemmas.LatticeConjectures.Modular.PassPoint
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TimeWord

/-!
# The first edge of a curve as passages

The weight of the junctions on the first edge of a curve, times the bends of the junctions at all
its crossings there and at the cut, is an entry of the product of the weighted passages of the
waiting junction by the crossings, the latest on the left.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.visitPoint`: the point with which a visit enters, seen from
  the tail of its edge.
* `LatticeConjectures.PlaquetteCurves.crossVisits`: the visits that begin with a passage.

## Main results

* `LatticeConjectures.PlaquetteCurves.edgeLink_mul_bendRatio`: the first edge as passages.
* `LatticeConjectures.PlaquetteCurves.crossWord_eq_map`,
  `LatticeConjectures.PlaquetteCurves.pointLabel_edgePoint_entryPoint`: the points of the passages.
-/

open CombinatorialMapB FusionTheory

open LatticeConjectures.Modular (bendRatio passStep prod_map_eq_smul_filter edgePoint crossWord
  pointLabel pointCurve isExit eq_pointCurve pointLabel_joinPoint)

universe u

namespace LatticeConjectures

namespace Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The ratio at a bend is not zero. -/
theorem bendRatio_ne_zero (p : M × Bool) (j : Σ a b c, T.V a b c) : bendRatio p j ≠ 0 := by
  obtain ⟨s, o⟩ := p
  cases o
  · exact Complex.ofReal_ne_zero.2
      (Real.sqrt_ne_zero'.2 (div_pos (T.qdim_pos _) (T.qdim_pos _)))
  · exact one_ne_zero

/-- An entry of a product of scaled steps in a rescaled basis. -/
theorem prod_conj_apply {J α : Type*} [Fintype J] [DecidableEq J] (f : J → ℂ) (hf : ∀ j, f j ≠ 0)
    (W : α → Matrix J J ℂ) (c : α → ℂ) : ∀ (l : List α) (z y : J),
    (l.map fun a => Matrix.of fun z y => W a z y * (c a * (f y / f z))).prod z y =
      (l.map W).prod z y * ((l.map c).prod * (f y / f z))
  | [], z, y => by
    by_cases h : z = y
    · simp [h, hf y]
    · simp [h]
  | a :: l, z, y => by
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Matrix.of_apply,
      prod_conj_apply f hf W c l, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hf k]

end Modular

namespace PlaquetteCurves

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- The point with which visit number `i` enters, seen from the tail of its edge: an entry where
the visit is at the tail, an exit where it is at the head. -/
noncomputable def visitPoint (p : P) (s : M) (i : ℕ) : M × Bool :=
  (s, !decide (b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1))

/-- The visits that begin with a passage of the waiting junction, the latest first. -/
noncomputable def crossVisits (p : P) : List (Fin (L.visitCount p)) :=
  ((List.finRange (L.visitCount p)).filter fun i : Fin (L.visitCount p) =>
    decide ((i : ℕ) ≠ 0 ∧ Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1)).reverse

variable {L T B b}

/-- A weighted passage at a crossing of the first edge is a step of the waiting junction. -/
theorem passStep_visitPoint {p : P} {s : M}
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) {i : Fin (L.visitCount p)}
    (hi : (i : ℕ) ≠ 0) (he : Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1) :
    passStep B (L.visitPoint b p s 0) (L.visitPoint b p s i)
        (L.isHigher b (L.start p) (L.entryPoint p i))
        (bif (L.visitPoint b p s 0).2 == (L.visitPoint b p s i).2 then arr (L.prevVisit p i)
          else dep i)
        (bif (L.visitPoint b p s 0).2 == (L.visitPoint b p s i).2 then dep i
          else arr (L.prevVisit p i)) =
      Matrix.of fun z y => L.waitStep T B b p s dep arr i z y *
        (bendRatio (L.visitPoint b p s i) (arr (L.prevVisit p i)) /
            bendRatio (L.visitPoint b p s i) (dep i) *
          (bendRatio (L.visitPoint b p s 0) y / bendRatio (L.visitPoint b p s 0) z)) := by
  have hs : L.entryPoint p i ≠ L.start p := fun e =>
    hi ((L.entryPoint_eq_start_iff p i.isLt).1 e)
  ext z y
  rw [waitStep, if_neg hi, passStep]
  simp only [Matrix.of_apply, passFactor, if_pos (And.intro hs he)]
  have hdown : decide (b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1) =
      !(L.visitPoint b p s i).2 := (Bool.not_not _).symm
  rw [hdown]
  cases (L.visitPoint b p s 0).2 == (L.visitPoint b p s i).2 <;> rfl

variable (L T B b)

/-- **The first edge as passages.** -/
theorem edgeLink_mul_bendRatio (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) :
    L.edgeLink T B b p s dep arr (Γ.edge (L.start p).1) *
        (bendRatio (L.visitPoint b p s 0) (arr (L.lastVisit p)) /
            bendRatio (L.visitPoint b p s 0) (dep (L.firstVisit p)) *
          ((L.crossVisits p).map fun i : Fin (L.visitCount p) =>
            bendRatio (L.visitPoint b p s i) (arr (L.prevVisit p i)) /
              bendRatio (L.visitPoint b p s i) (dep i)).prod) =
      if (dep (L.firstVisit p)).1 = s ∧ (arr (L.lastVisit p)).1 = s then
        (((L.crossVisits p).map fun i : Fin (L.visitCount p) =>
          passStep B (L.visitPoint b p s 0) (L.visitPoint b p s i)
            (L.isHigher b (L.start p) (L.entryPoint p i))
            (bif (L.visitPoint b p s 0).2 == (L.visitPoint b p s i).2 then arr (L.prevVisit p i)
              else dep i)
            (bif (L.visitPoint b p s 0).2 == (L.visitPoint b p s i).2 then dep i
              else arr (L.prevVisit p i))).prod (arr (L.lastVisit p)) (dep (L.firstVisit p)))
      else 0 := by
  set z := arr (L.lastVisit p)
  set y := dep (L.firstVisit p)
  have hmem : ∀ i ∈ L.crossVisits p,
      (i : ℕ) ≠ 0 ∧ Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1 := fun i hi => by
    simpa [crossVisits] using hi
  -- the passages of the list are all steps of the waiting junction on the edge
  have hlist : (((List.finRange (L.visitCount p)).filter fun i : Fin (L.visitCount p) =>
      decide (Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1)).map
        (L.waitStep T B b p s dep arr)).reverse.prod =
      ((L.crossVisits p).map (L.waitStep T B b p s dep arr)).prod := by
    rw [prod_map_eq_smul_filter (fun i : Fin (L.visitCount p) => decide ((i : ℕ) ≠ 0))
      (fun _ => (1 : ℂ)) _ fun i hi => by simp_all [waitStep], List.filter_filter]
    simp [crossVisits, List.map_reverse]
  rw [edgeLink, if_pos rfl, hlist,
    List.map_congr_left fun i hi => passStep_visitPoint dep arr (hmem i hi).1 (hmem i hi).2,
    Modular.prod_conj_apply _ (Modular.bendRatio_ne_zero _)]
  set P₀ := ((L.crossVisits p).map (L.waitStep T B b p s dep arr)).prod z y
  set C := ((L.crossVisits p).map fun i : Fin (L.visitCount p) =>
    bendRatio (L.visitPoint b p s i) (arr (L.prevVisit p i)) /
      bendRatio (L.visitPoint b p s i) (dep i)).prod
  have hv : L.visitPoint b p s 0 =
      (s, !decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)) := rfl
  rw [hv]
  unfold endWeight cutOld cutNew
  by_cases ho : b.1 (Γ.edge (L.start p).1) = (L.start p).1
  · -- the curve sets out against the branching: the bent pair
    simp only [ho, decide_true, if_true, Bool.not_true, and_true]
    by_cases h : y.1 = s ∧ z.1 = s
    · rw [if_pos h, if_pos h]
      have hya := T.qdim_pos y.2.1
      have hyc := T.qdim_pos y.2.2.1
      have hza := T.qdim_pos z.2.1
      have hzc := T.qdim_pos z.2.2.1
      have key : T.qdim y.2.1 * T.qdim z.2.2.1 / (T.qdim y.2.2.1 * T.qdim z.2.1) *
          (√(T.qdim z.2.1 / T.qdim z.2.2.1) / √(T.qdim y.2.1 / T.qdim y.2.2.1)) =
            √(T.qdim y.2.1 / T.qdim y.2.2.1) / √(T.qdim z.2.1 / T.qdim z.2.2.1) := by
        simp only [Real.sqrt_div hya.le, Real.sqrt_div hza.le]
        field_simp
        simp only [Real.sq_sqrt hya.le, Real.sq_sqrt hyc.le, Real.sq_sqrt hza.le,
          Real.sq_sqrt hzc.le]
        ring
      have key' := congrArg ((↑) : ℝ → ℂ) key
      simp only [bendRatio, cond_false]
      push_cast at key' ⊢
      linear_combination P₀ * C * key'
    · rw [if_neg h, if_neg h, zero_mul, zero_mul]
  · simp only [ho, decide_false, if_false, Bool.false_eq_true, Bool.not_false, and_true,
      bendRatio, cond_true, div_one, mul_one, one_mul]
    split_ifs <;> simp

/-- The points of the passages as a word. -/
theorem crossWord_eq_map (p : P) :
    crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p) =
      (L.crossVisits p).map fun i : Fin (L.visitCount p) =>
        edgePoint L b.1 (L.entryPoint p i) := by
  have key : ∀ m, crossWord L b.1 p (Γ.edge (L.start p).1) m = (((List.range m).filter fun k =>
      decide (k ≠ 0 ∧ Γ.edge (L.entryPoint p k).1 = Γ.edge (L.start p).1)).reverse).map
        fun k => edgePoint L b.1 (L.entryPoint p k) := by
    intro m
    induction m with
    | zero => simp [crossWord]
    | succ m ih =>
      rw [crossWord, List.range_succ, List.filter_append, List.reverse_append]
      by_cases h : m ≠ 0 ∧ Γ.edge (L.entryPoint p m).1 = Γ.edge (L.start p).1
      · rw [if_pos h, ih]
        simp [h]
      · rw [if_neg h, ih]
        simp [h]
  rw [key, ← List.map_coe_finRange_eq_range, List.filter_map, ← List.map_reverse, List.map_map]
  rfl

omit [Fintype M] [DecidableEq M] [DecidableEq E] in
/-- The label of the point of a crossing. -/
theorem pointLabel_edgePoint_entryPoint (p : P) (s : M) (i : ℕ) :
    pointLabel L (fun _ => s) (edgePoint L b.1 (L.entryPoint p i)) = L.visitPoint b p s i := by
  have hen : EntersAt L.chord joinPoint L.start p (L.entryPoint p i) := by
    obtain ⟨n, hn⟩ := L.mem_loop_iff_iterate.1 (L.entryPoint_mem_loop p i)
    exact ⟨n, hn⟩
  have hx : pointLabel L (fun _ => s) (L.entryPoint p i) = (s, false) := by
    refine Prod.ext rfl ?_
    simp only [pointLabel, isExit, eq_pointCurve (Or.inl hen), decide_eq_false_iff_not]
    exact L.isCurveFamily.not_entersAt_chord hen
  rw [edgePoint, visitPoint]
  by_cases h : b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1
  · simp [h, hx]
  · simp [h, pointLabel_joinPoint, hx]

end PlaquetteCurves

end LatticeConjectures
