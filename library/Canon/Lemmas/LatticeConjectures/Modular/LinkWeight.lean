import Canon.Lemmas.LatticeConjectures.Modular.LoopNetwork
import Canon.Lemmas.LatticeConjectures.Modular.StepPath

/-!
# The weight of the junctions, edge by edge

The crossing before a visit takes the junction with which the last visit left into the one with
which this one enters. Off the first edge they are equal. On the first edge the waiting junction
passes: it starts as the junction of the first entry and ends as that of the last exit, where the
weight of the cut joins them. So the weight of the junctions is a product over the edges, and it
asks that the first and the last junction show the labels of the first edge.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.edgeLink`: the weight of the junctions on one edge.

## Main results

* `LatticeConjectures.PlaquetteCurves.linkWeight_eq_prod_edgeLink`.
-/

open CombinatorialMapB FusionTheory

open LatticeConjectures.Modular (sum_prod_path prod_map_eq_smul_filter)

namespace LatticeConjectures.PlaquetteCurves

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- The first visit of a curve. -/
noncomputable def firstVisit (p : P) : Fin (L.visitCount p) :=
  ⟨0, L.visitCount_pos p⟩

/-- The last visit of a curve. -/
noncomputable def lastVisit (p : P) : Fin (L.visitCount p) :=
  ⟨L.visitCount p - 1, Nat.sub_lt (L.visitCount_pos p) Nat.one_pos⟩

/-- The visit before visit number `i`, for `i` other than the first. -/
noncomputable def prevVisit (p : P) (i : Fin (L.visitCount p)) : Fin (L.visitCount p) :=
  ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- The matrix on the waiting junction of the crossing before visit number `i`. -/
noncomputable def waitStep (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (i : Fin (L.visitCount p)) :
    Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  if (i : ℕ) = 0 then 1
  else Matrix.of fun w' w => L.passFactor T B b p s i (dep i, w') (arr (L.prevVisit p i), w)

/-- The label that the junction `ψ` of the first entry gives the first edge. -/
noncomputable def cutOld (p : P) (ψ : Σ a b c, T.V a b c) : M :=
  if b.1 (Γ.edge (L.start p).1) = (L.start p).1 then ψ.2.2.1 else ψ.2.1

/-- The label that the junction `ψ` of the last exit gives the first edge. -/
noncomputable def cutNew (p : P) (ψ : Σ a b c, T.V a b c) : M :=
  if b.1 (Γ.edge (L.start p).1) = (L.start p).1 then ψ.2.1 else ψ.2.2.1

/-- The weight of the junctions on the edge `e`: off the first edge they agree at every crossing;
on it the passages of the waiting junction are closed by the weight of the cut. -/
noncomputable def edgeLink (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (e : E) : ℂ :=
  if e = Γ.edge (L.start p).1 then
    endWeight T s (L.cutOld T b p (dep (L.firstVisit p))) (L.cutNew T b p (arr (L.lastVisit p)))
        (decide (b.1 e = (L.start p).1)) (dep (L.firstVisit p)) (arr (L.lastVisit p)) *
      ((((List.finRange (L.visitCount p)).filter fun i : Fin (L.visitCount p) =>
          decide (Γ.edge (L.entryPoint p i).1 = e)).map
            (L.waitStep T B b p s dep arr)).reverse.prod
        (arr (L.lastVisit p)) (dep (L.firstVisit p)))
  else ∏ i ∈ Finset.univ.filter fun i : Fin (L.visitCount p) => Γ.edge (L.entryPoint p i).1 = e,
    if dep i = arr (L.prevVisit p i) then 1 else 0

variable {L T B b}

omit [Fintype E] in
/-- Off the first edge a crossing asks for equal junctions. -/
theorem waitStep_of_edge_ne {p : P} {s : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} {i : Fin (L.visitCount p)}
    (h : Γ.edge (L.entryPoint p i).1 ≠ Γ.edge (L.start p).1) :
    L.waitStep T B b p s dep arr i =
      (if dep i = arr (L.prevVisit p i) then (1 : ℂ) else 0) • 1 := by
  have hi : (i : ℕ) ≠ 0 := fun e => h (by rw [e, entryPoint_zero])
  ext w' w
  rw [waitStep, if_neg hi, Matrix.of_apply, passFactor, if_neg fun e => h e.2]
  by_cases hd : dep i = arr (L.prevVisit p i) <;> by_cases hw : w' = w <;>
    simp [Matrix.one_apply, hd, hw]

omit [Fintype E] in
/-- The weight of the junctions is that of the cut times the product of the crossings. -/
theorem linkWeight_eq_endWeight_mul (p : P) (s old new : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) :
    L.linkWeight T B b p s old new dep arr =
      endWeight T s old new (decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1))
          (dep (L.firstVisit p)) (arr (L.lastVisit p)) *
        ((List.ofFn (L.waitStep T B b p s dep arr)).reverse.prod
          (arr (L.lastVisit p)) (dep (L.firstVisit p))) := by
  obtain ⟨n, hn⟩ : ∃ n, L.visitCount p = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (L.visitCount_pos p)).symm⟩
  rw [← sum_prod_path, Finset.mul_sum, linkWeight]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hlast : (Fin.cons (w 0) arr : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c) (Fin.last _) =
      arr (L.lastVisit p) := by
    have e : Fin.last (L.visitCount p) = (L.lastVisit p).succ :=
      Fin.ext (by simp [lastVisit]; omega)
    rw [e, Fin.cons_succ]
  have hprev : ∀ i : Fin (L.visitCount p), (i : ℕ) ≠ 0 →
      (Fin.cons (w 0) arr : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c) i.castSucc =
        arr (L.prevVisit p i) := by
    intro i hi
    have e : i.castSucc = (L.prevVisit p i).succ := Fin.ext (by simp [prevVisit]; omega)
    rw [e, Fin.cons_succ]
  have hfac : ∀ i : Fin (L.visitCount p),
      L.passFactor T B b p s i (dep i, w i.succ)
          ((Fin.cons (w 0) arr : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c) i.castSucc,
            w i.castSucc) =
        L.waitStep T B b p s dep arr i (w i.succ) (w i.castSucc) *
          if i = L.firstVisit p ∧ dep (L.firstVisit p) ≠ w 0 then 0 else 1 := by
    intro i
    by_cases hi : (i : ℕ) = 0
    · obtain rfl : i = L.firstVisit p := Fin.ext hi
      have e : (L.firstVisit p).castSucc = 0 := rfl
      rw [passFactor, if_neg fun h => h.1 rfl, waitStep, if_pos hi, e, Fin.cons_zero]
      by_cases h : dep (L.firstVisit p) = w 0 <;> simp [Matrix.one_apply, h]
    · rw [waitStep, if_neg hi, Matrix.of_apply, hprev i hi,
        if_neg fun h => hi (congrArg Fin.val h.1), mul_one]
  rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib, hlast]
  by_cases hz : dep (L.firstVisit p) = w 0
  · rw [Finset.prod_eq_one fun i _ => if_neg fun h => h.2 hz, mul_one]
    by_cases h : w (Fin.last _) = arr (L.lastVisit p)
    · simp [← hz, h]
    · rw [if_neg (fun e => h e.symm), if_neg (fun e => h e.2), mul_zero]
  · have h0 : (∏ i, if i = L.firstVisit p ∧ dep (L.firstVisit p) ≠ w 0 then (0 : ℂ) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (L.firstVisit p)) (if_pos ⟨rfl, hz⟩)
    rw [h0]
    simp [Ne.symm hz]

omit [Fintype E] [DecidableEq E] in
/-- The cut asks that its junctions show the labels of the first edge. -/
theorem endWeight_eq_ite (p : P) (s old new : M) (ψ ψ' : Σ a b c, T.V a b c) :
    endWeight T s old new (decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)) ψ ψ' =
      if old = L.cutOld T b p ψ ∧ new = L.cutNew T b p ψ' then
        endWeight T s (L.cutOld T b p ψ) (L.cutNew T b p ψ')
          (decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)) ψ ψ'
      else 0 := by
  by_cases h : old = L.cutOld T b p ψ ∧ new = L.cutNew T b p ψ'
  · rw [if_pos h, h.1, h.2]
  · rw [if_neg h]
    unfold endWeight cutOld cutNew at *
    by_cases ho : b.1 (Γ.edge (L.start p).1) = (L.start p).1 <;>
      simp only [ho, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] at h ⊢ <;>
      exact if_neg fun h' => h ⟨h'.2.2.1.symm, h'.2.2.2.symm⟩

/-- **The weight of the junctions is a product over the edges.** It vanishes unless the junctions
of the cut show the labels of the first edge. -/
theorem linkWeight_eq_prod_edgeLink (p : P) (s old new : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) :
    L.linkWeight T B b p s old new dep arr =
      if old = L.cutOld T b p (dep (L.firstVisit p)) ∧
          new = L.cutNew T b p (arr (L.lastVisit p)) then
        ∏ e, L.edgeLink T B b p s dep arr e
      else 0 := by
  rw [linkWeight_eq_endWeight_mul, endWeight_eq_ite]
  split_ifs
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Γ.edge (L.start p).1)), List.ofFn_eq_map,
      prod_map_eq_smul_filter (fun i : Fin (L.visitCount p) =>
          decide (Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1))
        (fun i : Fin (L.visitCount p) => if dep i = arr (L.prevVisit p i) then 1 else 0) _
        fun i hi => waitStep_of_edge_ne (of_decide_eq_false hi),
      Matrix.smul_apply, smul_eq_mul, edgeLink, if_pos rfl, ← mul_assoc, mul_right_comm]
    refine congrArg (HMul.hMul _) ?_
    rw [← List.prod_toFinset _ ((List.nodup_finRange _).filter _),
      ← Finset.prod_fiberwise_of_maps_to (g := fun i : Fin (L.visitCount p) =>
          Γ.edge (L.entryPoint p i).1)
        (t := Finset.univ.erase (Γ.edge (L.start p).1)) fun i hi => Finset.mem_erase.2
          ⟨by simpa using hi, Finset.mem_univ _⟩]
    refine Finset.prod_congr rfl fun e he => ?_
    rw [edgeLink, if_neg (Finset.ne_of_mem_erase he)]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_univ, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.ne_of_mem_erase he, h⟩⟩
  · rw [zero_mul]

end LatticeConjectures.PlaquetteCurves
