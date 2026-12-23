/-
The blocks at a vertex and its leg by those at two legs on a line.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.MergeSystem
import Canon.Lemmas.Jacobi.Strands.Symmetry.QuarterTurn

/-!
# Blocks at a vertex and its leg

At the crossing the signs away from the collapse agree.  With STU this makes the jump at a vertex
and its leg minus twice the jump at the two merged legs; one half is the mass of the new edge.

## Main results

* `Jacobi.Strands.blockSum_mergeDiagram`: the jumps.
* `Jacobi.Strands.blockValue_mergeDiagram`: the integrals.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

section Zero

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))
  (T : Finset (HalfEdge (Fin t) (Fin s))) (Φ : (LegPair col → SignType) → ℝ)
  (ψ : PlaneCoord t s → ℝ)

/-- A small loop kills all end terms. -/
theorem endTerm_eq_zero_of_loop {h : HalfEdge (Fin t) (Fin s)}
    (hh : vertexOf (D.pair h) = vertexOf h) (c : Constraint t col)
    (u : HalfEdge (Fin t) (Fin s) → ℝ) : endTerm p v w col D T Φ ψ c u = 0 := by
  rw [endTerm]
  split_ifs
  · rfl
  have hz : ∀ sg, orientedWeight col T Φ (sideSigns (crossingValue p v w col D T c u)
      (constraintRate p v w col D T u) sg) = 0 := fun sg =>
    if_pos ⟨Sum.inl h, by
      simp [sideSigns, crossingValue, constraintRate, planeConstraint, planeDiff, hh]⟩
  simp [jump, hz]

theorem blockSum_eq_zero_of_endTerm {u : HalfEdge (Fin t) (Fin s) → ℝ}
    (h : ∀ c, endTerm p v w col D T Φ ψ c u = 0) (S : Finset (Fin t ⊕ Fin s)) :
    blockSum p v w col D Φ ψ T S u = 0 :=
  Finset.sum_eq_zero fun c _ => by simp [h c]

end Zero

variable {t m n : ℕ} (pt v w : Feet n) (a : Fin (t + 1)) (i : Fin 3) (p q : Fin (m + 2))
  (hpq : p ≠ q) (l : Fin (m + 1)) (col : Fin (m + 2) → Fin n) (hc : col p = col q)
  (R : Diagram (Fin t) (Fin (m + 2))) (T : Finset (HalfEdge (Fin t) (Fin (m + 2))))

theorem mergeVertex_mem_iff {b : Fin t ⊕ Fin (m + 2)} :
    mergeVertex a p q hpq l b ∈ ({Sum.inl a, Sum.inr l} : Finset (Fin (t + 1) ⊕ Fin (m + 1))) ↔
      b = Sum.inr p ∨ b = Sum.inr q := by
  rcases b with c | x
  · simp [mergeVertex, Fin.succAbove_ne]
  · by_cases h : x = q ∨ x = p
    · rcases h with rfl | rfl <;> simp [mergeVertex]
    · obtain ⟨h1, h2⟩ := not_or.1 h
      have : mergeLegs p q hpq l ⟨x, h1⟩ ≠ l := fun e => h2 (by
        have := congrArg (mergeLegs p q hpq l).symm e
        rw [Equiv.symm_apply_apply, mergeLegs_symm] at this
        exact congrArg Subtype.val this)
      simp [mergeVertex, h1, h2, this]

/-- Without the chord the merged diagram has no small loop. -/
theorem vertexOf_pair_mergeDiagram (hloop : ∀ h, vertexOf (R.pair h) ≠ vertexOf h)
    (hchord : R.pair (Sum.inr p) ≠ Sum.inr q) (h : HalfEdge (Fin t) (Fin (m + 2))) :
    mergeVertex a p q hpq l (vertexOf (R.pair h)) ≠ mergeVertex a p q hpq l (vertexOf h) ∧
      ¬(mergeVertex a p q hpq l (vertexOf h) ∈
          ({Sum.inl a, Sum.inr l} : Finset (Fin (t + 1) ⊕ Fin (m + 1))) ∧
        mergeVertex a p q hpq l (vertexOf (R.pair h)) ∈
          ({Sum.inl a, Sum.inr l} : Finset (Fin (t + 1) ⊕ Fin (m + 1)))) := by
  have hleg : ∀ (z : HalfEdge (Fin t) (Fin (m + 2))) x, vertexOf z = Sum.inr x → z = Sum.inr x :=
    fun z x hz => by
      rcases z with ⟨c, j⟩ | y
      · exact absurd hz Sum.inl_ne_inr
      · exact congrArg Sum.inr (Sum.inr_injective hz)
  have hboth : ¬((vertexOf h = Sum.inr p ∨ vertexOf h = Sum.inr q) ∧
      (vertexOf (R.pair h) = Sum.inr p ∨ vertexOf (R.pair h) = Sum.inr q)) := by
    rintro ⟨h1 | h1, h2⟩ <;> obtain rfl := hleg h _ h1 <;> rcases h2 with h2 | h2 <;>
      have h3 := hleg _ _ h2
    · exact R.pair_ne _ h3
    · exact hchord h3
    · exact hchord (R.pair_eq_iff.1 h3).symm
    · exact R.pair_ne _ h3
  refine ⟨fun e => ?_, fun hm => hboth ⟨(mergeVertex_mem_iff a p q hpq l).1 hm.1,
    (mergeVertex_mem_iff a p q hpq l).1 hm.2⟩⟩
  have e' := congrArg (unmergeVertex a p q hpq l) e
  rw [unmergeVertex_mergeVertex, unmergeVertex_mergeVertex] at e'
  have := hloop h
  simp only [pairRep] at e'
  split_ifs at e' with h1 h2 h2
  · exact this (h1.trans h2.symm)
  · exact hboth ⟨Or.inl e'.symm, Or.inr h1⟩
  · exact hboth ⟨Or.inr h2, Or.inl e'⟩
  · exact this e'

/-- A configuration after the merging, of mean height zero. -/
def mergedConfiguration (x : PlaneCoord t (m + 2)) : PlaneCoord (t + 1) (m + 1) :=
  mergePoint pt v w a p q hpq l col x +
    (-(planeSystem pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
      (mergeTails a i p q hpq l T)).norm (mergePoint pt v w a p q hpq l col x)) •
      upShift (t + 1) (m + 1)

theorem planeDiff_mergedConfiguration (h : HalfEdge (Fin (t + 1)) (Fin (m + 1))) (k : Fin 3)
    (x : PlaneCoord t (m + 2)) :
    planeDiff pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R) h k
        (mergedConfiguration pt v w a i p q hpq l col R T x) =
      planeDiff pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R) h k
        (mergePoint pt v w a p q hpq l col x) := by
  rw [mergedConfiguration, SlopeSystem.affine_add_smul, linear_planeDiff_upShift, mul_zero,
    add_zero]

include hc in
/-- The differences at the configuration after the merging. -/
theorem planeDiff_merged_inl (h : HalfEdge (Fin t) (Fin (m + 2))) (k : Fin 3)
    {x : PlaneCoord t (m + 2)} (hx : x (Sum.inl (Sum.inr q)) = x (Sum.inl (Sum.inr p))) :
    planeDiff pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
        (mergeEquiv a i p q hpq l (Sum.inl h)) k
        (mergedConfiguration pt v w a i p q hpq l col R T x) =
      planeDiff pt v w col R h k x := by
  rw [planeDiff_mergedConfiguration, ← AffineMap.comp_apply, planeDiff_comp_mergePoint]
  simp [planeDiff, (planePoint_pairRep pt v w p q hc hx _ _).1]

theorem planeDiff_merged_leg (k : Fin 3) (x : PlaneCoord t (m + 2)) :
    planeDiff pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R) (Sum.inr l) k
        (mergedConfiguration pt v w a i p q hpq l col R T x) = 0 := by
  rw [planeDiff_mergedConfiguration, ← AffineMap.comp_apply, planeDiff_leg_comp_mergePoint]
  rfl

theorem planePoint_mergedConfiguration (x : PlaneCoord t (m + 2))
    (b : Fin (t + 1) ⊕ Fin (m + 1)) (k : Fin 3) :
    planePoint pt v w (mergeCol p q hpq l col) b k
        (mergedConfiguration pt v w a i p q hpq l col R T x) =
      planePoint pt v w col (unmergeVertex a p q hpq l b) k x +
        (-(planeSystem pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
          (mergeTails a i p q hpq l T)).norm (mergePoint pt v w a p q hpq l col x)) *
          if k = 2 then 1 else 0 := by
  rw [mergedConfiguration, SlopeSystem.affine_add_smul, linear_planePoint_upShift,
    ← AffineMap.comp_apply, planePoint_comp_mergePoint]

include hc in
/-- The blocks correspond. -/
theorem isBlock_mergedConfiguration {x : PlaneCoord t (m + 2)}
    (hx : x (Sum.inl (Sum.inr q)) = x (Sum.inl (Sum.inr p))) :
    IsBlock pt v w (mergeCol p q hpq l col) {Sum.inl a, Sum.inr l}
        (mergedConfiguration pt v w a i p q hpq l col R T x) ↔
      IsBlock pt v w col {Sum.inr p, Sum.inr q} x := by
  have hD : ∀ b b', (∀ k, planePoint pt v w (mergeCol p q hpq l col) b k
      (mergedConfiguration pt v w a i p q hpq l col R T x) =
      planePoint pt v w (mergeCol p q hpq l col) b' k
        (mergedConfiguration pt v w a i p q hpq l col R T x)) ↔
      ∀ k, planePoint pt v w col (unmergeVertex a p q hpq l b) k x =
        planePoint pt v w col (unmergeVertex a p q hpq l b') k x := fun b b' =>
    forall_congr' fun k => by rw [planePoint_mergedConfiguration, planePoint_mergedConfiguration,
      add_left_inj]
  have hrep : ∀ b b', (∀ k, planePoint pt v w col b k x = planePoint pt v w col b' k x) ↔
      ∀ k, planePoint pt v w col (pairRep p q b) k x = planePoint pt v w col (pairRep p q b') k x :=
    fun b b' => forall_congr' fun k => by
      rw [(planePoint_pairRep pt v w p q hc hx b k).1, (planePoint_pairRep pt v w p q hc hx b' k).1]
  have hne := unmergeVertex_ne a p q hpq l
  constructor
  · intro h b b'
    rw [hrep, ← unmergeVertex_mergeVertex a p q hpq l b, ← unmergeVertex_mergeVertex a p q hpq l b',
      ← hD, h, ← unmergeVertex_eq_iff a p q hpq l, unmergeVertex_mergeVertex, unmergeVertex_mergeVertex]
    simp only [pairRep, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h1 h2 h2
    · simp [h1, h2]
    · exact ⟨fun e => Or.inr ⟨Or.inr h1, Or.inl e.symm⟩, fun e => by
        rcases e with e | ⟨-, e | e⟩
        exacts [absurd (e.symm.trans h1) h2, e.symm, absurd e h2]⟩
    · exact ⟨fun e => Or.inr ⟨Or.inl e, Or.inr h2⟩, fun e => by
        rcases e with e | ⟨e | e, -⟩
        exacts [absurd (e.trans h2) h1, e, absurd e h1]⟩
    · exact ⟨Or.inl, fun e => by
        rcases e with e | ⟨e | e, e' | e'⟩
        exacts [e, e.trans e'.symm, absurd e' h2, absurd e h1, absurd e h1]⟩
  · intro h b b'
    rw [hD, h, ← unmergeVertex_eq_iff a p q hpq l]
    simp only [Finset.mem_insert, Finset.mem_singleton, hne, or_false]
    exact ⟨fun e => by rcases e with e | ⟨e, e'⟩; exacts [e, e.trans e'.symm], Or.inl⟩

variable (ψ' : (Fin 2 → ℝ) → ℝ)
  (f : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)

include hc in
/-- **The jumps at a vertex and its leg and at the two legs merged.** -/
theorem blockSum_mergeDiagram (hT : R.IsEdgeDirection T)
    (u : HalfEdge (Fin (t + 1)) (Fin (m + 1)) → ℝ) :
    blockSum pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
        (orderWeight (mergeDiagram a i p q hpq l R) (mergeCol p q hpq l col) f)
        (fun x => ψ' (planeParameter x)) (mergeTails a i p q hpq l T) {Sum.inl a, Sum.inr l} u =
      -2 * blockSum pt v w col R (orderWeight R col f) (fun x => ψ' (planeParameter x)) T
        {Sum.inr p, Sum.inr q} (fun h => u (mergeEquiv a i p q hpq l (Sum.inl h))) := by
  set D := mergeDiagram a i p q hpq l R with hDdef
  set colD := mergeCol p q hpq l col with hcol
  set TD := mergeTails a i p q hpq l T
  set u' := fun h => u (mergeEquiv a i p q hpq l (Sum.inl h))
  set ΦD := orderWeight D colD f
  set ΦR := orderWeight R col f
  by_cases hloop : ∃ h, vertexOf (R.pair h) = vertexOf h
  · obtain ⟨h, hh⟩ := hloop
    rw [blockSum_eq_zero_of_endTerm pt v w col R T ΦR _ fun c =>
        endTerm_eq_zero_of_loop pt v w col R T ΦR _ hh c _, mul_zero]
    refine blockSum_eq_zero_of_endTerm pt v w colD D TD ΦD _ (fun c => ?_) _
    refine endTerm_eq_zero_of_loop pt v w colD D TD ΦD _ (h := mergeEquiv a i p q hpq l (Sum.inl h))
      ?_ c _
    rw [hDdef, mergeDiagram_pair, vertexOf_mergeEquiv, vertexOf_mergeEquiv, hh]
  push Not at hloop
  by_cases hchord : R.pair (Sum.inr p) = Sum.inr q
  · have hrig : IsRigid col R {Sum.inr p, Sum.inr q} := by
      refine ⟨fun x y hx hy => ?_, ⟨Sum.inr p, mem_innerSlots.2 ?_⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hc]
      · rw [hchord]
        simp [vertexOf]
      · refine le_trans (le_of_eq (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem
          fun z hz => ?_))) (Nat.zero_le _)
        obtain ⟨h1, h2⟩ := mem_outerSlots.1 hz
        rcases z with ⟨c, j⟩ | x
        · simp [vertexOf] at h1
        · simp [vertexOf] at h1
          rcases h1 with rfl | rfl
          · exact h2 (by rw [hchord]; simp [vertexOf])
          · exact h2 (by rw [← R.pair_eq_iff.1 hchord]; simp [vertexOf])
    rw [blockSum_eq_zero_of_endTerm pt v w col R T ΦR _ fun c =>
        endTerm_eq_zero_of_isRigid pt v w col R ΦR _ hrig c _, mul_zero]
    refine blockSum_eq_zero_of_endTerm pt v w colD D TD ΦD _ (fun c => ?_) _
    refine endTerm_eq_zero_of_loop pt v w colD D TD ΦD _
      (h := mergeEquiv a i p q hpq l (Sum.inl (Sum.inr p))) ?_ c _
    rw [hDdef, mergeDiagram_pair, hchord, mergeEquiv_left, mergeEquiv_right]
    rfl
  set zpq : LegPair col := ⟨(p, q), hpq, hc⟩
  set r := constraintRate pt v w col R T u' (Sum.inr zpq) with hr
  set xR := (planeSystem pt v w col R T).crossing (planeConstraint pt v w col R (Sum.inr zpq)) u'
    with hxR
  set xD := mergedConfiguration pt v w a i p q hpq l col R T xR with hxD
  have hrD : constraintRate pt v w colD D TD u (Sum.inl (Sum.inr l)) = -r := by
    simp only [hr, constraintRate, LineSystem.linear_direction]
    exact det_merge pt v w a i p q hpq l col R hc T zpq rfl u
  have hTD : D.IsEdgeDirection TD := isEdgeDirection_mergeTails a i p q hpq l R hT
  -- the constraints that vanish at blocks
  have honlyR : ∀ x, (planeSystem pt v w col R T).OnLine u' x →
      IsBlock pt v w col {Sum.inr p, Sum.inr q} x → ∀ c, planeConstraint pt v w col R c x = 0 →
      ∃ z : LegPair col, (z.1 = (p, q) ∨ z.1 = (q, p)) ∧ c = Sum.inr z := by
    intro x hx hb c h0
    rcases c with h | z
    · exfalso
      rcases (planeConstraint_eq_zero_iff pt v w col R hT hx hb _).1 h0 with e | e
      · exact hloop h e.symm
      · refine (vertexOf_pair_mergeDiagram a p q hpq l R hloop hchord h).2
          ⟨(mergeVertex_mem_iff a p q hpq l).2 ?_, (mergeVertex_mem_iff a p q hpq l).2 ?_⟩
        · simpa [constraintEnds] using e.1
        · simpa [constraintEnds] using e.2
    · refine ⟨z, ?_, rfl⟩
      rcases (planeConstraint_eq_zero_iff pt v w col R hT hx hb _).1 h0 with e | e
      · exact absurd (Sum.inr_injective e) z.2.1
      · obtain ⟨e1, e2⟩ := e
        simp [constraintEnds] at e1 e2
        rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
        exacts [absurd (e1.trans e2.symm) z.2.1, Or.inl (Prod.ext e1 e2),
          Or.inr (Prod.ext e1 e2), absurd (e1.trans e2.symm) z.2.1]
  have honlyD : ∀ x, (planeSystem pt v w colD D TD).OnLine u x →
      IsBlock pt v w colD {Sum.inl a, Sum.inr l} x → ∀ c, planeConstraint pt v w colD D c x = 0 →
      c = Sum.inl (Sum.inr l) ∨ c = Sum.inl (D.pair (Sum.inr l)) := by
    intro x hx hb c h0
    rcases c with z | z
    · obtain ⟨y, rfl⟩ := (mergeEquiv a i p q hpq l).surjective z
      rcases y with h | k
      · exfalso
        rcases (planeConstraint_eq_zero_iff pt v w colD D hTD hx hb _).1 h0 with e | e
        · refine (vertexOf_pair_mergeDiagram a p q hpq l R hloop hchord h).1 ?_
          simpa [constraintEnds, hDdef, mergeDiagram_pair, vertexOf_mergeEquiv] using e.symm
        · refine (vertexOf_pair_mergeDiagram a p q hpq l R hloop hchord h).2 ?_
          simpa [constraintEnds, hDdef, mergeDiagram_pair, vertexOf_mergeEquiv] using e
      · rw [hDdef, mergeDiagram_pair_leg, ← mergeEquiv_one (t := t) a i p q hpq l,
          ← mergeEquiv_zero (m := m) a i p q hpq l]
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        exacts [Or.inr rfl, Or.inl rfl]
    · exfalso
      rcases (planeConstraint_eq_zero_iff pt v w colD D hTD hx hb _).1 h0 with e | e
      · exact z.2.1 (Sum.inr_injective e)
      · obtain ⟨e1, e2⟩ := e
        simp [constraintEnds] at e1 e2
        exact z.2.1 (e1.trans e2.symm)
  by_cases hr0 : r = 0
  · have h1 : blockSum pt v w col R ΦR (fun x => ψ' (planeParameter x)) T
        {Sum.inr p, Sum.inr q} u' = 0 := by
      by_contra hne
      obtain ⟨x, c, hx, hb, h0, hrc, -⟩ :=
        exists_point_of_blockSum_ne_zero pt v w col R ΦR _ hT hne
      obtain ⟨z, hz, rfl⟩ := honlyR x hx hb c h0
      refine hrc ?_
      rcases hz with e | e
      · rw [show z = zpq from Subtype.ext e, ← hr, hr0]
      · rw [show constraintRate pt v w col R T u' (Sum.inr z) = -r by
          simp [hr, constraintRate, planeConstraint, zpq, e], hr0, neg_zero]
    rw [h1, mul_zero]
    by_contra hne
    obtain ⟨x, c, hx, hb, h0, hrc, -⟩ :=
      exists_point_of_blockSum_ne_zero pt v w colD D ΦD _ hTD hne
    refine hrc ?_
    rcases honlyD x hx hb c h0 with rfl | rfl
    · rw [hrD, hr0, neg_zero]
    · rw [show constraintRate pt v w colD D TD u (Sum.inl (D.pair (Sum.inr l))) =
          -constraintRate pt v w colD D TD u (Sum.inl (Sum.inr l)) by
        simp [constraintRate, planeConstraint, planeDiff_pair], hrD, hr0, neg_zero, neg_zero]
  -- the crossings
  have hdR : ((planeSystem pt v w col R T).borderedMatrix
      (planeConstraint pt v w col R (Sum.inr zpq)) u').det ≠ 0 := by
    rw [← LineSystem.linear_direction]
    exact hr0
  obtain ⟨hlineR, hzR⟩ := LineSystem.onLine_crossing hdR
  have hlevel : xR (Sum.inl (Sum.inr q)) = xR (Sum.inl (Sum.inr p)) := by
    rw [← hxR] at hzR
    simpa [planeConstraint, sub_eq_zero, zpq] using hzR
  have hdiff : ∀ h k, planeDiff pt v w colD D (mergeEquiv a i p q hpq l (Sum.inl h)) k xD =
      planeDiff pt v w col R h k xR := fun h k =>
    planeDiff_merged_inl pt v w a i p q hpq l col hc R T h k hlevel
  have hleg : ∀ k, planeDiff pt v w colD D (Sum.inr l) k xD = 0 := fun k =>
    planeDiff_merged_leg pt v w a i p q hpq l col R T k xR
  have hlineD : (planeSystem pt v w colD D TD).OnLine u xD := by
    refine ⟨fun z => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := (mergeEquiv a i p q hpq l).surjective z
      rcases y with h | k
      · simp only [planeSystem_num, planeSystem_den, hDdef, TD, tailIn_mergeDiagram, mem_mergeTails,
          Sum.elim_inl]
        rw [← hDdef, hdiff, hdiff]
        have := hlineR.1 h
        simp only [planeSystem_num, planeSystem_den, ← hxR] at this
        exact this
      · simp only [planeSystem_num, planeSystem_den, hDdef, TD, tailIn_mergeDiagram_extra]
        rw [← hDdef, hleg, hleg, mul_zero]
    · rw [hxD, mergedConfiguration, SlopeSystem.affine_add_smul,
        norm_upShift _ _ _ _ _ (Nat.succ_pos m), mul_one]
      exact add_neg_cancel _
  have hzD : planeConstraint pt v w colD D (Sum.inl (Sum.inr l)) xD = 0 := hleg 2
  have hrl : constraintRate pt v w colD D TD u (Sum.inl (Sum.inr l)) ≠ 0 := by
    rw [hrD]
    exact neg_ne_zero.2 hr0
  by_cases hb : IsBlock pt v w col {Sum.inr p, Sum.inr q} xR
  swap
  · have h1 : blockSum pt v w col R ΦR (fun x => ψ' (planeParameter x)) T
        {Sum.inr p, Sum.inr q} u' = 0 := by
      by_contra hne
      obtain ⟨x, c, hx, hbx, h0, hrc, -⟩ :=
        exists_point_of_blockSum_ne_zero pt v w col R ΦR _ hT hne
      obtain ⟨z, hz, rfl⟩ := honlyR x hx hbx c h0
      have h0' : planeConstraint pt v w col R (Sum.inr zpq) x = 0 := by
        rcases hz with e | e
        · rwa [show zpq = z from Subtype.ext e.symm]
        · simp [planeConstraint, zpq, e] at h0 ⊢
          linarith
      rw [hxR, ← LineSystem.eq_crossing hdR hx h0'] at hb
      exact hb hbx
    rw [h1, mul_zero]
    by_contra hne
    obtain ⟨x, c, hx, hbx, h0, hrc, -⟩ :=
      exists_point_of_blockSum_ne_zero pt v w colD D ΦD _ hTD hne
    have h0' : planeConstraint pt v w colD D (Sum.inl (Sum.inr l)) x = 0 := by
      rcases honlyD x hx hbx c h0 with rfl | rfl
      · exact h0
      · simpa [planeConstraint, planeDiff_pair] using h0
    have hdD : ((planeSystem pt v w colD D TD).borderedMatrix
        (planeConstraint pt v w colD D (Sum.inl (Sum.inr l))) u).det ≠ 0 := by
      rwa [← LineSystem.linear_direction]
    have e : x = xD := (LineSystem.eq_crossing hdD hx h0').trans
      (LineSystem.eq_crossing hdD hlineD hzD).symm
    exact hb ((isBlock_mergedConfiguration pt v w a i p q hpq l col hc R T hlevel).1
      (by rw [← hxD, ← e]; exact hbx))
  have hbD := (isBlock_mergedConfiguration pt v w a i p q hpq l col hc R T hlevel).2 hb
  rw [blockSum_eq pt v w col R ΦR _ hT hlineR hb hzR hr0,
    blockSum_eq pt v w colD D ΦD _ hTD hlineD hbD hzD hrl]
  -- the signs on both sides
  have hneR : ∀ (sg : SignType), sg ≠ 0 → ¬∃ c, sideSigns (fun c => planeConstraint pt v w col R c xR)
      (constraintRate pt v w col R T u') sg c = 0 := by
    rintro sg hsg ⟨c, hcz⟩
    by_cases h0 : planeConstraint pt v w col R c xR = 0
    · obtain ⟨z, hz, rfl⟩ := honlyR xR hlineR hb c h0
      simp only [sideSigns, h0, if_true, mul_eq_zero, hsg, false_or, sign_eq_zero_iff] at hcz
      rcases hz with e | e
      · exact hr0 (by rw [hr, show zpq = z from Subtype.ext e.symm]; exact hcz)
      · refine hr0 ?_
        simp [hr, constraintRate, planeConstraint, zpq, e] at hcz ⊢
        linarith
    · simp [sideSigns, h0] at hcz
  have hneD : ∀ (sg : SignType), sg ≠ 0 → ¬∃ c, sideSigns (fun c => planeConstraint pt v w colD D c xD)
      (constraintRate pt v w colD D TD u) sg c = 0 := by
    rintro sg hsg ⟨c, hcz⟩
    by_cases h0 : planeConstraint pt v w colD D c xD = 0
    · simp only [sideSigns, h0, if_true, mul_eq_zero, hsg, false_or, sign_eq_zero_iff] at hcz
      rcases honlyD xD hlineD hbD c h0 with rfl | rfl
      · exact hrl hcz
      · refine hrl ?_
        simpa [constraintRate, planeConstraint, planeDiff_pair] using hcz
    · simp [sideSigns, h0] at hcz
  set σR := fun sg => sideSigns (fun c => planeConstraint pt v w col R c xR)
    (constraintRate pt v w col R T u') sg with hσR
  set σD := fun sg => sideSigns (fun c => planeConstraint pt v w colD D c xD)
    (constraintRate pt v w colD D TD u) sg with hσD
  set P := ∏ h ∈ T, ((SignType.sign (planeConstraint pt v w col R (Sum.inl h) xR) : SignType) : ℝ)
    with hP
  have hout : ∀ h, planeConstraint pt v w col R (Sum.inl h) xR ≠ 0 := fun h h0 => by
    obtain ⟨z, -, e⟩ := honlyR xR hlineR hb _ h0
    exact Sum.inl_ne_inr e
  have hFR : ∀ sg : SignType, sg ≠ 0 → orientedWeight col T ΦR (σR sg) =
      P * f (orderClass R col fun z => σR sg (Sum.inr z)) := fun sg hsg => by
    rw [orientedWeight, if_neg (hneR sg hsg), hP]
    congr 1
    refine Finset.prod_congr rfl fun h _ => ?_
    simp [hσR, sideSigns, hout h]
  -- the orders after the merging
  set hgt : Fin (m + 1) → ℝ := fun x => xD (Sum.inl (Sum.inr x)) with hhgt
  have hzval : ∀ z : LegPair colD, planeConstraint pt v w colD D (Sum.inr z) xD =
      hgt z.1.2 - hgt z.1.1 := fun z => by simp [planeConstraint, hgt]
  have hzne : ∀ z : LegPair colD, hgt z.1.2 - hgt z.1.1 ≠ 0 := fun z h0 => by
    rw [← hzval] at h0
    rcases honlyD xD hlineD hbD _ h0 with e | e <;> exact Sum.inr_ne_inl e
  set σ₀ : LegPair colD → SignType := fun z => SignType.sign (hgt z.1.2 - hgt z.1.1)
  have hσ₀ : ∀ sg, (fun z => σD sg (Sum.inr z)) = σ₀ := fun sg => by
    funext z
    simp [hσD, sideSigns, σ₀, hzval, hzne z]
  have hmerged : ∀ y, hgt (mergedLeg p q hpq l y) = xR (Sum.inl (Sum.inr y)) +
      -(planeSystem pt v w colD D TD).norm (mergePoint pt v w a p q hpq l col xR) := fun y => by
    simp only [hgt, hxD, mergedConfiguration, mergePoint, Pi.add_apply, Pi.smul_apply, upShift,
      smul_eq_mul, Sum.elim_inl, Sum.elim_inr, mul_one]
    congr 1
    rw [AffineMap.pi_apply, Sum.elim_inl]
    by_cases hy : y = q
    · subst hy
      simp [slotIndex, vertexOf, unmergeVertex, planePoint, mergedLeg_right, mergeLegs_symm, hlevel]
    · simp [slotIndex, vertexOf, unmergeVertex, planePoint, mergedLeg, hy]
  have hsplit : ∀ sg : SignType, sg ≠ 0 → ∀ z : LegPair col,
      mergedLeg p q hpq l z.1.1 ≠ mergedLeg p q hpq l z.1.2 → σR sg (Sum.inr z) =
        SignType.sign (hgt (mergedLeg p q hpq l z.1.2) - hgt (mergedLeg p q hpq l z.1.1)) := by
    intro sg _ z hz
    have hz' : planeConstraint pt v w col R (Sum.inr z) xR ≠ 0 := fun h0 => by
      obtain ⟨z', hz', e⟩ := honlyR xR hlineR hb _ h0
      obtain rfl := Sum.inr_injective e
      rcases hz' with e | e <;> simp [e, mergedLeg_left, mergedLeg_right] at hz
    simp only [hσR, sideSigns, hz', if_false, hmerged, add_sub_add_right_eq_sub]
    simp [planeConstraint]
  have hval : ∀ sg, ∀ z : LegPair col, z.1 = (p, q) ∨ z.1 = (q, p) →
      σR sg (Sum.inr z) = sg * SignType.sign (if z.1 = (p, q) then r else -r) := by
    intro sg z hz
    rcases hz with e | e
    · obtain rfl : z = zpq := Subtype.ext e
      simp [hσR, sideSigns, planeConstraint, zpq, hlevel, hr]
    · have : z.1 ≠ (p, q) := by rw [e]; simp [hpq.symm]
      rw [if_neg this]
      simp [hσR, sideSigns, planeConstraint, e, hlevel, hr, constraintRate, zpq]
  have hstu : ∀ s₁ s₂ : SignType, s₁ ≠ 0 → s₂ ≠ 0 → s₁ * SignType.sign r = 1 →
      s₂ * SignType.sign r = -1 → f (orderClass D colD σ₀) =
        f (orderClass R col fun z => σR s₁ (Sum.inr z)) -
          f (orderClass R col fun z => σR s₂ (Sum.inr z)) := by
    intro s₁ s₂ h₁ h₂ e₁ e₂
    rw [← map_sub]
    congr 1
    refine orderClass_mergeDiagram a i p q hpq l col hc R hgt (fun x y hxy hxy' e => ?_) σ₀
      (fun z => rfl) _ _ (hsplit s₁ h₁) (hsplit s₂ h₂) (fun z => ⟨fun e => ?_, fun e => ?_⟩)
      fun z => ⟨fun e => ?_, fun e => ?_⟩
    · exact hzne ⟨(x, y), hxy, hxy'⟩ (sub_eq_zero.2 e.symm)
    · rw [hval s₁ z (Or.inl e), if_pos e, e₁]
    · rw [hval s₁ z (Or.inr e), if_neg (by rw [e]; simp [hpq.symm]), Left.sign_neg, mul_neg, e₁]
      decide
    · rw [hval s₂ z (Or.inr e), if_neg (by rw [e]; simp [hpq.symm]), Left.sign_neg, mul_neg, e₂,
        neg_neg]
    · rw [hval s₂ z (Or.inl e), if_pos e, e₂]
      decide
  have hFD : ∀ sg : SignType, sg ≠ 0 → orientedWeight colD TD ΦD (σD sg) =
      ((sg * SignType.sign (-r) : SignType) : ℝ) * P * f (orderClass D colD σ₀) := fun sg hsg => by
    rw [orientedWeight, if_neg (hneD sg hsg)]
    change _ * f (orderClass D colD fun z => σD sg (Sum.inr z)) = _
    rw [hσ₀]
    congr 1
    simp only [TD, mergeTails]
    rw [Finset.prod_insert (fun h => ?_), Finset.prod_map, hP]
    · congr 1
      · simp [hσD, sideSigns, hzD, hrD]
      · refine Finset.prod_congr rfl fun h _ => ?_
        have e : planeConstraint pt v w colD D (Sum.inl (mergeEquiv a i p q hpq l (Sum.inl h))) xD =
            planeConstraint pt v w col R (Sum.inl h) xR := hdiff h 2
        simp [hσD, sideSigns, e, hout h]
    · obtain ⟨z, -, e⟩ := Finset.mem_map.1 h
      rw [← mergeEquiv_one (t := t) a i p q hpq l] at e
      exact Sum.inl_ne_inr ((mergeEquiv a i p q hpq l).injective e)
  have hψ : planeParameter xD = planeParameter xR := by
    funext k
    simp [planeParameter, hxD, mergedConfiguration, mergePoint, upShift]
  simp only [pointJump, hψ, jump, ← mul_assoc]
  congr 1
  change orientedWeight colD TD ΦD (σD 1) - orientedWeight colD TD ΦD (σD (-1)) =
    -2 * (orientedWeight col T ΦR (σR 1) - orientedWeight col T ΦR (σR (-1)))
  rw [hFR 1 (by decide), hFR (-1) (by decide), hFD 1 (by decide), hFD (-1) (by decide)]
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · rw [hstu (-1) 1 (by decide) (by decide) (by rw [sign_neg hneg]; decide)
      (by rw [sign_neg hneg]; decide), sign_pos (neg_pos.2 hneg)]
    simp
    ring
  · rw [hstu 1 (-1) (by decide) (by decide) (by rw [sign_pos hpos]; decide)
      (by rw [sign_pos hpos]; decide), sign_neg (neg_neg_iff_pos.2 hpos)]
    simp
    ring

theorem integral_edge_density :
    ∫ x : Fin 2 → ℝ, hemisphereDensity (x 1) (x 0) = 1 / 2 := by
  rw [← integral_hemisphereDensity,
    ← (volume_preserving_finTwoArrow ℝ).integral_comp' fun q : ℝ × ℝ =>
      hemisphereDensity q.1 q.2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [hemisphereDensity, MeasurableEquiv.finTwoArrow]
  ring_nf

include hc in
/-- **The block at a vertex and its leg is minus the block at the two merged legs.** -/
theorem blockValue_mergeDiagram (hT : R.IsEdgeDirection T) :
    blockValue pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
        (orderWeight (mergeDiagram a i p q hpq l R) (mergeCol p q hpq l col) f)
        (fun x => ψ' (planeParameter x)) (mergeTails a i p q hpq l T) {Sum.inl a, Sum.inr l} =
      -blockValue pt v w col R (orderWeight R col f) (fun x => ψ' (planeParameter x)) T
        {Sum.inr p, Sum.inr q} := by
  set e := mergeEquiv (t := t) a i p q hpq l with he
  set E := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : HalfEdge (Fin t) (Fin (m + 2)) ⊕ Fin 2 => ℝ) with hE
  have hEmp : MeasurePreserving E volume volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).symm _).trans
      (volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ)
  set G := fun u => slopeProduct R T u * blockSum pt v w col R (orderWeight R col f)
    (fun x => ψ' (planeParameter x)) T {Sum.inr p, Sum.inr q} u
  have hEval : ∀ u, (E u).1 = (fun h => u (e (Sum.inl h))) ∧ (E u).2 = fun k => u (e (Sum.inr k)) :=
    fun u => by constructor <;> funext k <;> rfl
  have key : ∀ u, slopeProduct (mergeDiagram a i p q hpq l R) (mergeTails a i p q hpq l T) u *
      blockSum pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
        (orderWeight (mergeDiagram a i p q hpq l R) (mergeCol p q hpq l col) f)
        (fun x => ψ' (planeParameter x)) (mergeTails a i p q hpq l T) {Sum.inl a, Sum.inr l} u =
      -2 * (G (E u).1 * hemisphereDensity ((E u).2 1) ((E u).2 0)) := fun u => by
    obtain ⟨h1, h2⟩ := hEval u
    rw [blockSum_mergeDiagram pt v w a i p q hpq l col hc R T ψ' f hT, h1, h2]
    simp only [G, slopeProduct, mergeTails]
    rw [Finset.prod_insert (fun h => ?_), Finset.prod_map]
    · simp only [Function.Embedding.coeFn_mk, mergeDiagram_pair, mergeDiagram_pair_leg, he,
        mergeEquiv_zero, mergeEquiv_one]
      ring
    · obtain ⟨z, -, e'⟩ := Finset.mem_map.1 h
      rw [← mergeEquiv_one (t := t) a i p q hpq l] at e'
      exact Sum.inl_ne_inr ((mergeEquiv a i p q hpq l).injective e')
  rw [blockValue, blockValue]
  simp only [key]
  rw [integral_const_mul, hEmp.integral_comp' fun z => G z.1 * hemisphereDensity (z.2 1) (z.2 0),
    Measure.volume_eq_prod, integral_prod_mul (f := G)
      (g := fun x : Fin 2 → ℝ => hemisphereDensity (x 1) (x 0)), integral_edge_density]
  simp only [G]
  ring

end Jacobi.Strands

end
