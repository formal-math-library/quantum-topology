/-
The line systems of a diagram before and after two legs are merged at a vertex.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Merge
import Canon.Lemmas.Jacobi.Strands.Plane.Blocks
import Canon.Lemmas.Jacobi.Strands.Sweep.Frame

/-!
# The systems before and after merging two legs

A configuration before the merging with the two legs at one height gives one after it with the new
vertex on its leg.  The rate of the height of the vertex over the leg is minus the rate of the
height of the second merged leg over the first: in coordinates adapted to the collapse the two
matrices agree outside an exchange of four columns.

## Main definitions

* `Jacobi.Strands.unmergeVertex`, `Jacobi.Strands.mergePoint`: the configurations.
* `Jacobi.Strands.mergeTails`: the tails after the merging.

## Main results

* `Jacobi.Strands.det_merge`: the determinants.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

/-- A determinant with a unit column and a unit row. -/
theorem det_eq_of_unit_col_row {I : Type*} [Fintype I] [DecidableEq I] (M M' : Matrix I I ℝ)
    {r p c q : I} (hcol : ∀ i, M i p = if i = r then 1 else 0)
    (hcol' : ∀ i, M' i p = if i = r then 1 else 0) (hrow : ∀ j, M c j = if j = q then 1 else 0)
    (hrow' : ∀ j, M' c j = if j = q then 1 else 0)
    (h : ∀ i j, i ≠ r → i ≠ c → j ≠ q → M i j = M' i j) : M.det = M'.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  by_cases hp : σ p = r
  · by_cases hq : σ q = c
    · refine Finset.prod_congr rfl fun j _ => ?_
      rcases eq_or_ne j p with rfl | hjp
      · rw [hcol, hcol']
      rcases eq_or_ne j q with rfl | hjq
      · rw [hq, hrow, hrow']
      exact h _ _ (fun e => hjp (σ.injective (e.trans hp.symm)))
        (fun e => hjq (σ.injective (e.trans hq.symm))) hjq
    · have hz : σ.symm c ≠ q := fun e => hq (by rw [← e, Equiv.apply_symm_apply])
      rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm c)),
        Finset.prod_eq_zero (Finset.mem_univ (σ.symm c))] <;>
        simp [hrow, hrow', hz]
  · rw [Finset.prod_eq_zero (Finset.mem_univ p), Finset.prod_eq_zero (Finset.mem_univ p)] <;>
      simp [hcol, hcol', hp]

variable {t m n : ℕ} (pt v w : Feet n) (a : Fin (t + 1)) (i : Fin 3) (p q : Fin (m + 2))
  (hpq : p ≠ q) (l : Fin (m + 1)) (col : Fin (m + 2) → Fin n) (R : Diagram (Fin t) (Fin (m + 2)))

/-- The vertex before the merging at the point of a vertex, the first leg for the merged ones. -/
def unmergeVertex : Fin (t + 1) ⊕ Fin (m + 1) → Fin t ⊕ Fin (m + 2) :=
  Sum.elim (Fin.insertNth a (Sum.inr p) Sum.inl) fun x =>
    Sum.inr ((mergeLegs p q hpq l).symm x).1

/-- The point of the second merged leg is that of the first. -/
def pairRep (b : Fin t ⊕ Fin (m + 2)) : Fin t ⊕ Fin (m + 2) :=
  if b = Sum.inr q then Sum.inr p else b

theorem unmergeVertex_ne (b : Fin (t + 1) ⊕ Fin (m + 1)) :
    unmergeVertex a p q hpq l b ≠ Sum.inr q := by
  rcases b with c | x
  · rcases Fin.eq_self_or_eq_succAbove a c with rfl | ⟨c, rfl⟩ <;> simp [unmergeVertex, hpq]
  · simp [unmergeVertex, ((mergeLegs p q hpq l).symm x).2]

theorem unmergeVertex_mergeVertex (b : Fin t ⊕ Fin (m + 2)) :
    unmergeVertex a p q hpq l (mergeVertex a p q hpq l b) = pairRep p q b := by
  rcases b with c | x
  · simp [unmergeVertex, mergeVertex, pairRep]
  · by_cases hx : x = q
    · simp [unmergeVertex, mergeVertex, pairRep, hx]
    by_cases hx' : x = p
    · simp [unmergeVertex, mergeVertex, pairRep, hx', hpq]
    · simp [unmergeVertex, mergeVertex, pairRep, hx, hx']

/-- Only the vertex and its leg go to one point. -/
theorem unmergeVertex_eq_iff {b b' : Fin (t + 1) ⊕ Fin (m + 1)} :
    unmergeVertex a p q hpq l b = unmergeVertex a p q hpq l b' ↔
      b = b' ∨ b ∈ ({Sum.inl a, Sum.inr l} : Finset (Fin (t + 1) ⊕ Fin (m + 1))) ∧
        b' ∈ ({Sum.inl a, Sum.inr l} : Finset (Fin (t + 1) ⊕ Fin (m + 1))) := by
  have hl : ∀ x, ((mergeLegs p q hpq l).symm x).1 = p ↔ x = l := fun x => by
    refine ⟨fun h => (mergeLegs p q hpq l).symm.injective
      (Subtype.ext ?_), fun h => by rw [h, mergeLegs_symm]⟩
    rw [h, mergeLegs_symm]
  rcases b with c | x <;> rcases b' with c' | x'
  · rcases Fin.eq_self_or_eq_succAbove a c with hc | ⟨d, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove a c' with hc' | ⟨d', rfl⟩ <;>
      simp_all [unmergeVertex, Fin.succAbove_ne]
  · rcases Fin.eq_self_or_eq_succAbove a c with rfl | ⟨c, rfl⟩ <;>
      simp [unmergeVertex, Fin.succAbove_ne, hl, eq_comm (a := p)]
  · rcases Fin.eq_self_or_eq_succAbove a c' with rfl | ⟨c', rfl⟩ <;>
      simp [unmergeVertex, Fin.succAbove_ne, hl]
  · simp only [unmergeVertex, Sum.elim_inr, Sum.inr.injEq, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, false_or]
    exact ⟨fun h => Or.inl ((mergeLegs p q hpq l).symm.injective (Subtype.ext h)),
      fun h => by rcases h with rfl | ⟨rfl, rfl⟩ <;> rfl⟩

/-- The configuration after the merging of one before it. -/
def mergePoint : PlaneCoord t (m + 2) →ᵃ[ℝ] PlaneCoord (t + 1) (m + 1) :=
  AffineMap.pi (Sum.elim
    (fun z => planePoint pt v w col (unmergeVertex a p q hpq l (vertexOf z)) (slotIndex z))
    fun k => planeCoordinate (Sum.inr k))

theorem planePoint_comp_mergePoint (b : Fin (t + 1) ⊕ Fin (m + 1)) (k : Fin 3) :
    (planePoint pt v w (mergeCol p q hpq l col) b k).comp (mergePoint pt v w a p q hpq l col) =
      planePoint pt v w col (unmergeVertex a p q hpq l b) k := by
  ext y
  rcases b with c | x
  · simp [planePoint, mergePoint, slotIndex, vertexOf]
  · fin_cases k <;>
      simp [planePoint, footMap, mergePoint, slotIndex, vertexOf, unmergeVertex, mergeCol]

theorem planeDiff_comp_mergePoint (h : HalfEdge (Fin t) (Fin (m + 2))) (k : Fin 3) :
    (planeDiff pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
        (mergeEquiv a i p q hpq l (Sum.inl h)) k).comp (mergePoint pt v w a p q hpq l col) =
      planePoint pt v w col (pairRep p q (vertexOf (R.pair h))) k -
        planePoint pt v w col (pairRep p q (vertexOf h)) k := by
  rw [planeDiff, mergeDiagram_pair, vertexOf_mergeEquiv, vertexOf_mergeEquiv,
    ← unmergeVertex_mergeVertex a p q hpq l, ← unmergeVertex_mergeVertex a p q hpq l,
    ← planePoint_comp_mergePoint, ← planePoint_comp_mergePoint]
  rfl

/-- The edge from the leg to the new vertex. -/
theorem planeDiff_leg_comp_mergePoint (k : Fin 3) :
    (planeDiff pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R) (Sum.inr l) k).comp
        (mergePoint pt v w a p q hpq l col) = 0 := by
  have e : ∀ b, (planePoint pt v w (mergeCol p q hpq l col) b k).comp
      (mergePoint pt v w a p q hpq l col) = planePoint pt v w col (unmergeVertex a p q hpq l b) k :=
    fun b => planePoint_comp_mergePoint pt v w a p q hpq l col b k
  ext y
  simp [planeDiff, mergeDiagram_pair_leg, vertexOf, ← AffineMap.comp_apply, e,
    unmergeVertex, mergeLegs_symm]

variable {col} (hc : col p = col q)

include hc in
theorem planePoint_pairRep {y : PlaneCoord t (m + 2)}
    (hy : y (Sum.inl (Sum.inr q)) = y (Sum.inl (Sum.inr p))) (b : Fin t ⊕ Fin (m + 2))
    (k : Fin 3) : planePoint pt v w col (pairRep p q b) k y = planePoint pt v w col b k y ∧
      (planePoint pt v w col (pairRep p q b) k).linear y = (planePoint pt v w col b k).linear y := by
  by_cases hb : b = Sum.inr q
  · subst hb
    rw [pairRep, if_pos rfl]
    fin_cases k <;> simp [planePoint, footMap, planeCoordinate, hc, hy]
  · simp [pairRep, hb]

variable (T : Finset (HalfEdge (Fin t) (Fin (m + 2))))

/-- The tails after the merging: the old ones and the leg of the new edge. -/
def mergeTails : Finset (HalfEdge (Fin (t + 1)) (Fin (m + 1))) :=
  insert (Sum.inr l) (T.map ⟨fun h => mergeEquiv a i p q hpq l (Sum.inl h),
    (mergeEquiv a i p q hpq l).injective.comp Sum.inl_injective⟩)

theorem mem_mergeTails (x : HalfEdge (Fin t) (Fin (m + 2)) ⊕ Fin 2) :
    mergeEquiv a i p q hpq l x ∈ mergeTails a i p q hpq l T ↔
      Sum.elim (· ∈ T) (· = 1) x := by
  rcases x with h | k
  · have : mergeEquiv a i p q hpq l (Sum.inl h) ≠ Sum.inr l := by
      rw [← mergeEquiv_one (t := t) a i p q hpq l]
      simp
    simp [mergeTails, this]
  · rw [mergeTails, ← mergeEquiv_one (t := t) a i p q hpq l]
    simp

theorem isEdgeDirection_mergeTails {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))}
    (hT : R.IsEdgeDirection T) :
    (mergeDiagram a i p q hpq l R).IsEdgeDirection (mergeTails a i p q hpq l T) := by
  intro z
  obtain ⟨x, rfl⟩ := (mergeEquiv a i p q hpq l).surjective z
  rcases x with h | k
  · rw [mergeDiagram_pair, mem_mergeTails, mem_mergeTails]
    exact hT h
  · have e : (mergeDiagram a i p q hpq l R).pair (mergeEquiv a i p q hpq l (Sum.inr k)) =
        mergeEquiv a i p q hpq l (Sum.inr (Equiv.swap 0 1 k)) := by
      simp [mergeDiagram, Diagram.ofPerm]
    rw [e, mem_mergeTails, mem_mergeTails]
    fin_cases k <;> simp

theorem tailIn_mergeDiagram (h : HalfEdge (Fin t) (Fin (m + 2))) :
    tailIn (mergeDiagram a i p q hpq l R) (mergeTails a i p q hpq l T)
        (mergeEquiv a i p q hpq l (Sum.inl h)) =
      mergeEquiv a i p q hpq l (Sum.inl (tailIn R T h)) := by
  simp only [tailIn, mem_mergeTails, Sum.elim_inl, mergeDiagram_pair]
  split_ifs <;> rfl

theorem tailIn_mergeDiagram_extra (k : Fin 2) :
    tailIn (mergeDiagram a i p q hpq l R) (mergeTails a i p q hpq l T)
        (mergeEquiv a i p q hpq l (Sum.inr k)) = Sum.inr l := by
  simp only [tailIn, mem_mergeTails, Sum.elim_inr]
  fin_cases k
  · rw [if_neg (by simp), ← mergeEquiv_one (t := t) a i p q hpq l]
    simp [mergeDiagram, Diagram.ofPerm]
  · simp [mergeEquiv_one]

section Det

/-- The indices after the merging by those before it and two more. -/
def mergeIndex : LineIndex (HalfEdge (Fin t) (Fin (m + 2))) ⊕ Fin 2 ≃
    LineIndex (HalfEdge (Fin (t + 1)) (Fin (m + 1))) :=
  ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
    (Equiv.sumAssoc _ _ _).symm)).trans (Equiv.sumCongr (mergeEquiv a i p q hpq l) (Equiv.refl _))

theorem mergeIndex_inl_inl (h : HalfEdge (Fin t) (Fin (m + 2))) :
    mergeIndex a i p q hpq l (Sum.inl (Sum.inl h)) =
      Sum.inl (mergeEquiv a i p q hpq l (Sum.inl h)) := rfl

theorem mergeIndex_inl_inr (k : Fin 2) :
    mergeIndex (t := t) (m := m) a i p q hpq l (Sum.inl (Sum.inr k)) = Sum.inr k := rfl

theorem mergeIndex_inr (k : Fin 2) :
    mergeIndex a i p q hpq l (Sum.inr k) =
      Sum.inl (mergeEquiv (t := t) a i p q hpq l (Sum.inr k)) := rfl

/-- The columns after the merging, the slots of the vertex in the order of the coordinates. -/
def mergeColumn : LineIndex (HalfEdge (Fin t) (Fin (m + 2))) ⊕ Fin 2 ≃
    LineIndex (HalfEdge (Fin (t + 1)) (Fin (m + 1))) :=
  (mergeIndex a i p q hpq l).trans
    (Equiv.sumCongr (Invariance.slotShift a (-i)) (Equiv.refl _))

theorem sign_slotShift {s : ℕ} (c : Fin t) (j : Fin 3) :
    Equiv.Perm.sign (Invariance.slotShift c j : Equiv.Perm (HalfEdge (Fin t) (Fin s))) = 1 := by
  rw [Invariance.slotShift_eq]
  split_ifs with h
  · simp
  · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simpa using Ne.symm (neg_ne_zero.2 h)),
      Equiv.Perm.sign_swap (by simpa using Ne.symm h)]
    simp

theorem mergeColumn_left : mergeColumn a i p q hpq l (Sum.inl (Sum.inl (Sum.inr p))) =
    Sum.inl (Sum.inl ((a : Fin (t + 1)), (2 : Fin 3))) := by
  simp [mergeColumn, mergeIndex_inl_inl, mergeEquiv_left, Invariance.slotShift_self]

theorem mergeColumn_right : mergeColumn a i p q hpq l (Sum.inl (Sum.inl (Sum.inr q))) =
    Sum.inl (Sum.inl ((a : Fin (t + 1)), (1 : Fin 3))) := by
  simp [mergeColumn, mergeIndex_inl_inl, mergeEquiv_right, Invariance.slotShift_self]

theorem mergeColumn_zero : mergeColumn (t := t) (m := m) a i p q hpq l (Sum.inr 0) =
    Sum.inl (Sum.inl (a, 0)) := by
  simp [mergeColumn, mergeIndex_inr, mergeEquiv_zero, Invariance.slotShift_self]

theorem mergeColumn_one : mergeColumn (t := t) (m := m) a i p q hpq l (Sum.inr 1) =
    Sum.inl (Sum.inr l) := by
  simp [mergeColumn, mergeIndex_inr, mergeEquiv_one, Invariance.slotShift]

variable (col)

/-- Configurations adapted to the collapse. -/
def mergeBasis : LineIndex (HalfEdge (Fin t) (Fin (m + 2))) ⊕ Fin 2 → PlaneCoord (t + 1) (m + 1) :=
  Sum.elim
    (fun k => if k = Sum.inl (Sum.inr p) then Pi.single (Sum.inl (Sum.inl (a, 2))) 1
      else if k = Sum.inl (Sum.inr q) then Pi.single (Sum.inl (Sum.inl (a, 1))) 1
      else (mergePoint pt v w a p q hpq l col).linear (Pi.single k 1))
    ![Pi.single (Sum.inl (Sum.inl (a, 0))) 1, upShift (t + 1) (m + 1)]

/-- The adapted configurations have determinant one. -/
theorem det_mergeBasis :
    (Matrix.of fun k j => mergeBasis pt v w a p q hpq l col j
      (mergeColumn a i p q hpq l k)).det = 1 := by
  set K := Matrix.of fun k j => mergeBasis pt v w a p q hpq l col j (mergeColumn a i p q hpq l k)
  set P : LineIndex (HalfEdge (Fin t) (Fin (m + 2))) ⊕ Fin 2 → Prop :=
    Sum.elim (fun k => k.isRight) (· = 1) with hP
  have hκ : ∀ h : HalfEdge (Fin t) (Fin (m + 2)), h ≠ Sum.inr p → h ≠ Sum.inr q →
      Invariance.slotShift a (-i) (mergeEquiv a i p q hpq l (Sum.inl h)) =
        mergeEquiv a i p q hpq l (Sum.inl h) := fun h h1 h2 => by
    rcases h with ⟨x, j⟩ | x
    · rw [mergeEquiv_inl_inl, Invariance.slotShift_of_ne (Fin.succAbove_ne a x)]
    · rw [mergeEquiv_of_ne a i p q hpq l (fun e => h2 (by rw [e])) (fun e => h1 (by rw [e]))]
      simp [Invariance.slotShift]
  have hsl : ∀ h : HalfEdge (Fin t) (Fin (m + 2)), h ≠ Sum.inr p → h ≠ Sum.inr q →
      slotIndex (mergeEquiv a i p q hpq l (Sum.inl h)) = slotIndex h ∧
      unmergeVertex a p q hpq l (vertexOf (mergeEquiv a i p q hpq l (Sum.inl h))) = vertexOf h :=
    fun h h1 h2 => by
    refine ⟨?_, ?_⟩
    · rcases h with ⟨x, j⟩ | x
      · rw [mergeEquiv_inl_inl]; rfl
      · rw [mergeEquiv_of_ne a i p q hpq l (fun e => h2 (by rw [e])) (fun e => h1 (by rw [e]))]
        rfl
    · rw [vertexOf_mergeEquiv, unmergeVertex_mergeVertex, pairRep, if_neg]
      rcases h with ⟨x, j⟩ | x
      · exact Sum.inl_ne_inr
      · exact fun e => h2 (congrArg Sum.inr (Sum.inr_injective e))
  have key : ∀ k j, ¬P j → K k j = if k = j then 1 else 0 := by
    intro k j hj
    rcases j with (h | b) | b
    · by_cases h1 : h = Sum.inr p
      · subst h1
        have e := mergeColumn_left (t := t) a i p q hpq l
        simp [K, mergeBasis, Pi.single_apply, ← e, (mergeColumn a i p q hpq l).injective.eq_iff]
      by_cases h2 : h = Sum.inr q
      · subst h2
        have e := mergeColumn_right (t := t) a i p q hpq l
        simp [K, mergeBasis, hpq.symm, Pi.single_apply, ← e,
          (mergeColumn a i p q hpq l).injective.eq_iff]
      simp only [K, Matrix.of_apply, mergeBasis, Sum.elim_inl, Sum.inl.injEq, h1, h2, if_false]
      simp only [mergePoint, AffineMap.pi_linear, LinearMap.pi_apply]
      rcases k with (g | b) | b
      · by_cases g1 : g = Sum.inr p
        · subst g1
          simp [mergeColumn_left, slotIndex, vertexOf, unmergeVertex,
            planePoint, planeCoordinate, Ne.symm h1]
        by_cases g2 : g = Sum.inr q
        · subst g2
          simp [mergeColumn_right, slotIndex, vertexOf, unmergeVertex,
            planePoint, footMap, planeCoordinate, Ne.symm h2]
        obtain ⟨f1, f2⟩ := hsl g g1 g2
        simp only [mergeColumn, Equiv.trans_apply, mergeIndex_inl_inl, Equiv.sumCongr_apply,
          Sum.map_inl, hκ g g1 g2, Sum.elim_inl, f1, f2]
        rw [linear_planePoint_slot, Pi.single_apply]
        simp
      · simp [mergeColumn, mergeIndex_inl_inr, planeCoordinate]
      · fin_cases b
        · simp [mergeColumn_zero, slotIndex, vertexOf, unmergeVertex,
            planePoint, footMap, planeCoordinate]
        · simp [mergeColumn_one, slotIndex,
            vertexOf, unmergeVertex, planePoint, planeCoordinate, mergeLegs_symm,
            Ne.symm h1]
    · exact absurd rfl hj
    · obtain rfl : b = 0 := by
        have : b ≠ 1 := hj
        omega
      have e := mergeColumn_zero (t := t) a i p q hpq l
      simp [K, mergeBasis, Pi.single_apply, ← e, (mergeColumn a i p q hpq l).injective.eq_iff]
  have hPP : ∀ k j, P k → P j → K k j = if k = j then 1 else 0 := by
    intro k j hk hj
    rcases k with (h | b) | b
    · exact absurd hk (by simp [hP])
    · rcases j with (h | b') | b'
      · exact absurd hj (by simp [hP])
      · simp [K, mergeBasis, mergeColumn, mergeIndex_inl_inr, mergePoint, AffineMap.pi_linear,
          planeCoordinate, Pi.single_apply]
      · obtain rfl : b' = 1 := hj
        simp [K, mergeBasis, mergeColumn, mergeIndex_inl_inr, upShift]
    · obtain rfl : b = 1 := hk
      have e := mergeColumn_one (t := t) a i p q hpq l
      rcases j with (h | b') | b'
      · exact absurd hj (by simp [hP])
      · simp [K, mergeBasis, e, mergePoint, AffineMap.pi_linear, slotIndex, vertexOf, unmergeVertex,
          planePoint, planeCoordinate]
      · obtain rfl : b' = 1 := hj
        simp [K, mergeBasis, e, upShift]
  rw [Matrix.twoBlockTriangular_det' K P fun k hk j hj => ?_,
    show K.toSquareBlockProp P = 1 from ?_, show (K.toSquareBlockProp fun k => ¬P k) = 1 from ?_,
    Matrix.det_one, Matrix.det_one, one_mul]
  · ext x y
    simp [Matrix.toSquareBlockProp, key _ _ y.2, Matrix.one_apply, Subtype.ext_iff]
  · ext x y
    simp [Matrix.toSquareBlockProp, hPP _ _ x.2 y.2, Matrix.one_apply, Subtype.ext_iff]
  · rw [key k j hj, if_neg]
    rintro rfl
    exact hj hk

theorem linear_leg_slot (k j : Fin 3) :
    (planeDiff pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R) (Sum.inr l) k).linear
      (Pi.single (Sum.inl (Sum.inl (a, j))) 1) = if k = j then 1 else 0 := by
  simp only [planeDiff, mergeDiagram_pair_leg, AffineMap.sub_linear, LinearMap.sub_apply]
  fin_cases k <;>
    simp [planePoint, footMap, vertexOf, planeCoordinate, Pi.single_apply]

include hc in
/-- The differences before and after the merging agree where the merged legs move together. -/
theorem linear_planeDiff_mergePoint (h : HalfEdge (Fin t) (Fin (m + 2))) (k : Fin 3)
    {y : PlaneCoord t (m + 2)} (hy : y (Sum.inl (Sum.inr q)) = y (Sum.inl (Sum.inr p))) :
    (planeDiff pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
        (mergeEquiv a i p q hpq l (Sum.inl h)) k).linear
      ((mergePoint pt v w a p q hpq l col).linear y) = (planeDiff pt v w col R h k).linear y := by
  rw [← LinearMap.comp_apply, ← AffineMap.comp_linear, planeDiff_comp_mergePoint]
  simp [planeDiff, (planePoint_pairRep pt v w p q hc hy _ _).2]

include hc in
/-- **The determinants.**  The rate of the vertex over its leg is minus that of `q` over `p`. -/
theorem det_merge (z : LegPair col) (hz : z.1 = (p, q))
    (u : HalfEdge (Fin (t + 1)) (Fin (m + 1)) → ℝ) :
    ((planeSystem pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
        (mergeTails a i p q hpq l T)).borderedMatrix
      (planeConstraint pt v w (mergeCol p q hpq l col) (mergeDiagram a i p q hpq l R)
        (Sum.inl (Sum.inr l))) u).det =
      -((planeSystem pt v w col R T).borderedMatrix (planeConstraint pt v w col R (Sum.inr z))
        fun h => u (mergeEquiv a i p q hpq l (Sum.inl h))).det := by
  set D := mergeDiagram a i p q hpq l R with hD
  set L := planeSystem pt v w (mergeCol p q hpq l col) D (mergeTails a i p q hpq l T) with hL
  set c := planeConstraint pt v w (mergeCol p q hpq l col) D (Sum.inl (Sum.inr l)) with hcdef
  set M := L.borderedMatrix c u with hM
  set u' := fun h => u (mergeEquiv a i p q hpq l (Sum.inl h))
  set MR := (planeSystem pt v w col R T).borderedMatrix (planeConstraint pt v w col R (Sum.inr z)) u'
    with hMR
  set κ := mergeIndex (t := t) (m := m) a i p q hpq l with hκ
  set κc := mergeColumn (t := t) (m := m) a i p q hpq l with hκc
  set J₀ : LineIndex (HalfEdge (Fin t) (Fin (m + 2))) ⊕ Fin 2 := Sum.inr 0
  set J₁ : LineIndex (HalfEdge (Fin t) (Fin (m + 2))) ⊕ Fin 2 := Sum.inr 1
  set P : LineIndex (HalfEdge (Fin t) (Fin (m + 2))) := Sum.inl (Sum.inr p)
  set Q : LineIndex (HalfEdge (Fin t) (Fin (m + 2))) := Sum.inl (Sum.inr q)
  have hPQ : P ≠ Q := by simp [P, Q, hpq]
  set ρ : Equiv.Perm (LineIndex (HalfEdge (Fin t) (Fin (m + 2))) ⊕ Fin 2) :=
    Equiv.swap (Sum.inl P) J₁ * Equiv.swap J₁ J₀ * Equiv.swap J₀ (Sum.inl Q) with hρ
  have hsign : ((Equiv.Perm.sign ρ : ℤ) : ℝ) = -1 := by
    rw [hρ, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simp [J₁]),
      Equiv.Perm.sign_swap (by simp [J₀, J₁]), Equiv.Perm.sign_swap (by simp [J₀])]
    simp
  set K := Matrix.of fun k j => mergeBasis pt v w a p q hpq l col j (κc k) with hK
  set B := ((M.submatrix κ κc) * K).submatrix id ρ with hB
  have hdetM : M.det = -B.det := by
    rw [hB, Matrix.det_permute', hsign, Matrix.det_mul, det_mergeBasis, mul_one, neg_one_mul,
      neg_neg]
    have e : M.submatrix κ κc = (M.submatrix id
        (Equiv.sumCongr (Invariance.slotShift a (-i)) (Equiv.refl _))).submatrix κ κ := rfl
    rw [e, Matrix.det_submatrix_equiv_self, Matrix.det_permute', Equiv.Perm.sign_sumCongr,
      sign_slotShift]
    simp
  set W := fun j => mergeBasis pt v w a p q hpq l col (ρ j) with hW
  have hBe : ∀ k j, B k j = M.mulVec (W j) (κ k) := fun k j => by
    simp only [hB, Matrix.submatrix_apply, id, Matrix.mul_apply, hK, Matrix.of_apply,
      Matrix.mulVec, dotProduct, hW]
    exact κc.sum_comp fun z => M (κ k) z * mergeBasis pt v w a p q hpq l col (ρ j) z
  have hWP : W (Sum.inl P) = upShift (t + 1) (m + 1) := by
    simp [hW, hρ, mergeBasis, Equiv.swap_apply_def, J₀, J₁, hPQ]
  have hWQ : W (Sum.inl Q) = Pi.single (Sum.inl (Sum.inl (a, 2))) 1 := by
    simp [hW, hρ, mergeBasis, Equiv.swap_apply_def, J₀, J₁, P, Q]
  have hW₀ : W J₀ = Pi.single (Sum.inl (Sum.inl (a, 1))) 1 := by
    simp [hW, hρ, mergeBasis, Equiv.swap_apply_def, J₀, J₁, P, Q, hpq.symm]
  have hW₁ : W J₁ = Pi.single (Sum.inl (Sum.inl (a, 0))) 1 := by
    simp [hW, hρ, mergeBasis, Equiv.swap_apply_def, J₀, J₁, P, Q]
  have hWother : ∀ j, j ≠ P → j ≠ Q →
      W (Sum.inl j) = (mergePoint pt v w a p q hpq l col).linear (Pi.single j 1) := fun j h1 h2 => by
    have h1' : ¬j = Sum.inl (Sum.inr p) := h1
    have h2' : ¬j = Sum.inl (Sum.inr q) := h2
    simp [hW, hρ, mergeBasis, Equiv.swap_apply_def, J₀, J₁, P, Q, h1', h2']
  -- the rows
  have hrow : ∀ (h : HalfEdge (Fin t) (Fin (m + 2))) x, M.mulVec x (κ (Sum.inl (Sum.inl h))) =
      (planeDiff pt v w (mergeCol p q hpq l col) D (mergeEquiv a i p q hpq l (Sum.inl (tailIn R T h)))
        (if h ∈ T then 0 else 1)).linear x - u' h *
      (planeDiff pt v w (mergeCol p q hpq l col) D (mergeEquiv a i p q hpq l (Sum.inl (tailIn R T h)))
        2).linear x := fun h x => by
    rw [hM, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
    simp [hκ, mergeIndex_inl_inl, LineSystem.bordered, LineSystem.extendSlopes, hL, hD,
      planeSystem, tailIn_mergeDiagram, mem_mergeTails, u']
  have hnorm : ∀ x, M.mulVec x (κ (Sum.inl (Sum.inr 0))) = L.norm.linear x := fun x => by
    rw [hM, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
    simp [hκ, mergeIndex_inl_inr, LineSystem.bordered, LineSystem.extendSlopes]
  have hcrow : ∀ x, M.mulVec x (κ (Sum.inl (Sum.inr 1))) =
      (planeDiff pt v w (mergeCol p q hpq l col) D (Sum.inr l) 2).linear x := fun x => by
    rw [hM, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
    simp [hκ, mergeIndex_inl_inr, LineSystem.bordered, LineSystem.extendSlopes, hcdef,
      planeConstraint]
  have hextra : ∀ (r : Fin 2) x, M.mulVec x (κ (Sum.inr r)) =
      (planeDiff pt v w (mergeCol p q hpq l col) D (Sum.inr l) (if r = 1 then 0 else 1)).linear x -
        u (mergeEquiv a i p q hpq l (Sum.inr r)) *
        (planeDiff pt v w (mergeCol p q hpq l col) D (Sum.inr l) 2).linear x := fun r x => by
    rw [hM, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
    simp [hκ, mergeIndex_inr, LineSystem.bordered, LineSystem.extendSlopes, hL, hD,
      planeSystem, tailIn_mergeDiagram_extra, mem_mergeTails]
  have hzero : ∀ k x, (planeDiff pt v w (mergeCol p q hpq l col) D (Sum.inr l) k).linear
      ((mergePoint pt v w a p q hpq l col).linear x) = 0 := fun k x => by
    rw [← LinearMap.comp_apply, ← AffineMap.comp_linear, hD, planeDiff_leg_comp_mergePoint]
    rfl
  have hup := fun h k => linear_planeDiff_upShift pt v w (mergeCol p q hpq l col) D h k
  -- the corner
  have h22 : B.toBlocks₂₂ = 1 := by
    ext r r'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, hBe, hextra]
    obtain rfl | rfl : r' = 0 ∨ r' = 1 := by omega
    · rw [show W (Sum.inr 0) = _ from hW₀, hD, linear_leg_slot, linear_leg_slot]
      obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      · simp
      · simp
    · rw [show W (Sum.inr 1) = _ from hW₁, hD, linear_leg_slot, linear_leg_slot]
      obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      · simp
      · simp
  have h21 : ∀ r j, j ≠ Q → B.toBlocks₂₁ r j = 0 := fun r j hj => by
    rw [Matrix.toBlocks₂₁, Matrix.of_apply, hBe, hextra]
    by_cases h1 : j = P
    · subst h1
      rw [hWP, hup, hup, mul_zero, sub_zero]
    · rw [hWother j h1 hj, hzero, hzero, mul_zero, sub_zero]
  set A := B.toBlocks₁₁ - B.toBlocks₁₂ * B.toBlocks₂₁ with hA
  have hBA : B.det = A.det := by
    rw [hA, ← Matrix.det_fromBlocks_one₂₂, ← h22, Matrix.fromBlocks_toBlocks]
  have hA' : ∀ k j, j ≠ Q → A k j = B.toBlocks₁₁ k j := fun k j hj => by
    simp [hA, Matrix.mul_apply, h21 _ j hj]
  -- the system before the merging
  set N := MR.updateCol P (MR.mulVec (upShift t (m + 2))) with hN
  have hdetN : MR.det = N.det := by
    have e : N = MR * (1 : Matrix _ _ ℝ).updateCol P (upShift t (m + 2)) := by
      rw [hN]
      ext x y
      rw [Matrix.mul_apply]
      by_cases hy : y = P
      · subst hy
        simp [Matrix.mulVec, dotProduct]
      · simp [Matrix.updateCol_ne hy, Matrix.one_apply]
    rw [e, Matrix.det_mul, ← Matrix.cramer_apply, Matrix.cramer_one]
    simp [upShift, P]
  have hNrow : ∀ j, N (Sum.inr 1) j = if j = Q then 1 else 0 := fun j => by
    by_cases hj : j = P
    · subst hj
      rw [hN, Matrix.updateCol_self, hMR, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec,
        if_neg hPQ]
      simp [LineSystem.bordered, LineSystem.extendSlopes, planeConstraint, planeCoordinate, upShift]
    · rw [hN, Matrix.updateCol_ne hj, hMR, LineSystem.borderedMatrix_inr_one]
      have hj' : Sum.inl (Sum.inr p) ≠ j := Ne.symm hj
      simp [planeConstraint, planeCoordinate, hz, Pi.single_apply, hj', eq_comm (a := j), Q]
  rw [hdetM, hBA, hdetN]
  refine congrArg Neg.neg (det_eq_of_unit_col_row A N (r := Sum.inr 0) (p := P) (c := Sum.inr 1)
    (q := Q) (fun k => ?_) (fun k => ?_) (fun j => ?_) hNrow fun k j h0 h1 hjQ => ?_)
  · rw [hA' k P hPQ, Matrix.toBlocks₁₁, Matrix.of_apply, hBe, hWP]
    rcases k with h | r
    · rw [hrow, hup, hup, mul_zero, sub_zero, if_neg Sum.inl_ne_inr]
    · fin_cases r
      · simp only [Fin.zero_eta, hnorm, hL, norm_upShift _ _ _ _ _ (Nat.succ_pos m), if_true]
      · simp [hcrow, hup]
  · rw [hN, Matrix.updateCol_self, hMR, LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
    rcases k with h | r
    · simp [LineSystem.bordered, LineSystem.extendSlopes, planeSystem, linear_planeDiff_upShift]
    · fin_cases r
      · simp [LineSystem.bordered, LineSystem.extendSlopes,
          norm_upShift _ _ _ _ _ (Nat.succ_pos (m + 1))]
      · simp [LineSystem.bordered, LineSystem.extendSlopes, planeConstraint, planeCoordinate,
          upShift]
  · by_cases hj : j = Q
    · subst hj
      have hc0 : ∀ r, B.toBlocks₁₂ (Sum.inr 1) r = 0 := fun r => by
        rw [Matrix.toBlocks₁₂, Matrix.of_apply, hBe, hcrow]
        obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
        · rw [show W (Sum.inr 0) = _ from hW₀, hD, linear_leg_slot]; simp
        · rw [show W (Sum.inr 1) = _ from hW₁, hD, linear_leg_slot]; simp
      rw [hA, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero fun r _ => by rw [hc0, zero_mul],
        sub_zero, Matrix.toBlocks₁₁, Matrix.of_apply, hBe, hcrow, hWQ, hD, linear_leg_slot]
      simp
    · rw [hA' _ j hj, Matrix.toBlocks₁₁, Matrix.of_apply, hBe, hcrow, if_neg hj]
      by_cases h1 : j = P
      · subst h1; rw [hWP, hup]
      · rw [hWother j h1 hj, hzero]
  · rcases k with h | r
    swap
    · fin_cases r
      · exact absurd rfl h0
      · exact absurd rfl h1
    rw [hA' _ j hjQ, Matrix.toBlocks₁₁, Matrix.of_apply, hBe, hrow]
    by_cases hj : j = P
    · subst hj
      rw [hWP, hup, hup, hN, Matrix.updateCol_self, hMR, LineSystem.borderedMatrix,
        SlopeSystem.matrix_mulVec]
      simp [LineSystem.bordered, LineSystem.extendSlopes, planeSystem, linear_planeDiff_upShift]
    · have hy : (Pi.single j 1 : PlaneCoord t (m + 2)) (Sum.inl (Sum.inr q)) =
          (Pi.single j 1 : PlaneCoord t (m + 2)) (Sum.inl (Sum.inr p)) := by
        rw [Pi.single_eq_of_ne (Ne.symm hjQ), Pi.single_eq_of_ne (Ne.symm hj)]
      rw [hWother j hj hjQ, hD, linear_planeDiff_mergePoint pt v w a i p q hpq l col R hc _ _ hy,
        linear_planeDiff_mergePoint pt v w a i p q hpq l col R hc _ _ hy, hN,
        Matrix.updateCol_ne hj, hMR, LineSystem.borderedMatrix_inl]
      rfl

end Det

end Jacobi.Strands

end
