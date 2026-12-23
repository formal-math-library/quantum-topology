/-
Marked tangle diagrams in two versions.
-/
import Canon.KhovanovRozansky.Marking
import Canon.Lemmas.KhovanovRozansky.ForgetBijective
import Canon.Lemmas.KhovanovRozansky.MarkAdjacency
import Canon.Lemmas.Links.Proofs.Diagram.TangleCode
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MarkedDiagram

/-!
# Markings of tangle diagrams, in two versions

`KhovanovRozansky.Marking` places marks on a code `TangleB.PD a b` of a plane tangle diagram, and
`Canon.LinkHomology.KhovanovRozansky.Marking` on a code `Canon.VirtualTangleDiagram (a + b)`, which
may be virtual.  Oriented codes of the first kind are the planar codes of the second
(`Published.Links.TangleCode.toVirtual`, `Published.Links.TangleCode.toVirtual_ofVirtual`), and the
markings of a code are those of its translation.

## Main definitions

* `Published.Links.Marking.equiv`: the markings of a code are those of the translated code.
* `Published.Links.Marking.markVariable`: the variable of a mark, in the ring of the translated
  code.

## Main results

* `Published.Links.Marking.marking`: the numbers of marks, the marks along an edge and next to a
  crossing, and the arcs between marks correspond.
-/

open Canon.LinkHomology.KhovanovRozansky (isSource DiagramEdge)
open Published.Links.TangleCode

noncomputable section

namespace Published.Links.Marking

variable {a b : ℕ} {T : TangleB.PD a b} (o : T.Orientation)

/-- The edges of the translated code are the oriented segments of the code, each named by the dart
at which it starts. -/
def edgeEquiv : DiagramEdge (toVirtual T o) ≃ {d : T.Dart // o.out d = true} :=
  (place T o).subtypeEquiv fun x => by
    rw [out_place]
    rfl

/-- The segment through a dart, named by the dart at which it starts. -/
def startDart (d : T.Dart) : {d : T.Dart // o.out d = true} :=
  if h : o.out d = true then ⟨d, h⟩ else ⟨T.edge d, by rw [o.out_edge]; simpa using h⟩

/-- A segment is the segment through the dart at which it starts. -/
theorem startDart_coe (d : {d : T.Dart // o.out d = true}) : startDart o d = d := dif_pos d.2

/-- Both ends of a segment name the same segment. -/
theorem startDart_edge (d : T.Dart) : startDart o (T.edge d) = startDart o d := by
  have h := o.out_edge d
  unfold startDart
  by_cases hd : o.out d = true
  · rw [dif_neg (by rw [h, hd]; decide), dif_pos hd]
    exact Subtype.ext (T.edge_edge d)
  · rw [dif_pos (by rw [h]; simpa using hd), dif_neg hd]

/-- The number of marks at a dart is that on the segment through it. -/
theorem marks_startDart (m : KhovanovRozansky.Marking T) (d : T.Dart) :
    m.marks (startDart o d) = m.marks d := by
  unfold startDart
  split_ifs
  · rfl
  · exact m.marks_edge d

/-- The dart at which an edge starts. -/
theorem coe_edgeEquiv (x : DiagramEdge (toVirtual T o)) :
    (edgeEquiv o x : T.Dart) = place T o x.1 := rfl

/-- A marking of a code as a marking of the translated code: the same numbers of marks on the same
segments and circles. -/
def toVirtualMarking (m : KhovanovRozansky.Marking T) :
    Canon.LinkHomology.KhovanovRozansky.Marking (toVirtual T o) where
  edgeMarks x := m.marks (edgeEquiv o x)
  circleMarks := m.loopMarks
  edgeMarks_pos x y z hx hz := by
    rw [coe_edgeEquiv, hx]
    refine m.marks_pos _ (z.1, underInPos T o z.1 + ZMod.finEquiv 4 z.2)
      ((place_edge T o (Sum.inl y)).symm.trans ?_)
    exact congrArg (place T o) ((congrArg (toVirtual T o).edge hx).symm.trans hz)

/-- A marking of the translated code as a marking of the code. -/
def ofVirtualMarking (μ : Canon.LinkHomology.KhovanovRozansky.Marking (toVirtual T o)) :
    KhovanovRozansky.Marking T where
  marks d := μ.edgeMarks ((edgeEquiv o).symm (startDart o d))
  marks_edge d := by rw [startDart_edge]
  marks_pos x y h := by
    obtain ⟨e, he⟩ := (edgeEquiv o).surjective (startDart o (Sum.inl x))
    rw [← he, Equiv.symm_apply_apply]
    have h₁ : ∃ x', (startDart o (Sum.inl x) : T.Dart) = Sum.inl x' ∧
        ∃ y', T.edge (Sum.inl x') = Sum.inl y' := by
      unfold startDart
      split_ifs
      · exact ⟨x, rfl, y, h⟩
      · exact ⟨y, h, x, by rw [← h, T.edge_edge]⟩
    obtain ⟨x', hx', y', hy'⟩ := h₁
    have h₂ : place T o e.1 = Sum.inl x' := (congrArg Subtype.val he).trans hx'
    have h₃ : place T o ((toVirtual T o).edge e.1) = Sum.inl y' :=
      (place_edge T o e.1).trans ((congrArg T.edge h₂).trans hy')
    obtain ⟨u | i, hu⟩ := e
    · cases hz : (toVirtual T o).edge (Sum.inl u) with
      | inl z => exact μ.edgeMarks_pos _ u z rfl hz
      | inr i => exact absurd ((congrArg (place T o) hz).symm.trans h₃) Sum.inr_ne_inl
    · exact absurd h₂ Sum.inr_ne_inl
  loopMarks := μ.circleMarks

/-- The markings of a code are the markings of the translated code. -/
def equiv : KhovanovRozansky.Marking T ≃
    Canon.LinkHomology.KhovanovRozansky.Marking (toVirtual T o) where
  toFun := toVirtualMarking o
  invFun := ofVirtualMarking o
  left_inv m := by
    obtain ⟨f, h₁, h₂, g⟩ := m
    unfold toVirtualMarking ofVirtualMarking
    congr 1
    funext d
    exact (congrArg (fun e : {d : T.Dart // o.out d = true} => f e)
      ((edgeEquiv o).apply_symm_apply _)).trans (marks_startDart o ⟨f, h₁, h₂, g⟩ d)
  right_inv μ := by
    obtain ⟨f, g, h⟩ := μ
    unfold toVirtualMarking ofVirtualMarking
    congr 1
    funext x
    exact congrArg f (((edgeEquiv o).symm_apply_eq).2 (startDart_coe o _))

variable (m : KhovanovRozansky.Marking T)

/-- The marks in the interior of the diagram correspond. -/
def internalMarkEquiv : (equiv o m).InternalMark ≃
    (Σ e : {d : T.Dart // o.out d = true}, Fin (m.marks e.1)) ⊕
      (Σ l : Fin T.loops, Fin (m.loopMarks l)) :=
  Equiv.sumCongr ((edgeEquiv o).sigmaCongrLeft
    (β := fun e : {d : T.Dart // o.out d = true} => Fin (m.marks e.1))) (Equiv.refl _)

/-- The variable of a mark. -/
def markVariable : m.Mark o → (equiv o m).Ring
  | Sum.inl p => MvPolynomial.C (MvPolynomial.X (TangleB.PD.boundaryEquiv a b p))
  | Sum.inr u => MvPolynomial.X ((internalMarkEquiv o m).symm u)

/-- Different marks have different variables. -/
theorem injective_markVariable : Function.Injective (markVariable o m) := by
  have hne : ∀ (p : Fin a ⊕ Fin b) (u : (equiv o m).InternalMark),
      (MvPolynomial.C (MvPolynomial.X (TangleB.PD.boundaryEquiv a b p)) : (equiv o m).Ring) ≠
        MvPolynomial.X u := fun p u h => by
    have h' := congrArg MvPolynomial.constantCoeff h
    rw [MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X] at h'
    exact MvPolynomial.X_ne_zero _ h'
  rintro (p | u) (q | w) h
  · exact congrArg Sum.inl ((TangleB.PD.boundaryEquiv a b).injective
      (MvPolynomial.X_injective (MvPolynomial.C_injective _ _ h)))
  · exact absurd h (hne p _)
  · exact absurd h.symm (hne q _)
  · exact congrArg Sum.inr ((internalMarkEquiv o m).symm.injective (MvPolynomial.X_injective h))

/-- The end point at a place, if there is one. -/
theorem endPoint_equiv (y : (Fin T.numCrossings × Fin 4) ⊕ Fin (a + b)) :
    (equiv o m).endPoint y = List.map (markVariable o m)
      (match place T o y with
        | Sum.inr p => [m.boundaryMark o p]
        | Sum.inl _ => []) := by
  rcases y with y | i
  · rfl
  · exact congrArg (fun j => [MvPolynomial.C (MvPolynomial.X j)])
      ((TangleB.PD.boundaryEquiv a b).apply_symm_apply i).symm

/-- The marks along an edge correspond. -/
theorem edgePoints_equiv (x : DiagramEdge (toVirtual T o)) :
    (equiv o m).edgePoints x = (m.arcMarks o (edgeEquiv o x)).map (markVariable o m) := by
  unfold Canon.LinkHomology.KhovanovRozansky.Marking.edgePoints
    KhovanovRozansky.Marking.arcMarks
  rw [List.map_append, List.map_append, List.map_ofFn]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (endPoint_equiv o m x.1) ?_) ?_
  · refine congrArg List.ofFn (funext fun k => ?_)
    exact congrArg MvPolynomial.X
      ((internalMarkEquiv o m).symm_apply_apply (Sum.inl ⟨x, k⟩)).symm
  · exact (endPoint_equiv o m _).trans (congrArg (fun d : T.Dart => List.map (markVariable o m)
      (match d with
        | Sum.inr p => [m.boundaryMark o p]
        | Sum.inl _ => [])) (place_edge T o x.1))

/-- The marks next to the places correspond. -/
theorem slotVariable_equiv (y : Fin T.numCrossings × Fin 4) :
    (equiv o m).slotVariable y = markVariable o m (m.nearMark o (place T o (Sum.inl y))) := by
  unfold Canon.LinkHomology.KhovanovRozansky.Marking.slotVariable
    KhovanovRozansky.Marking.nearMark
  have hs : isSource (toVirtual T o) (Sum.inl y) = o.out (place T o (Sum.inl y)) :=
    (out_place T o (Sum.inl y)).symm
  by_cases h : isSource (toVirtual T o) (Sum.inl y) = true
  · rw [dif_pos h, dif_pos (hs.symm.trans h)]
    simp only [edgePoints_equiv, List.head_map]
    rfl
  · rw [dif_neg h, dif_neg (fun h' => h (hs.trans h'))]
    simp only [edgePoints_equiv, List.getLast_map]
    refine congrArg _ ?_
    unfold KhovanovRozansky.Marking.lastMark
    congr 1
    exact congrArg (m.arcMarks o) (Subtype.ext (place_edge T o (Sum.inl y)))

/-- An arc, given by tail and head, as a pair of variables, given by head and tail. -/
def arcVariables (p : m.Mark o × m.Mark o) : (equiv o m).Ring × (equiv o m).Ring :=
  (markVariable o m p.2, markVariable o m p.1)

/-- The arcs along an edge correspond. -/
theorem edgeArcs_equiv (x : DiagramEdge (toVirtual T o)) :
    (equiv o m).edgeArcs x = (m.arcsAt o (edgeEquiv o x)).map (arcVariables o m) := by
  rw [Canon.LinkHomology.KhovanovRozansky.Marking.edgeArcs, edgePoints_equiv,
    KhovanovRozansky.Marking.arcsAt, dif_pos (edgeEquiv o x).2, ← List.map_tail, List.zip_map,
    ← List.zip_swap (m.arcMarks o (edgeEquiv o x)), List.map_map]
  rfl

/-- The rotation of `Fin N` adds one modulo `N`. -/
theorem mk_add_one_mod {N : ℕ} (r : Fin N) (h : (r.1 + 1) % N < N) :
    (⟨(r.1 + 1) % N, h⟩ : Fin N) = finRotate N r := by
  cases N with
  | zero => exact r.elim0
  | succ N => exact Fin.ext (by simp [finRotate_apply, Fin.val_add])

/-- The arcs along a circle without crossings correspond. -/
theorem circleArcs_equiv (f : Fin T.loops) :
    (equiv o m).circleArcs f = (m.loopArcs o f).map (arcVariables o m) := by
  have h : ∀ k, (MvPolynomial.X (.inr ⟨f, k⟩) : (equiv o m).Ring) =
      markVariable o m (m.loopMark o f k) := fun k =>
    congrArg MvPolynomial.X ((internalMarkEquiv o m).symm_apply_apply (Sum.inr ⟨f, k⟩)).symm
  refine List.ext_getElem (by simp [Canon.LinkHomology.KhovanovRozansky.Marking.circleArcs,
    Canon.LinkHomology.KhovanovRozansky.Marking.circlePoints,
    KhovanovRozansky.Marking.loopArcs]; rfl) fun r h₁ h₂ => ?_
  have hr : r < m.loopMarks f := by simpa [KhovanovRozansky.Marking.loopArcs] using h₂
  simp only [Canon.LinkHomology.KhovanovRozansky.Marking.circleArcs, List.getElem_zip,
    List.getElem_rotate, Canon.LinkHomology.KhovanovRozansky.Marking.circlePoints,
    List.getElem_ofFn, List.length_ofFn, List.getElem_map, KhovanovRozansky.Marking.loopArcs,
    arcVariables, h]
  congr 3
  exact mk_add_one_mod ⟨r, hr⟩ _

/-- Every edge is listed. -/
theorem mem_edgeList {N : ℕ} {D : Canon.VirtualTangleDiagram N} (x : DiagramEdge D) :
    x ∈ Canon.LinkHomology.KhovanovRozansky.Marking.edgeList D := by
  obtain ⟨y | i, hx⟩ := x <;>
    simp [Canon.LinkHomology.KhovanovRozansky.Marking.edgeList, List.mem_filterMap, hx]

/-- Every edge is listed once. -/
theorem nodup_edgeList {N : ℕ} (D : Canon.VirtualTangleDiagram N) :
    (Canon.LinkHomology.KhovanovRozansky.Marking.edgeList D).Nodup := by
  unfold Canon.LinkHomology.KhovanovRozansky.Marking.edgeList
  refine List.Nodup.filterMap ?_ ?_
  · intro x y z hx hy
    simp only [Option.mem_def, Option.dite_none_right_eq_some, Option.some.injEq] at hx hy
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hy⟩ := hy
    exact (congrArg Subtype.val hy).symm
  · refine List.Nodup.append ?_ ((List.nodup_finRange _).map Sum.inr_injective) ?_
    · rw [List.nodup_flatMap]
      refine ⟨fun c _ => (List.nodup_finRange 4).map fun i j h =>
        (Prod.ext_iff.1 (Sum.inl_injective h)).2,
        (List.nodup_finRange _).imp fun {c c'} hc => ?_⟩
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩
      exact hc (Prod.ext_iff.1 (Sum.inl_injective h)).1.symm
    · simp [List.disjoint_left]

/-- The arcs correspond, up to their order. -/
theorem arcs_equiv_perm :
    (equiv o m).arcs.Perm ((m.arcs o).map (arcVariables o m)) := by
  classical
  rw [Canon.LinkHomology.KhovanovRozansky.Marking.arcs, KhovanovRozansky.Marking.arcs,
    List.map_append, List.map_flatMap, List.map_flatten, List.map_ofFn]
  refine List.Perm.append ?_ (List.Perm.of_eq ?_)
  · refine (List.Perm.of_eq (List.flatMap_congr fun x _ => edgeArcs_equiv o m x)).trans ?_
    refine (List.Perm.of_eq (List.flatMap_map (fun x => (edgeEquiv o x).1)
      (fun d => (m.arcsAt o d).map (arcVariables o m)) _).symm).trans ?_
    refine List.Perm.trans ?_ (List.Perm.flatMap_right _
      (List.filter_append_perm (fun d => o.out d) (KhovanovRozansky.allDarts T)))
    rw [List.flatMap_append]
    refine List.Perm.trans ?_ (List.Perm.of_eq ((List.append_nil _).symm.trans
      (congrArg (_ ++ ·) (List.flatMap_eq_nil_iff.2 fun d hd => ?_).symm)))
    · refine List.Perm.flatMap_right _ ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun d => ?_)
      · exact (nodup_edgeList _).map (Subtype.val_injective.comp (edgeEquiv o).injective)
      · exact (KhovanovRozansky.LinkMarking.nodup_darts T).filter _
      · simp only [List.mem_filter, KhovanovRozansky.mem_allDarts, true_and, List.mem_map]
        constructor
        · rintro ⟨x, -, rfl⟩
          exact (edgeEquiv o x).2
        · intro hd
          obtain ⟨x, hx⟩ := (edgeEquiv o).surjective ⟨d, hd⟩
          exact ⟨x, mem_edgeList x, congrArg Subtype.val hx⟩
    · simp only [List.mem_filter, Bool.not_eq_true'] at hd
      simp [KhovanovRozansky.Marking.arcsAt, hd.2]
  · rw [List.flatMap_def, List.ofFn_eq_map]
    exact congrArg List.flatten (List.map_congr_left fun f _ => circleArcs_equiv o m f)

/-- **Markings of tangle diagrams agree.**  For every oriented code `T` of a plane tangle diagram,
`Published.Links.Marking.equiv` is a bijection from the markings `KhovanovRozansky.Marking T` to the
markings `Canon.LinkHomology.KhovanovRozansky.Marking` of the translated code.  Corresponding
markings have the same numbers of marks on each edge and on each circle without crossings, the same
marks in the same order along every edge, the same mark next to every crossing, and the same arcs
between marks.  The translated codes are the planar ones; the second notion is defined for virtual
diagrams as well. -/
theorem marking :
    (∀ x : DiagramEdge (toVirtual T o), (equiv o m).edgeMarks x = m.marks (place T o x.1)) ∧
      (equiv o m).circleMarks = m.loopMarks ∧
      (∀ x, (equiv o m).edgePoints x =
        (m.arcMarks o (edgeEquiv o x)).map (markVariable o m)) ∧
      (∀ y : Fin T.numCrossings × Fin 4, (equiv o m).slotVariable y =
        markVariable o m (m.nearMark o (place T o (Sum.inl y)))) ∧
      (equiv o m).arcs.Perm ((m.arcs o).map (arcVariables o m)) :=
  ⟨fun _ => rfl, rfl, edgePoints_equiv o m, slotVariable_equiv o m, arcs_equiv_perm o m⟩

end Published.Links.Marking
