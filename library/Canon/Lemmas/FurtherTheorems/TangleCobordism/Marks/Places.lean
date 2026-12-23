/-
The marking of a tangle diagram given by the places of its marks.
-/
import Canon.KhovanovRozansky.Marking
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Markings from the places of the marks

A marking of Khovanov and Rozansky records how many marks there are on each segment of a tangle
diagram.  Here marks are given by their places: the segment or the closed component on which each
mark lies, and a real number that grows along the segment or component.

## Main definitions

* `FurtherTheorems.TangleCobordism.MarkPlaces`: places of marks on an oriented diagram.
* `FurtherTheorems.TangleCobordism.MarkPlaces.marking`: the marking they give.
* `FurtherTheorems.TangleCobordism.MarkPlaces.index`: its marks are the given ones and the end points
  of the diagram.
-/

open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

/-- A finite set can be numbered so that the values of an injective function grow. -/
theorem exists_equiv_strictMono {α : Type*} [Finite α] {f : α → ℝ} (hf : Function.Injective f)
    {n : ℕ} (hn : Nat.card α = n) : ∃ e : Fin n ≃ α, StrictMono fun r => f (e r) := by
  classical
  have := Fintype.ofFinite α
  let _ : LinearOrder α := LinearOrder.lift' f hf
  have h : Fintype.card α = n := Nat.card_eq_fintype_card.symm.trans hn
  exact ⟨(Fintype.orderIsoFinOfCardEq α h).toEquiv,
    fun r r' hr => (Fintype.orderIsoFinOfCardEq α h).strictMono hr⟩

variable {a b : ℕ} {D : TangleB.PD a b}

/-- Marks on an oriented diagram, each with its place: the oriented segment on which it lies, told
by the dart at which the segment starts, or the closed component without crossings, and a real
number that grows along the segment or component.  Every segment between two crossings has a
mark. -/
structure MarkPlaces (o : D.Orientation) (ι : Type*) where
  /-- The segment or component on which a mark lies. -/
  loc : ι → {d : D.Dart // o.out d = true} ⊕ Fin D.loops
  /-- The place of a mark on its segment or component. -/
  pos : ι → ℝ
  /-- Different marks have different places. -/
  ext : ∀ i j, loc i = loc j → pos i = pos j → i = j
  /-- Every segment between two crossings has a mark. -/
  exists_loc : ∀ e : {d : D.Dart // o.out d = true}, e.1.isLeft = true →
    (D.edge e.1).isLeft = true → ∃ i, loc i = Sum.inl e

namespace MarkPlaces

variable {o : D.Orientation} {ι : Type*} [Finite ι] (M : MarkPlaces o ι)

/-- The marks on the segment at the dart `d`, which may be its start or its end. -/
def OnSegment (d : D.Dart) (i : ι) : Prop :=
  ∃ e, M.loc i = Sum.inl e ∧ (e.1 = d ∨ e.1 = D.edge d)

omit [Finite ι] in
/-- The marks on a segment that starts at a dart. -/
theorem onSegment_iff (e : {d : D.Dart // o.out d = true}) (i : ι) :
    M.OnSegment e.1 i ↔ M.loc i = Sum.inl e := by
  constructor
  · rintro ⟨e', h, h' | h'⟩
    · rw [h, Subtype.ext h']
    · have := e'.2
      rw [h', o.out_edge, e.2] at this
      simp at this
  · exact fun h => ⟨e, h, Or.inl rfl⟩

/-- The marking given by the places of marks. -/
noncomputable def marking : Marking D where
  marks d := Nat.card {i // M.OnSegment d i}
  marks_edge d := by simp only [OnSegment, D.edge_edge, or_comm]
  marks_pos x y h := by
    have key : ∃ i, M.OnSegment (Sum.inl x) i := by
      by_cases hx : o.out (Sum.inl x) = true
      · obtain ⟨i, hi⟩ := M.exists_loc ⟨Sum.inl x, hx⟩ rfl (by simp [h])
        exact ⟨i, _, hi, Or.inl rfl⟩
      · have hy : o.out (Sum.inl y) = true := by
          rw [← h, o.out_edge]
          simpa using hx
        obtain ⟨i, hi⟩ := M.exists_loc ⟨Sum.inl y, hy⟩ rfl (by
          show (D.edge (Sum.inl y)).isLeft = true
          rw [← h, D.edge_edge]
          rfl)
        exact ⟨i, _, hi, Or.inr h.symm⟩
    have := nonempty_subtype.2 key
    exact Nat.card_pos
  loopMarks l := Nat.card {i // M.loc i = Sum.inr l}

/-- The numbering of the marks on a segment. -/
theorem exists_segmentEquiv (e : {d : D.Dart // o.out d = true}) :
    ∃ f : Fin (M.marking.marks e.1) ≃ {i // M.loc i = Sum.inl e},
      StrictMono fun r => M.pos (f r) :=
  exists_equiv_strictMono (f := fun i : {i // M.loc i = Sum.inl e} => M.pos i)
    (fun i j h => Subtype.ext (M.ext _ _ (i.2.trans j.2.symm) h))
    (Nat.card_congr (Equiv.subtypeEquivRight fun i => (M.onSegment_iff e i).symm))

/-- The numbering of the marks on a closed component without crossings. -/
theorem exists_loopEquiv (l : Fin D.loops) :
    ∃ f : Fin (M.marking.loopMarks l) ≃ {i // M.loc i = Sum.inr l},
      StrictMono fun r => M.pos (f r) :=
  exists_equiv_strictMono (f := fun i : {i // M.loc i = Sum.inr l} => M.pos i)
    (fun i j h => Subtype.ext (M.ext _ _ (i.2.trans j.2.symm) h)) rfl

/-- The marks on a segment, numbered along the segment. -/
noncomputable def segmentEquiv (e : {d : D.Dart // o.out d = true}) :
    Fin (M.marking.marks e.1) ≃ {i // M.loc i = Sum.inl e} :=
  (M.exists_segmentEquiv e).choose

/-- The marks on a closed component without crossings, numbered along the component. -/
noncomputable def loopEquiv (l : Fin D.loops) :
    Fin (M.marking.loopMarks l) ≃ {i // M.loc i = Sum.inr l} :=
  (M.exists_loopEquiv l).choose

/-- The marks on a segment are numbered along it. -/
theorem strictMono_segmentEquiv (e : {d : D.Dart // o.out d = true}) :
    StrictMono fun r => M.pos (M.segmentEquiv e r) :=
  (M.exists_segmentEquiv e).choose_spec

/-- The marks on a closed component are numbered along it. -/
theorem strictMono_loopEquiv (l : Fin D.loops) : StrictMono fun r => M.pos (M.loopEquiv l r) :=
  (M.exists_loopEquiv l).choose_spec

/-- The marks of the marking are the given ones and the end points of the diagram. -/
noncomputable def index : M.marking.Mark o ≃ (Fin a ⊕ Fin b) ⊕ ι :=
  (Equiv.refl _).sumCongr (Equiv.ofBijective
    (Sum.elim (fun x => (M.segmentEquiv x.1 x.2).1) fun x => (M.loopEquiv x.1 x.2).1) (by
      constructor
      · rintro (⟨e, r⟩ | ⟨l, r⟩) (⟨e', r'⟩ | ⟨l', r'⟩) h
        · obtain rfl : e = e' := Sum.inl.inj ((M.segmentEquiv e r).2.symm.trans
            ((congrArg M.loc h).trans (M.segmentEquiv e' r').2))
          obtain rfl : r = r' := (M.segmentEquiv e).injective (Subtype.ext h)
          rfl
        · have h1 := (M.segmentEquiv e r).2.symm.trans
            ((congrArg M.loc h).trans (M.loopEquiv l' r').2)
          simp at h1
        · have h1 := (M.loopEquiv l r).2.symm.trans
            ((congrArg M.loc h).trans (M.segmentEquiv e' r').2)
          simp at h1
        · obtain rfl : l = l' := Sum.inr.inj ((M.loopEquiv l r).2.symm.trans
            ((congrArg M.loc h).trans (M.loopEquiv l' r').2))
          obtain rfl : r = r' := (M.loopEquiv l).injective (Subtype.ext h)
          rfl
      · intro i
        rcases h : M.loc i with e | l
        · exact ⟨Sum.inl ⟨e, (M.segmentEquiv e).symm ⟨i, h⟩⟩, by simp⟩
        · exact ⟨Sum.inr ⟨l, (M.loopEquiv l).symm ⟨i, h⟩⟩, by simp⟩))

end MarkPlaces

end FurtherTheorems.TangleCobordism
