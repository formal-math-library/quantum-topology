import Canon.Lemmas.LinkPoly.Mutation.InsideWrithe
import Canon.Published3.LinkDiagram.Curl
import Canon.Published3.LinkDiagram.FourPointDisc

/-!
# Discs that cut a link diagram in four arcs

A disc that meets a diagram code in four ends is a disc whose boundary meets the diagram in four
points of four different arcs, provided that neighbouring points border one region.  The two forms
have the same complements and the same sums of signs.

## Main definitions and results

* `Published3.Links.FourPointDiscs.isCurlAt_iff`: curls.
* `Published3.Links.FourPointDiscs.equiv`: the discs.
* `Published3.Links.FourPointDiscs.equiv_compl`, `Published3.Links.FourPointDiscs.insideWrithe_eq`:
  complements and sums of signs.
-/

open Diagram Published3.LinkDiagram

namespace Published3.Links.FourPointDiscs

variable {D : PD}

/-- **Curls agree.** -/
theorem isCurlAt_iff (c : D.Crossing) : D.IsCurlAt c ↔ IsCurl D c :=
  Iff.rfl

/-- From each of the four points to the next one the boundary runs through one region. -/
def IsDrawn (Δ : PD.CutDisc D) : Prop :=
  ∀ k, regionAt D (Δ.outerEnd k) = regionAt D (Δ.innerEnd (k + 1))

/-- The four points lie on four different arcs. -/
def HasFourArcs (C : FourPointDisc D) : Prop :=
  Function.Injective C.exit ∧ ∀ j k, C.exit j ≠ D.edge (C.exit k)

/-- The condition on the regions is that of `HasSegments` when the four points lie on one piece. -/
theorem isDrawn_iff_hasSegments {Δ : PD.CutDisc D}
    (h : ∀ k, D.pieceSetoid (Δ.innerEnd k).1 (Δ.innerEnd (k + 1)).1) :
    IsDrawn Δ ↔ Δ.HasSegments :=
  forall_congr' fun k => regionAt_eq_iff.trans (or_iff_left (not_not.2 (h k))).symm

/-- An inner end is a dart inside whose arc leads outside. -/
theorem card_innerEnd (Δ : PD.CutDisc D) (d : D.Dart) :
    (Finset.univ.filter fun k => Δ.innerEnd k = d).card =
      if Δ.inside d.1 = true ∧ Δ.inside (D.edge d).1 = false then 1 else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl | rfl⟩ := Δ.edge_crossing d (by rw [h.1, h.2]; decide)
    · refine Finset.card_eq_one.2 ⟨k, Finset.ext fun j => ?_⟩
      simp [Δ.innerEnd_injective.eq_iff]
    · exact absurd (h.1.symm.trans (Δ.inside_outerEnd k)) (by decide)
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ e => h ?_)
    rw [← e, Δ.edge_innerEnd]
    exact ⟨Δ.inside_innerEnd k, Δ.inside_outerEnd k⟩

/-- A disc with four ends whose neighbouring points border one region, as a disc whose boundary
meets the diagram in four points. -/
def ofCutDisc (Δ : PD.CutDisc D) (h : IsDrawn Δ) : FourPointDisc D where
  inside := Finset.univ.filter fun c => Δ.inside c = true
  exit := Δ.innerEnd
  balanced d := by
    rw [card_innerEnd, card_innerEnd, D.edge_edge]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases Δ.inside d.1 <;> cases Δ.inside (D.edge d).1 <;> rfl
  region k := by rw [Δ.edge_innerEnd]; exact h k

/-- The points of a disc on four different arcs leave the disc from inside to outside. -/
theorem HasFourArcs.mem {C : FourPointDisc D} (h : HasFourArcs C) (k : ZMod 4) :
    (C.exit k).1 ∈ C.inside ∧ (D.edge (C.exit k)).1 ∉ C.inside := by
  have h1 := C.balanced (C.exit k)
  have h2 : (Finset.univ.filter fun j => C.exit j = C.exit k).card = 1 :=
    Finset.card_eq_one.2 ⟨k, Finset.ext fun j => by simp [h.1.eq_iff]⟩
  have h3 : (Finset.univ.filter fun j => C.exit j = D.edge (C.exit k)).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ => h.2 j k)
  rw [h2, h3] at h1
  split_ifs at h1 with h4 h5 h5 <;> simp_all

/-- A disc on four different arcs as a disc with four ends. -/
def toCutDisc (C : FourPointDisc D) (h : HasFourArcs C) : PD.CutDisc D where
  inside c := decide (c ∈ C.inside)
  innerEnd := C.exit
  outerEnd k := D.edge (C.exit k)
  innerEnd_injective := h.1
  inside_innerEnd k := decide_eq_true (h.mem k).1
  inside_outerEnd k := decide_eq_false (h.mem k).2
  edge_innerEnd _ := rfl
  edge_crossing d hd := by
    by_contra hne
    push Not at hne
    have h1 := C.balanced d
    have h2 : (Finset.univ.filter fun j => C.exit j = d).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ e => (hne j).1 e.symm)
    have h3 : (Finset.univ.filter fun j => C.exit j = D.edge d).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ e =>
        (hne j).2 (by rw [e, D.edge_edge]))
    rw [h2, h3] at h1
    refine hd (decide_eq_decide.2 ?_)
    split_ifs at h1 <;> simp_all

/-- A disc with four ends is known from the crossings inside and the inner ends. -/
theorem cutDisc_ext {Δ Δ' : PD.CutDisc D} (h : Δ.inside = Δ'.inside)
    (h' : Δ.innerEnd = Δ'.innerEnd) : Δ = Δ' := by
  have h'' : Δ.outerEnd = Δ'.outerEnd := funext fun k => by
    rw [← Δ.edge_innerEnd, ← Δ'.edge_innerEnd, h']
  cases Δ
  cases Δ'
  subst h h' h''
  rfl

/-- A disc whose boundary meets the diagram in four points is known from the crossings in it and the
four points. -/
theorem fourPointDisc_ext {C C' : FourPointDisc D} (h : C.inside = C'.inside)
    (h' : C.exit = C'.exit) : C = C' := by
  cases C
  cases C'
  subst h h'
  rfl

/-- **The discs agree.**  Discs with four ends whose neighbouring points border one region are the
discs whose boundary meets the diagram in four points of four different arcs. -/
def equiv (D : PD) : {Δ : PD.CutDisc D // IsDrawn Δ} ≃ {C : FourPointDisc D // HasFourArcs C} where
  toFun Δ := ⟨ofCutDisc Δ.1 Δ.2, Δ.1.innerEnd_injective, fun j k e => by
    have h := Δ.1.inside_innerEnd j
    rw [show Δ.1.innerEnd j = Δ.1.outerEnd k from e.trans (Δ.1.edge_innerEnd k),
      Δ.1.inside_outerEnd] at h
    exact absurd h (by decide)⟩
  invFun C := ⟨toCutDisc C.1 C.2, C.1.region⟩
  left_inv Δ := Subtype.ext (cutDisc_ext (funext fun c => by simp [toCutDisc, ofCutDisc]) rfl)
  right_inv C := Subtype.ext (fourPointDisc_ext (by simp [toCutDisc, ofCutDisc]) rfl)

/-- **The complements agree**, up to the order of the four points, which is reversed for the
complement of a disc on the sphere. -/
theorem equiv_compl (Δ : {Δ : PD.CutDisc D // IsDrawn Δ}) :
    (∀ c, c ∈ (equiv D Δ).1.compl.inside ↔ Δ.1.compl.inside c = true) ∧
      ∀ k, (equiv D Δ).1.compl.exit k = Δ.1.compl.innerEnd (-k) :=
  ⟨fun c => by simp [equiv, ofCutDisc, FourPointDisc.compl], fun k => Δ.1.edge_innerEnd (-k)⟩

/-- **The sums of the signs inside agree.** -/
theorem insideWrithe_eq (Δ : {Δ : PD.CutDisc D // IsDrawn Δ}) (o : D.Orientation) :
    Δ.1.insideWrithe o.out = (equiv D Δ).1.insideWrithe o := by
  rw [PD.CutDisc.insideWrithe, FourPointDisc.insideWrithe, ← Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ => PD.signOf_out o c

end Published3.Links.FourPointDiscs
