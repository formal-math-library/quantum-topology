/-
The deformed cube of a code with labelled components along the third Reidemeister move.
-/
import Canon.Lemmas.Diagram.SignAssignment
import Canon.Lemmas.Khovanov.DeformedInvariance
import Canon.Lemmas.KhovanovR3.DeformedFlip

/-!
# The deformed complex along the third Reidemeister move

A tracked move of a strand across a triangle keeps the numbers of positive and of negative
crossings and, for suitable signs, the deformed complex up to filtered homotopy equivalence.

## Main results

* `KhovanovB.exists_signs_of_isTrackedMove_triangle`: the third move.
-/

namespace KhovanovB

open FilteredComplex Diagram Diagram.PD CubeCommutes

variable {ι R : Type*} [CommRing R] {X Y : LabelledCode ι}

/-- **The deformed complex along the third Reidemeister move.**  Some signs of the code before
the move give a complex equivalent to that of the code after it, for any of its signs. -/
theorem exists_signs_of_isTrackedMove_triangle (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    {τ : Bool × Bool × Bool} (h : IsTrackedMove (.inr (.inr τ)) X Y) (w : ι → R)
    (s : Y.code.Crossing → ℤˣ)
    (hs : ∀ d : Y.code.Dart, s d.1 * s (Y.code.edge d).1 =
      if Y.code.isOver d = Y.code.isOver (Y.code.edge d) then -1 else 1) :
    ∃ t : X.code.Crossing → ℤˣ,
      (∀ d : X.code.Dart, t d.1 * t (X.code.edge d).1 =
        if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1) ∧
      FilteredHomotopyEquiv (labelledDifferential Y w s) (labelledFiltration R Y)
        (labelledDifferential X w t) (labelledFiltration R X) := by
  have hor := h.isOrientedMove
  have hpos : (Finset.univ.filter fun c => Y.code.sign Y.orient c = 1).card =
      (Finset.univ.filter fun c => X.code.sign X.orient c = 1).card :=
    card_filter_sign_eq_of_isOrientedMove_triangle hor 1
  have hneg : (Finset.univ.filter fun c => Y.code.sign Y.orient c = -1).card =
      (Finset.univ.filter fun c => X.code.sign X.orient c = -1).card :=
    card_filter_sign_eq_of_isOrientedMove_triangle hor (-1)
  obtain ⟨tm, tb, mb⟩ := τ
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hoa, hoc, -, -, -, hiso⟩ := h
  have hov : ¬ (X.code.isOver a = X.code.isOver b ∧ X.code.isOver b = X.code.isOver c) := by
    rintro ⟨e1, e2⟩
    rw [← e1, hoa, hoc] at e2
    exact Bool.noConfusion e2
  obtain ⟨hl, e, r, hedge, hover, htrack⟩ := hiso
  have hvia : (X.code.conjEdge (X.code.trianglePerm a b c)).IsIsoVia Y.code e r :=
    ⟨hl, hedge, hover⟩
  have hT : KhovanovR3.IsTriangle X.code a b c := ⟨hab, hbc, hac, h₁, h₂, h₃⟩
  have hF := KhovanovR3.isFlipVia_of_conjEdge hT rfl hvia
  obtain ⟨t, ht⟩ := hX.exists_signs
  refine ⟨t, ht, ?_⟩
  obtain ⟨s', hs', key⟩ := KhovanovR3.exists_signs_filteredHomotopyEquiv_of_isFlipVia (R := R) ht
    hT hF hl hX hY hov (fun a => w (X.label a)) (fun a => w (Y.label a))
    (fun d => congrArg w (congrArg Prod.snd (htrack d.1 d.2)))
    (2 * ((Finset.univ.filter fun c => X.code.sign X.orient c = -1).card : ℤ) -
      ((Finset.univ.filter fun c => X.code.sign X.orient c = 1).card : ℤ))
  refine (filteredHomotopyEquiv_labelled_signs hY w hs hs').trans ?_
  unfold labelledFiltration
  rw [hpos, hneg]
  exact key.symm

end KhovanovB
