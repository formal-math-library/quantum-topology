/-
1-morphisms of the centre between neutral half-braided objects among the marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Neutral
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkCommutes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkedPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.FullUnit

/-!
# 1-morphisms between neutral objects

Neutral half-braided objects among the marked objects extend to all 1-morphisms between marked
objects. Every 1-morphism of the centre between the extended objects respects their marks, and it
commutes with the trivialisations.

## Main results

* `FurtherProofs.EmergentFermions.mem_of_neutral`
* `FurtherProofs.EmergentFermions.commutes_evenHom`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

open Restriction

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  {hD : MD.IsLinear k} {hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)}
  {L : TensorLaws (marked μ).monoidal} {X X' : HalfBraided (marked μ).monoidal}
  {q : (MarkedBraiding.ofHalfBraiding X.braiding).Extension}
  {q' : (MarkedBraiding.ofHalfBraiding X'.braiding).Extension}

set_option backward.isDefEq.lazyWhnfCore false in
/-- **1-morphisms between neutral objects respect the marks.** -/
theorem mem_of_neutral (t : (markedPair μ hD hs L).Neutral X)
    (t' : (markedPair μ hD hs L).Neutral X') (g : fullBraided q ⟶ fullBraided q') :
    (marked μ).Mem X.obj.mark X'.obj.mark
      (Hom.hom (R := (marked μ).full) (TwoHalfBraiding.Hom.hom g)) := by
  let R := marked μ
  let Y := fullUnit U (oddObject μ hD).mark
  let l : Y.obj ⟶ Y.obj := ⟨s, trivial⟩
  have hl : R.Mem (oddObject μ hD).mark (oddObject μ hD).mark s :=
    Hom.mem (TwoHalfBraiding.Hom.hom (oddMarkHom μ hD hs))
  have h := cellsCommute_of_inverseSquares (Y := Y.braiding) (l := l)
    (f := TwoHalfBraiding.Hom.hom g)
    (κ := iso (R := R.full) X.obj.mark.1) (κ' := iso (R := R.full) X'.obj.mark.1)
    (fun θ => by
      obtain ⟨η, hη⟩ := exists_rightMap₂_unit (Cell.val (R := R.full) θ)
      exact ⟨⟨η⟩, Cell.ext hη⟩)
    (n := (fullBraided q).braiding.squares) (n' := (fullBraided q').braiding.squares)
    (e := fullIso q t.odd) (e' := fullIso q' t'.odd) ?_ ?_ (TwoHalfBraiding.Hom.natural g)
  · exact congrArg (Cell.val (R := R.full)) h
  · have e := fullBraiding_squares q (y := Y.obj) (z := Y.obj) l hl
    rw [show (fullBraided q).braiding.squares l = _ from e]
    exact Cell.ext (congrArg (Cell.val (R := R)) t.loop)
  · have e := fullBraiding_squares q' (y := Y.obj) (z := Y.obj) l hl
    rw [show (fullBraided q').braiding.squares l = _ from e]
    exact Cell.ext (congrArg (Cell.val (R := R)) t'.loop)

/-- **1-morphisms between neutral objects commute with the trivialisations**, if the extensions join
those at the unit and at the odd object. -/
theorem commutes_evenHom (L' : TensorLaws (marked μ).full.monoidal)
    {t : (markedPair μ hD hs L).Neutral X} {t' : (markedPair μ hD hs L).Neutral X'}
    (hq : q.Joins t.unit t.odd) (hq' : q'.Joins t'.unit t'.odd)
    (g : fullBraided q ⟶ fullBraided q') : t.Commutes t' (evenHom g (mem_of_neutral t t' g)) :=
  have h := squareComm_evenHom_unit L' hq hq' t.act t'.act (mem_of_neutral t t' g)
  ⟨h, squareComm_evenHom hq hq' h⟩

end FurtherProofs.EmergentFermions

end
