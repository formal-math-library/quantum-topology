import Canon.Lemmas.FoamCategories.Webster.Proofs.TangleClasses
import Canon.Lemmas.FoamCategories.Webster.TangleDrawing

/-!
# Every ribbon tangle has a diagram in slices

A coloured ribbon tangle in `ℝ² × [0, 1]` can be moved such that every height of its projection has
at most one crossing, one cup or one cap. So it is composed of elementary tangles, and the diagrams
in slices `FoamCat.Webster.Diagram` are the diagrams of all ribbon tangles.

## Main results

* `FoamCat.Webster.Diagram.exists_drawsRibbon_isotopic_iff`: the ribbon tangles that have a diagram
  between two rows are those with these ends.
-/

universe w

open CategoryTheory TangleStacking ComparisonTheorems.RibbonTangleFunctor

namespace FoamCat.Webster

variable {P : Type w} {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}

/-- A nonempty type is the type of objects of a rigid monoidal category. -/
theorem exists_rightRigidCategory (P : Type w) [Nonempty P] :
    ∃ (_ : Category.{0} P) (_ : MonoidalCategory P), Nonempty (RightRigidCategory P) := by
  let _ : Category.{0} P :=
    { Hom _ _ := PUnit
      id _ := ⟨⟩
      comp _ _ := ⟨⟩ }
  let i (X Y : P) : X ≅ Y := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  let _ : MonoidalCategory P :=
    { tensorObj X _ := X
      tensorUnit := Classical.arbitrary P
      whiskerLeft _ _ _ _ := ⟨⟩
      whiskerRight _ _ := ⟨⟩
      tensorHom _ _ := ⟨⟩
      associator _ _ _ := i _ _
      leftUnitor _ := i _ _
      rightUnitor _ := i _ _ }
  have (X : P) : HasRightDual X :=
    { rightDual := X
      exact := { coevaluation' := ⟨⟩, evaluation' := ⟨⟩ } }
  exact ⟨_, _, ⟨{}⟩⟩

/-- Ribbon tangles are isotopic if there are no colours: then they are empty. -/
theorem isotopic_of_isEmpty [IsEmpty P] (K L : RibbonTangle P) : K.Isotopic L := by
  have hw (l l' : List (P × Bool)) : l = l' := by
    rw [List.eq_nil_iff_forall_not_mem.2 fun x (_ : x ∈ l) => isEmptyElim x.1,
      List.eq_nil_iff_forall_not_mem.2 fun x (_ : x ∈ l') => isEmptyElim x.1]
  have hb (M : RibbonTangle P) : IsEmpty (Fin M.bands) := Function.isEmpty fun b => M.label (.inl b)
  have ha (M : RibbonTangle P) : IsEmpty (Fin M.annuli) :=
    Function.isEmpty fun j => M.label (.inr j)
  exact ⟨hw _ _, hw _ _, fun p => p.2, .equivOfIsEmpty _ _, .equivOfIsEmpty _ _, isEmptyElim,
    isEmptyElim, contDiff_snd, fun _ => ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩,
    fun _ => rfl, ⟨1, one_pos, fun _ _ _ => rfl⟩, fun c => isEmptyElim c, isEmptyElim, isEmptyElim,
    isEmptyElim⟩

namespace Diagram

/-- **The diagrams in slices are the diagrams of all ribbon tangles.** A coloured ribbon tangle in
`ℝ² × [0, 1]` is isotopic to one that is drawn by a diagram from the row `r` to the row `s` exactly
when its ends are those of the two rows. -/
theorem exists_drawsRibbon_isotopic_iff (K : RibbonTangle P) :
    (∃ (T : Diagram r s) (L : RibbonTangle P), T.DrawsRibbon L ∧ L.Isotopic K) ↔
      K.source = rowList id r ∧ K.target = rowList id s := by
  constructor
  · rintro ⟨T, L, hL, h⟩
    exact ⟨h.1.symm.trans hL.source_eq, h.2.1.symm.trans hL.target_eq⟩
  · intro hK
    cases isEmpty_or_nonempty P
    · obtain rfl : n = 0 := by_contra fun h => isEmptyElim (r ⟨0, Nat.pos_of_ne_zero h⟩).1
      obtain rfl : m = 0 := by_contra fun h => isEmptyElim (s ⟨0, Nat.pos_of_ne_zero h⟩).1
      obtain rfl : r = s := Subsingleton.elim _ _
      exact ⟨nil r, _, rfl, isotopic_of_isEmpty _ _⟩
    · obtain ⟨_, _, ⟨_⟩⟩ := exists_rightRigidCategory P
      obtain ⟨e, -, he⟩ := exists_isotopyClasses_equiv_tangle (id : P → P)
      have h (M : RibbonTangle P) (hM : M.source = rowList id r ∧ M.target = rowList id s) :
          (recolour id M).source = rowList id r ∧ (recolour id M).target = rowList id s :=
        ⟨(List.map_id _).trans hM.1, (List.map_id _).trans hM.2⟩
      obtain ⟨T, hT⟩ := exists_draws Function.bijective_id (e r s (Quot.mk _ ⟨_, h K hK⟩))
      obtain ⟨L, hL⟩ := T.exists_drawsRibbon
      have hLK := (e r s).injective ((he T L (h L ⟨hL.source_eq, hL.target_eq⟩) hL _).1 hT)
      exact ⟨T, L, hL, (recolour_isotopic_iff Function.injective_id).1 (Between.hom_eq_iff.1
        (congrArg (Quot.lift Between.hom fun _ _ h => Between.hom_eq_iff.2 h) hLK))⟩

end Diagram

end FoamCat.Webster
