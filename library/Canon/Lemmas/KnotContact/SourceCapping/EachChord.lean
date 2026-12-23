/-
The capping operators of Ekholm, Etnyre, Ng and Sullivan at each chord and all other capping
operators.
-/
import Canon.Lemmas.KnotContact.SourceCapping.Joined

/-!
# The capping operators at each chord

At each chord there is a capping operator of the source.  After a full turn, if the degree is
positive, it is a capping operator, and it is joined to every other one by capping operators.

## Main results

* `KnotContact.ReebChord.nonempty_sourceCapping`: the operators of the source exist.
* `KnotContact.ReebChord.exists_isPath`: every capping operator is joined to them.
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The constant path. -/
theorem CappingOperator.isPath_const {c : ReebChord K} (C : CappingOperator J c) :
    IsPath fun _ => C where
  contDiff_frame := C.contDiff_frame.comp contDiff_snd
  contDiffOn_potential := C.contDiffOn_potential.comp contDiff_snd.contDiffOn fun _ h => h.2
  exists_eq_far := ⟨0, fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩⟩
  exists_isPositive _ := C.exists_isPositive.imp fun _ h => .of_forall fun _ => h

namespace ReebChord

/-- Each chord has oriented capping operators of the source. -/
theorem nonempty_sourceCapping (hJ : IsCylindrical J) (hl : IsLifted J) (h : HasMorseChords K)
    (c : ReebChord K) : Nonempty (SourceCapping (c.cappingEnds J)) :=
  let ⟨P⟩ := c.nonempty_closingPath hJ hl h
  let ⟨S, _⟩ := P.exists_sourceCapping
  ⟨S⟩

/-- **At each chord** there are capping operators of the source, and each of them, after a full turn
if the degree is positive, is a capping operator `C`.  A path of capping operators leads from `C` to
every other one or to the same with the opposite orientation; the orientations agree exactly in the
first case. -/
theorem exists_isPath (hJ : IsCylindrical J) (hl : IsLifted J) (h : HasMorseChords K)
    (c : ReebChord K) : Nonempty (SourceCapping (c.cappingEnds J)) ∧
      ∀ S : SourceCapping (c.cappingEnds J), ∃ C : CappingOperator J c,
        C.frame = S.completed.frame ∧ C.potential = S.completed.potential ∧ S.Corresponds C ∧
          ∀ C' : CappingOperator J c,
            ∃ A, CappingOperator.IsPath A ∧ A 0 = C ∧ (A 1 = C' ∨ A 1 = C'.reorient (-1)) ∧
              (S.Corresponds C' ↔ A 1 = C') := by
  refine ⟨c.nonempty_sourceCapping hJ hl h, fun S => ?_⟩
  obtain ⟨C, hF, hB, hC⟩ := S.exists_cappingOperator hJ hl h
  refine ⟨C, hF, hB, (hC C).2 ⟨_, C.isPath_const, rfl, rfl⟩, fun C' => ?_⟩
  by_cases hC' : S.Corresponds C'
  · obtain ⟨A, hA, h0, h1⟩ := (hC C').1 hC'
    exact ⟨A, hA, h0, .inl h1, fun _ => h1, fun _ => hC'⟩
  · obtain ⟨A, hA, h0, h1⟩ := C.exists_path h C'
    exact ⟨A, hA, h0, h1, fun h2 => absurd h2 hC', fun h2 => (hC C').2 ⟨A, hA, h0, h2⟩⟩

end ReebChord

end KnotContact

end
