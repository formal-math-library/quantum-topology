/-
The capping operators of Ekholm, Etnyre and Sullivan at all chords, all other capping operators and
the signs of discs.
-/
import Canon.Lemmas.KnotContact.ReversedOrientation
import Canon.Lemmas.KnotContact.SourceCapping.DiscSigns
import Canon.Lemmas.KnotContact.SourceCapping.EachChord

/-!
# Signs of discs for all capping operators

A choice of capping operators of the source at all chords orients all rigid discs.  Every other
choice of capping operators is joined to it, up to the orientations at some chords, and gives each
disc the same sign up to those of its chords.

## Main results

* `KnotContact.SourceCapping.exists_isPath_and_hasSign_iff`: the operators of the source at all
  chords, all other operators, and the signs of discs.
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- A change of the orientation, made twice, changes nothing. -/
theorem CappingOperator.reorient_reorient {c : ReebChord K} (C : CappingOperator J c) (u : ℤˣ) :
    (C.reorient u).reorient u = C := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [reorient]
  · rw [reorient, if_neg (by decide), reorient, if_neg (by decide)]
    exact congrArg (fun o => ({ C with orientation := o } : CappingOperator J c))
      (neg_neg C.orientation)

/-- **Other orientations** of the capping operators multiply the sign of a disc by those of its
chords. -/
theorem ConeDisc.hasSign_reorient_iff (h : HasMorseChords K) (D : ConeDisc K J)
    (C : ∀ c : ReebChord K, CappingOperator J c) (t : ReebChord K → ℤˣ) (σ : ℤˣ) :
    D.HasSign (fun c => (C c).reorient (t c)) σ ↔
      D.HasSign C (σ * t D.positive * ∏ j, t (D.negative j)) := by
  have h1 : σ * t D.positive * (∏ j, t (D.negative j)) * t D.positive * ∏ j, t (D.negative j) =
      σ := by
    rw [mul_right_comm (σ * t D.positive), mul_assoc σ, Int.units_mul_self, mul_one, mul_assoc,
      Int.units_mul_self, mul_one]
  refine ⟨fun hσ => ?_, fun hσ => h1 ▸ hσ.reorient h t⟩
  have h2 := hσ.reorient h t
  simpa only [CappingOperator.reorient_reorient] using h2

/-- **The capping operators of Ekholm, Etnyre and Sullivan and all others.**  There are such
operators `S` at all chords.  After a full turn at the chords of positive degree they are capping
operators `C`, and discs have the same signs for both.  All other capping operators `C'` are joined
to them by paths of capping operators, up to signs `t` of their orientations, and the signs of discs
for `C'` are those for `S`, up to the signs `t` of the chords. -/
theorem SourceCapping.exists_isPath_and_hasSign_iff (hJ : IsCylindrical J) (hl : IsLifted J)
    (h : HasMorseChords K) : (∀ c : ReebChord K, Nonempty (SourceCapping (c.cappingEnds J))) ∧
      ∀ S : ∀ c : ReebChord K, SourceCapping (c.cappingEnds J),
        ∃ C : ∀ c : ReebChord K, CappingOperator J c,
        (∀ c, (C c).frame = (S c).completed.frame ∧ (C c).potential = (S c).completed.potential) ∧
        (∀ (D : ConeDisc K J) (σ : ℤˣ), D.HasSourceSign S σ ↔ D.HasSign C σ) ∧
        ∀ C' : ∀ c : ReebChord K, CappingOperator J c, ∃ t : ReebChord K → ℤˣ,
          (∀ c, ∃ A, CappingOperator.IsPath A ∧ A 0 = C c ∧ A 1 = (C' c).reorient (t c)) ∧
          ∀ (D : ConeDisc K J) (σ : ℤˣ), D.HasSourceSign S σ ↔
            D.HasSign C' (σ * t D.positive * ∏ j, t (D.negative j)) := by
  refine ⟨fun c => (c.exists_isPath hJ hl h).1, fun S => ?_⟩
  choose C hF hB hC hA using fun c : ReebChord K => (c.exists_isPath hJ hl h).2 (S c)
  refine ⟨C, fun c => ⟨hF c, hB c⟩, fun D σ => D.hasSourceSign_iff hl h hC σ, fun C' => ?_⟩
  have ht (c : ReebChord K) : ∃ (u : ℤˣ) (A : ℝ → CappingOperator J c),
      CappingOperator.IsPath A ∧ A 0 = C c ∧ A 1 = (C' c).reorient u := by
    obtain ⟨A, h1, h2, h3 | h3, -⟩ := hA c (C' c)
    exacts [⟨1, A, h1, h2, h3.trans (if_pos rfl).symm⟩, ⟨-1, A, h1, h2, h3⟩]
  choose t ht using ht
  refine ⟨t, ht, fun D σ => ?_⟩
  rw [← D.hasSign_reorient_iff h]
  exact D.hasSourceSign_iff hl h
    (fun c => ((S c).corresponds_iff_exists_isPath hl h (hC c) _).2 (ht c)) σ

end KnotContact

end
