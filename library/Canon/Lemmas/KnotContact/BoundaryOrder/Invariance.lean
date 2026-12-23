/-
Invariance of the Legendrian algebra of a conormal torus, in the order of the boundary.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.StableTame
import Canon.Lemmas.KnotContact.RegularStructure
import Canon.Lemmas.NgDGA.GeneratorCount
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDifferentials

/-!
# Invariance of the Legendrian algebra

Along the real line the differential is one by frames.  So it squares to zero, its algebra does not
change under isotopies of the knot, and it is the framed knot algebra if the algebra along the real
line is.

## Main results

* `Supplements.isSemifree_conormalDifferential`: the differential squares to zero.
* `Supplements.isStableTameIsomorphic_of_isotopicB`: invariance under isotopies.
* `Supplements.isStableTameIsomorphic_differentialGen_of_turnWords`
-/

open KnotContact NgDGA
open KnotContact.Windows (IsSemifree)

noncomputable section

namespace Supplements

variable {K K' : SpaceKnot} {J J' : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
  {d' : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')}

/-- Reeb chords have degree at most two. -/
theorem degree_le_two (c : ReebChord K) : c.degree ≤ 2 := by
  unfold ReebChord.degree
  split_ifs <;> decide

/-- **The differential squares to zero.** -/
theorem isSemifree_conormalDifferential (h : IsConormalDifferential K J d) :
    IsSemifree ReebChord.degree d := by
  obtain ⟨_, h'⟩ := h.exists_isFramedDifferential
  simpa only [turnWords_turnWords] using
    isSemifree_backwards turnVariables h'.isSemifree degree_le_two

/-- **The Legendrian algebra is invariant** under isotopies of the knot. -/
theorem isStableTameIsomorphic_of_isotopicB (hK : K.IsotopicB K')
    (h : IsConormalDifferential K J d) (h' : IsConormalDifferential K' J' d') :
    IsStableTameIsomorphic ReebChord.degree d ReebChord.degree d' := by
  have := h.1.transverse.1.hasMorseChords.finite_reebChord
  have := h'.1.transverse.1.hasMorseChords.finite_reebChord
  obtain ⟨_, hf⟩ := h.exists_isFramedDifferential
  obtain ⟨_, hf'⟩ := h'.exists_isFramedDifferential
  simpa using isStableTameIsomorphic_turnWords degree_le_two hf.isSemifree degree_le_two
    hf'.isSemifree (isStableTameIsomorphic_of_relations hK hf hf')

/-- The Legendrian algebra is the framed knot algebra if the algebra along the real line is. -/
theorem isStableTameIsomorphic_differentialGen_of_turnWords (h : IsConormalDifferential K J d)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w)
    (h' : IsStableTameIsomorphic ReebChord.degree (fun c => turnWords (d c)) Generator.degree
      (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1 w)) :
    IsStableTameIsomorphic ReebChord.degree d Generator.degree
      (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1 w) := by
  have := h.1.transverse.1.hasMorseChords.finite_reebChord
  have : Finite (Generator (Fin n)) := Finite.of_equiv _ (genEquiv (Fin n))
  obtain ⟨_, hf⟩ := h.exists_isFramedDifferential
  have h1 := isStableTameIsomorphic_turnWords degree_le_two hf.isSemifree Generator.degree_le_two
    (FurtherTheorems.ConormalAugmentation.isSemifree_differentialGen _ _ _ _ w) h'
  simp only [turnWords_turnWords] at h1
  exact isStableTameIsomorphic_trans h1 (isStableTameIsomorphic_turnWords_differentialGen hw)

end Supplements
