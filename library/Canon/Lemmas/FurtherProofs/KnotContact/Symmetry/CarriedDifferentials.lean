/-
Isometries carry differentials along.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CommonDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Approximations

/-!
# Differentials and isometries

A linear isometry from one knot to another carries the discs for one structure to those for its
image, and capping operators to capping operators.  So the image has a differential with the same
numbers of discs.

## Main result

* `KnotContact.IsFramedDifferential.exists_carry`
-/

open Set

noncomputable section

namespace KnotContact

/-- **Isometries carry differentials along.** -/
theorem IsFramedDifferential.exists_carry {K K' : SpaceKnot} (σ : KnotIsometry K K')
    {J : Phase → Phase →L[ℝ] Phase} {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    (hd : IsFramedDifferential K J d) : ∃ d', IsFramedDifferential K' (σ.carry J) d' ∧
      ∀ c w, wordTotal (w.map σ.chord) (d' (σ.chord c)) = wordTotal w (d c) := by
  obtain ⟨hJ, N, hN, cap, path, hd⟩ := hd
  have hJ' := σ.isRegularStructure_carry hJ
  obtain ⟨p, hp⟩ := hJ'.transverse.1.hasMorseChords.exists_hasMorseLinkChords
  obtain ⟨N', hN'⟩ := exists_isSeifertNormal K'
  obtain ⟨R, hR⟩ := hN'.exists_isTorusFrame
  have hcap (c' : ReebChord K') : ∃ C : FramedCapping (σ.carry J) c', ∀ c, σ.chord c = c' →
      C.toEndOperator = (cap c).toEndOperator.conj σ.coordinates σ.frameSigns := by
    obtain ⟨c, rfl⟩ := σ.bijective_chord.2 c'
    obtain ⟨C, hC⟩ := σ.exists_framedCapping (cap c)
    exact ⟨C, fun d hd => σ.bijective_chord.1 hd ▸ hC⟩
  choose cap' hcap' using hcap
  let path' (c : ReebChord K') : FramedPath K' N' c := (hR.nonempty_framedPath hN' c).some
  choose d' hd' using Thin.exists_isSumOverClasses hJ' hp ⟨N', hN', R, hR, hp.notMem⟩ path' cap'
  refine ⟨d', ⟨hJ', N', hN', cap', path', hd'⟩, fun c w => ?_⟩
  have h : AgreesOver univ K' K' := fun s _ => ⟨s, .of_forall fun _ => rfl⟩
  have hD (D : ConeDisc K' (σ.carry J)) : D.IsOver univ :=
    ⟨⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ _ => trivial⟩
  exact (σ.wordTotal_eq_of_positive h h (fun c _ => hcap' _ c rfl)
    (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun c _ => ⟨⟨trivial, trivial⟩, rfl⟩))
    ⟨trivial, trivial⟩ (fun D _ _ => hD _) (fun D _ _ => hD D) (hd c) (hd' _)).symm

end KnotContact

end
