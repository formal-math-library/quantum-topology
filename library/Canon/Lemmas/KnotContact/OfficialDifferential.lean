/-
The differentials of a conormal torus as sums over discs.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.DiscSums

/-!
# Differentials as sums over discs

The differentials of `KnotContact.IsConormalDifferential` are sums over the classes of rigid discs
of sign, weight and word.  For a structure that is standard far away in `ℝ³` they are the
differentials by frames, with the words read backwards and in the variables `U / λ` and `U / μ`.

## Main results

* `KnotContact.IsConormalDifferential.isFramedDifferential`: a differential is one by frames.
* `KnotContact.IsFramedDifferential.exists_isConormalDifferential`: a differential by frames gives a
  differential.
* `KnotContact.IsStandardRegular.exists_isConormalDifferential`: such data have a differential.
* `ContactCurves.ConormalDGA.isConormalDifferential_negate`: the differential with some
  generators negated is again a differential.
-/

open ComplementaryLemmas Supplements
open ContactCurves.ConormalDGA (isSumOverClasses_rescale rescale unitMonomial)

noncomputable section

namespace ComplementaryLemmas

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- Sums with the words up the real line are those in the order of the boundary, read backwards. -/
theorem hasDiscSums_lineWord_iff : HasDiscSums (lineWord (J := J)) d ↔
    HasDiscSums (boundaryWord (J := J)) fun c => reverseWords (d c) := by
  have h (D : ConeDisc K J) : reverseWords (boundaryWord D) = lineWord D := by
    rw [← backwards_lineWord (RingHom.id Coefficient), reverseWords_reverseWords]
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simpa only [backwards_lineWord] using hd.map reverseWords
  · simpa only [h, reverseWords_reverseWords] using hd.map reverseWords

/-- The words may be read backwards before or after the generators are multiplied by monomials. -/
theorem reverseWords_rescale (u : ReebChord K → ℤˣ × (Fin 3 → ℤ))
    (p : FreeAlgebra Coefficient (ReebChord K)) :
    reverseWords (rescale u p) = rescale u (reverseWords p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp [ContactCurves.ConormalDGA.rescale]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- **Sums with some generators negated**: reverse an equation of each of their capping
operators. -/
theorem HasDiscSums.negate (h : HasDiscSums (boundaryWord (J := J)) d) (hK : HasMorseChords K)
    (t : ReebChord K → ℤˣ) : HasDiscSums (boundaryWord (J := J)) fun c =>
      unitMonomial (t c, 0) • rescale (fun a => (t a, 0)) (d c) := by
  have h' : HasDiscSums (lineWord (J := J)) fun c => reverseWords (d c) :=
    hasDiscSums_lineWord_iff.2 (by simpa using h)
  obtain ⟨N, hN, cap, path, w, hw, hd⟩ := (hasDiscSums_iff_framed hK).1 h'
  obtain ⟨cap', hcap⟩ := exists_hasFramedSign_mul cap t
  have h2 : HasDiscSums (lineWord (J := J)) fun c =>
      reverseWords (unitMonomial (t c, 0) • rescale (fun a => (t a, 0)) (d c)) := by
    refine (hasDiscSums_iff_framed hK).2 ⟨N, hN, cap', path, w, hw, fun c => ?_⟩
    simpa [reverseWords_rescale] using isSumOverClasses_rescale (fun a => (t a, 0))
      (value' := fun D σ m => D.HasFramedSign cap' σ ∧ D.HasWeight hN path hw (turnExponents m))
      (fun D σ m hv => ⟨hcap D σ hv.1, by simpa using hv.2⟩) (hd c)
  simpa using hasDiscSums_lineWord_iff.1 h2

end ComplementaryLemmas

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- **A differential is one by frames** in the variables `U / λ` and `U / μ`, for a structure that
is standard far away in `ℝ³`. -/
theorem IsConormalDifferential.isFramedDifferential (h : IsConormalDifferential K J d)
    (hJ : IsStandardRegular K J) : IsFramedDifferential K J fun c => turnWords (d c) :=
  (isConormalDifferential_iff.1 h).2.isFramedDifferential hJ

/-- **A differential by frames gives a differential**, with the generators multiplied by powers of
`U` and with the variables `U / λ` and `U / μ`. -/
theorem IsFramedDifferential.exists_isConormalDifferential (h : IsFramedDifferential K J d) :
    ∃ k : ReebChord K → ℤ, IsConormalDifferential K J fun c => turnWords
      (unitMonomial (1, ![0, 0, k c]) •
        ContactCurves.ConormalDGA.rescale (fun a => (1, ![0, 0, -k a])) (d c)) :=
  have ⟨k, hk⟩ := exists_hasDiscSums_of_isFramedDifferential h
  ⟨k, isConormalDifferential_iff.2 ⟨h.1.isRegularStructure, hk⟩⟩

/-- **Regular data that are standard far away in `ℝ³` have a differential.** -/
theorem IsStandardRegular.exists_isConormalDifferential (h : IsStandardRegular K J) :
    ∃ d, IsConormalDifferential K J d :=
  have ⟨d, hd⟩ := exists_hasDiscSums h
  ⟨d, isConormalDifferential_iff.2 ⟨h.isRegularStructure, hd⟩⟩

end KnotContact

namespace ContactCurves.ConormalDGA

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- **Negating some generators gives a differential again**: reverse an equation of each of their
capping operators. -/
theorem isConormalDifferential_negate {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    (h : IsConormalDifferential K J d) (t : ReebChord K → ℤˣ) :
    IsConormalDifferential K J fun c =>
      unitMonomial (t c, 0) • rescale (fun a => (t a, 0)) (d c) :=
  have ⟨hJ, hd⟩ := isConormalDifferential_iff.1 h
  isConormalDifferential_iff.2 ⟨hJ, hd.negate hJ.transverse.1.hasMorseChords t⟩

end ContactCurves.ConormalDGA
