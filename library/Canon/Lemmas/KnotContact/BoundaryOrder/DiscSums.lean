/-
Sums over the discs of a conormal torus in the order of the boundary.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Rescale
import Canon.Lemmas.KnotContact.BoundaryOrder.Variables
import Canon.Lemmas.KnotContact.DualField.Comparison
import Canon.Lemmas.KnotContact.FramedDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RegularDifferential

/-!
# Sums over discs in the order of the boundary

The moduli spaces of discs run the boundary down the real line, and the weights by frames run it up.
So sums over discs of sign, weight for a dual field and word, in the order of the boundary, give a
differential by frames when the words are read backwards and the variables become `U / λ` and
`U / μ`.  Conversely a differential by frames gives such sums when the generators are multiplied by
powers of `U`.

## Main results

* `ComplementaryLemmas.isSumOverClasses_turnWords`: sums over classes with the variables changed.
* `ComplementaryLemmas.HasDiscSums.isFramedDifferential`: sums over discs give a differential by frames.
* `ComplementaryLemmas.exists_hasDiscSums_of_isFramedDifferential`: a differential by frames gives sums.
* `ComplementaryLemmas.exists_hasDiscSums`: regular data have such sums.
-/

open Supplements KnotContact Manifold
open ContactCurves.ConormalDGA (exists_hasFramedWeight isSumOverClasses_rescale rescale
  unitMonomial)
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- Backwards the word of a disc up the real line is that in the order of the boundary. -/
theorem backwards_lineWord (θ : Coefficient →+* Coefficient) (D : ConeDisc K J) :
    backwards θ (lineWord D) = boundaryWord D := by
  rw [lineWord_eq_prod, backwards_word, boundaryWord]

/-- Backwards the word in the order of the boundary is that up the real line. -/
theorem turnWords_boundaryWord (D : ConeDisc K J) : turnWords (boundaryWord D) = lineWord D := by
  rw [← backwards_lineWord turnVariables]
  exact turnWords_turnWords _

/-- **A sum over classes with the variables changed** is one with the other exponents and with the
words read backwards. -/
theorem isSumOverClasses_turnWords {counted : ConeDisc K J → Prop}
    {same : ConeDisc K J → ConeDisc K J → Prop} {value : ConeDisc K J → ℤˣ → (Fin 3 → ℤ) → Prop}
    {v : FreeAlgebra Coefficient (ReebChord K)} :
    IsSumOverClasses counted same (fun D σ m => value D σ (turnExponents m))
        boundaryWord v ↔
      IsSumOverClasses counted same value lineWord (turnWords v) := by
  constructor
  · rintro ⟨n, D, σ, m, h1, h2, h3, rfl⟩
    exact ⟨n, D, σ, fun i => turnExponents (m i), h1, h2, h3, by
      simp only [map_sum, map_smulₛₗ, turnVariables_single, turnWords_boundaryWord]⟩
  · rintro ⟨n, D, σ, m, h1, h2, h3, h4⟩
    refine ⟨n, D, σ, fun i => turnExponents (m i), by simpa using h1, h2, by simpa using h3, ?_⟩
    rw [← turnWords_turnWords v, h4]
    simp only [map_sum, map_smulₛₗ, turnVariables_single, backwards_lineWord]

/-- **Sums over discs give a differential by frames** in the variables `U / λ` and `U / μ`, for a
structure that is standard far away in `ℝ³`. -/
theorem HasDiscSums.isFramedDifferential
    (h : HasDiscSums (boundaryWord (J := J)) d)
    (hJ : IsStandardRegular K J) : IsFramedDifferential K J fun c => turnWords (d c) := by
  obtain ⟨N, hN, cap, path, w, hw, hd⟩ :=
    (hasDiscSums_iff_framed hJ.transverse.1.hasMorseChords).1 h
  obtain ⟨framed, -, hf⟩ := hw.exists_framedPaths hN path
  refine ⟨hJ, N, hN, cap, framed, fun c => isSumOverClasses_turnWords.1 ?_⟩
  obtain ⟨n, D, σ, m, hD, hinj, hall, hsum⟩ := hd c
  have key {D : ConeDisc K J} {m : Fin 3 → ℤ} (h : D.HasWeight hN path hw m) :
      D.HasFramedWeight hN framed m := (hf D m h.2.1).1 h
  exact ⟨n, D, σ, m, fun i => ⟨(hD i).1, (hD i).2.1, key (hD i).2.2⟩, hinj, fun E hE =>
    (hall E hE).imp fun i h => ⟨h.1, h.2.1, key h.2.2⟩, hsum⟩

/-- **A differential by frames gives sums over discs**, with the generators multiplied by powers of
`U` and with the variables `U / λ` and `U / μ`. -/
theorem exists_hasDiscSums_of_isFramedDifferential (h : IsFramedDifferential K J d) :
    ∃ k : ReebChord K → ℤ, HasDiscSums (boundaryWord (J := J)) fun c =>
      turnWords (unitMonomial (1, ![0, 0, k c]) • rescale (fun a => (1, ![0, 0, -k a])) (d c)) := by
  obtain ⟨hJ, N, hN, cap, path, hd⟩ := h
  choose n D σ m hD hinj hall hsum using hd
  have := hJ.transverse.1.hasMorseChords.finite_reebChord
  obtain ⟨w, hw, hT⟩ := exists_isDualField hJ.transverse.1 fun i : Σ c, Fin (n c) => D i.1 i.2
  obtain ⟨framed, hf, hfw⟩ := hw.exists_framedPaths hN fun c => (path c).toCappingCoord
  obtain ⟨k, hk⟩ := exists_hasFramedWeight (hN := hN) hf
  refine ⟨k, (hasDiscSums_iff_framed hJ.transverse.1.hasMorseChords).2 ⟨N, hN, cap,
    fun c => (path c).toCappingCoord, w, hw, fun c => ?_⟩⟩
  have e := isSumOverClasses_rescale (fun a => (1, ![0, 0, -k a]))
    (value := fun D σ m => D.HasFramedSign cap σ ∧ D.HasFramedWeight hN path m ∧
      Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) D.interior (rays w))
    (value' := fun D σ m => D.HasFramedSign cap σ ∧
      D.HasWeight hN (fun c => (path c).toCappingCoord) hw m)
    (fun D σ m hv => ⟨by simpa using hv.1, (hfw D _ hv.2.2).2 ?_⟩)
    ⟨n c, D c, σ c, m c, fun i => ⟨(hD c i).1, (hD c i).2.1, (hD c i).2.2, hT ⟨c, i⟩⟩, hinj c,
      fun E hE => (hall c E hE).imp fun i h =>
        ⟨h.1, h.2.1, h.2.2, h.1.transverse_rays hw.contDiff (hT ⟨c, i⟩)⟩, hsum c⟩
  · rw [show (-(![0, 0, -k c]) : Fin 3 → ℤ) = ![0, 0, k c] by
      funext i; fin_cases i <;> simp,
      ← turnWords_turnWords (unitMonomial (1, ![0, 0, k c]) • _)] at e
    exact isSumOverClasses_turnWords.2 e
  · convert hk D hv.2.1 using 1
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    fin_cases l <;> simp [sub_eq_add_neg, add_assoc]

/-- **Regular data have sums over discs.** -/
theorem exists_hasDiscSums (h : IsStandardRegular K J) :
    ∃ d : ReebChord K → FreeAlgebra Coefficient (ReebChord K),
      HasDiscSums (boundaryWord (J := J)) d :=
  have ⟨_, hd⟩ := h.exists_isFramedDifferential
  have ⟨_, hk⟩ := exists_hasDiscSums_of_isFramedDifferential hd
  ⟨_, hk⟩

end ComplementaryLemmas
