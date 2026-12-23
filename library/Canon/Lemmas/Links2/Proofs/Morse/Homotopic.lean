import Canon.Lemmas.HandleCalculus.Proofs.Ends.Family
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling
import Canon.Lemmas.Links2.Proofs.Morse.Path

/-!
# Functions joined by a path of Morse functions

Two functions are called Morse homotopic in the proofs when a family, smooth for all real times,
joins them whose members at the times between `0` and `1` are Morse functions.  On a manifold with a
standard field at its ends the family is moreover tame: its members increase along the field
outside a compact set.

## Main results

* `Published2.Links.Morse.areMorseHomotopic_iff`: two functions are Morse homotopic exactly when an
  official path of Morse functions leads from one to the other.
* `Published2.Links.Morse.ends_areMorseHomotopic_iff`: with ends, exactly when some tame family is
  an official path of Morse functions.
* `Published2.Links.Morse.ends_areMorseHomotopic_iff_of_compactSpace`: on a compact manifold every
  official path will do.
-/

open Set Filter Function HandleCalculus
open scoped Manifold ContDiff

namespace Published2.Links.Morse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f g : M → ℝ}

/-- A family of functions that is smooth for all real times is an official path of Morse functions
exactly when it has the right ends and its members between the times `0` and `1` are Morse functions
in the sense of the proofs. -/
theorem isMorsePath_iff {P : ℝ → M → ℝ}
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry P)) :
    Published2.Morse.IsMorsePath (𝓡 n) f g P ↔
      (∀ t ∈ Icc (0 : ℝ) 1, Canon.IsMorseFunction (𝓡 n) (P t)) ∧ P 0 = f ∧ P 1 = g := by
  have key (t : ℝ) :
      Canon.IsMorseFunction (𝓡 n) (P t) ↔ Manifold.AllCriticalPointsNondegenerate (𝓡 n) (P t) :=
    isMorseFunction_iff_allCriticalPointsNondegenerate
      (hP.comp (contMDiff_const.prodMk contMDiff_id))
  constructor
  · rintro ⟨⟨-, h0, h1⟩, hm⟩
    exact ⟨fun t ht => (key t).2 (hm t ht), h0, h1⟩
  · rintro ⟨hm, h0, h1⟩
    exact ⟨⟨(hP.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn, h0, h1⟩,
      fun t ht => (key t).1 (hm t ht)⟩

/-- An official path of Morse functions runs through the same functions as one that is smooth for
all real times. -/
theorem exists_isMorsePath_contMDiff {F : ℝ → M → ℝ}
    (hF : Published2.Morse.IsMorsePath (𝓡 n) f g F) :
    ∃ P : ℝ → M → ℝ, Published2.Morse.IsMorsePath (𝓡 n) f g P ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry P) ∧
      ∀ t, ∃ s ∈ Icc (0 : ℝ) 1, P t = F s := by
  obtain ⟨P, hP, h0, h1, hs⟩ := exists_contMDiff_of_isFunctionPath hF.isFunctionPath
  refine ⟨P, ⟨⟨(hP.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn, h0, h1⟩,
    fun t _ => ?_⟩, hP, hs⟩
  obtain ⟨s, hs, e⟩ := hs t
  rw [e]
  exact hF.nondegenerate s hs

/-- **Two functions on a manifold without boundary are Morse homotopic** in the sense of the proofs
exactly when an official path of Morse functions leads from one to the other. -/
theorem areMorseHomotopic_iff :
    AreMorseHomotopic n f g ↔ ∃ F, Published2.Morse.IsMorsePath (𝓡 n) f g F := by
  constructor
  · rintro ⟨H, hH, h⟩
    exact ⟨H, (isMorsePath_iff hH).2 h⟩
  · rintro ⟨F, hF⟩
    obtain ⟨P, h, hP, -⟩ := exists_isMorsePath_contMDiff hF
    exact ⟨P, hP, (isMorsePath_iff hP).1 h⟩

/-- On a manifold with a standard field at its ends, two functions are Morse homotopic in the sense
of the proofs exactly when some tame family is an official path of Morse functions from one to the
other. -/
theorem ends_areMorseHomotopic_iff (E : Ends n M) :
    E.AreMorseHomotopic f g ↔
      ∃ F, E.IsTameFamily F ∧ Published2.Morse.IsMorsePath (𝓡 n) f g F :=
  exists_congr fun _ => and_congr_right fun h => (isMorsePath_iff h.contMDiff).symm

/-- On a compact manifold without boundary every smooth family is tame, and two functions are Morse
homotopic in the sense of the proofs exactly when an official path of Morse functions leads from one
to the other. -/
theorem ends_areMorseHomotopic_iff_of_compactSpace [CompactSpace M] (E : Ends n M) :
    E.AreMorseHomotopic f g ↔ ∃ F, Published2.Morse.IsMorsePath (𝓡 n) f g F := by
  rw [ends_areMorseHomotopic_iff]
  constructor
  · rintro ⟨F, -, hF⟩
    exact ⟨F, hF⟩
  · rintro ⟨F, hF⟩
    obtain ⟨P, h, hP, -⟩ := exists_isMorsePath_contMDiff hF
    refine ⟨P, ⟨hP, fun t => ⟨?_, ?_, ?_⟩, fun t => ?_⟩, h⟩ <;>
      simp [Ends.top, Ends.bot]

end Published2.Links.Morse
