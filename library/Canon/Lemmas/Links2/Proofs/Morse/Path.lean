import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BirthInside
import Canon.Lemmas.Links2.Proofs.Morse.MorseFunction
import Canon.Published2.Morse.Path

/-!
# Paths of Morse functions

The proofs use paths of Morse functions that are smooth for all real times and whose members have a
given property `C` at the times between `0` and `1`.  The official paths of Morse functions are
smooth for the times between `0` and `1`.

## Main results

* `Published2.Links.Morse.isMorsePathIn_iff`: the paths of the proofs are the official ones that are
  smooth for all times and whose members have the property `C`.
* `Published2.Links.Morse.exists_isMorsePathIn_iff`: two functions are joined by a path of the
  proofs exactly when they are joined by an official path whose members have the property `C`.
-/

open Set Function FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.Links.Morse

/-- A smooth function on a manifold without boundary is a Morse function in the sense of the proofs
exactly when all its critical points are non-degenerate in the official sense. -/
theorem isMorseFunction_iff_allCriticalPointsNondegenerate {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Canon.IsMorseFunction (𝓡 n) f ↔ Manifold.AllCriticalPointsNondegenerate (𝓡 n) f :=
  isMorseFunction_iff.trans ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

/-- A family of functions that is smooth for the times between `0` and `1` runs through the same
functions as one that is smooth for all times and has the same ends. -/
theorem exists_contMDiff_of_isFunctionPath {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℝ} {F : ℝ → M → ℝ} (h : Manifold.IsFunctionPath I f g F) :
    ∃ P : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry P) ∧ P 0 = f ∧ P 1 = g ∧
      ∀ t, ∃ s ∈ Icc (0 : ℝ) 1, P t = F s := by
  refine ⟨fun t => F (Real.smoothTransition t), ?_, ?_, ?_, fun t =>
    ⟨_, ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, rfl⟩⟩
  · exact h.1.comp_contMDiff (f := fun q : ℝ × M => (q.2, Real.smoothTransition q.1))
      (contMDiff_snd.prodMk (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst))
      fun q => ⟨mem_univ _, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact (congrArg F Real.smoothTransition.zero).trans h.2.1
  · exact (congrArg F Real.smoothTransition.one).trans h.2.2

variable {M : Canon.ClosedOrientedManifold 3} {C : (M.carrier → ℝ) → Prop} {f g : M.carrier → ℝ}

/-- A family of functions on a closed 3-manifold is a path of Morse functions with the property `C`
in the sense of the proofs exactly when it is an official path of Morse functions, its members have
the property `C`, and it is smooth for all real times. -/
theorem isMorsePathIn_iff {P : ℝ → M.carrier → ℝ} :
    IsMorsePathIn C f g P ↔ Published2.Morse.IsMorsePath (𝓡 3) f g P ∧
      (∀ t ∈ Icc (0 : ℝ) 1, C (P t)) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry P) := by
  have key (h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry P)) (t : ℝ) :
      Canon.IsMorseFunction (𝓡 3) (P t) ↔ Manifold.AllCriticalPointsNondegenerate (𝓡 3) (P t) :=
    isMorseFunction_iff_allCriticalPointsNondegenerate
      (h.comp (contMDiff_const.prodMk contMDiff_id))
  constructor
  · rintro ⟨hP, hC, h0, h1⟩
    exact ⟨⟨⟨(hP.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn, h0, h1⟩,
      fun t ht => (key hP t).1 (hC t ht).1⟩, fun t ht => (hC t ht).2, hP⟩
  · rintro ⟨⟨⟨-, h0, h1⟩, hm⟩, hC, hP⟩
    exact ⟨hP, fun t ht => ⟨(key hP t).2 (hm t ht), hC t ht⟩, h0, h1⟩

/-- **Two functions on a closed 3-manifold are joined by a path of Morse functions with the property
`C`** in the sense of the proofs exactly when an official path of Morse functions, all with the
property `C`, leads from one to the other. -/
theorem exists_isMorsePathIn_iff :
    (∃ P, IsMorsePathIn C f g P) ↔ ∃ P, Published2.Morse.IsMorsePath (𝓡 3) f g P ∧
      ∀ t ∈ Icc (0 : ℝ) 1, C (P t) := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, (isMorsePathIn_iff.1 hP).1, (isMorsePathIn_iff.1 hP).2.1⟩
  · rintro ⟨F, hF, hC⟩
    obtain ⟨P, hP, h0, h1, hs⟩ := exists_contMDiff_of_isFunctionPath hF.isFunctionPath
    refine ⟨P, isMorsePathIn_iff.2 ⟨⟨⟨(hP.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn,
      h0, h1⟩, fun t _ => ?_⟩, fun t _ => ?_, hP⟩⟩
    · obtain ⟨s, hs, e⟩ := hs t
      rw [e]
      exact hF.nondegenerate s hs
    · obtain ⟨s, hs, e⟩ := hs t
      rw [e]
      exact hC s hs

end Published2.Links.Morse
