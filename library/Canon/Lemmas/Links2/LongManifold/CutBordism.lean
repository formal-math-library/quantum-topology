import Canon.Lemmas.CobordismProgram.LongManifold.Cylinder
import Canon.Published2.LongManifold.Cuts

/-!
# Long manifolds near a cylindrical cut

## Main results

* `Published2.LongManifold.graphTranslate_graphTranslate`: the translation of a triple to a time
  does not depend on its own time.
* `Published2.LongManifold.IsCylindricalAt.exists_mem_iff`: near a cylindrical time a triple lies in
  the graph exactly if it does so after its translation to that time.
* `Published2.LongManifold.IsCylindricalAt.isTransverseAt`: a cylindrical time is regular.
* `Published2.LongManifold.IsCylindricalAt.isStructuredFamily`: the product of the line with the
  slice of a family at a cylindrical time is a structured family.
-/

open Bundle CobordismProgram HigherBord
open CobordismProgram.LongManifold (setTime setTime_setTime setTime_self graphTranslate_eq_setTime)

namespace Published2.LongManifold

variable {X : Type} {F : Type} {E : X → Type} {d l : ℕ} {G : Set (GraphInf F E 1 l)}
  {a : ExtSimplex l → ℝ}

/-- The translation of a triple to a given time does not change if the triple is translated
first. -/
theorem graphTranslate_graphTranslate (b c : ℝ) (z : GraphInf F E 1 l) :
    graphTranslate (b - graphTime (graphTranslate c z)) (graphTranslate c z) =
      graphTranslate (b - graphTime z) z := by
  simp only [graphTranslate_eq_setTime, add_sub_cancel, setTime_setTime]

/-- Near a cylindrical time a triple lies in the graph exactly if it does so after its translation
to that time. -/
theorem IsCylindricalAt.exists_mem_iff (h : IsCylindricalAt G a) :
    ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧ ∀ z : GraphInf F E 1 l,
      |graphTime z - a (graphParam z)| < ε (graphParam z) →
        (z ∈ G ↔ graphTranslate (a (graphParam z) - graphTime z) z ∈ G) := by
  obtain ⟨ε, hε, hpos, h⟩ := h
  have h₀ (s : ExtSimplex l) : |a s - a s| < ε s := by rw [sub_self, abs_zero]; exact hpos s
  refine ⟨ε, hε, hpos, fun z hz => ⟨fun hG => h z hG hz _ ?_, fun hG => ?_⟩⟩
  · rw [add_sub_cancel]
    exact h₀ _
  · rw [graphTranslate_eq_setTime, add_sub_cancel] at hG
    have h' := h _ hG (h₀ _) (graphTime z - a (graphParam z))
      (by rwa [LongManifold.graphTime_setTime, add_sub_cancel])
    rwa [graphTranslate_eq_setTime, LongManifold.graphTime_setTime, add_sub_cancel,
      setTime_setTime, setTime_self] at h'

/-- The condition with the translation of a triple to the time written as a change of the time. -/
private theorem IsCylindricalAt.setTime (h : IsCylindricalAt G a) :
    CobordismProgram.LongManifold.IsCylindricalAt G a := by
  obtain ⟨ε, hε, hpos, h⟩ := h.exists_mem_iff
  refine ⟨ε, hε, hpos, fun z hz => (h z hz).trans (Iff.of_eq (congrArg (· ∈ G) ?_))⟩
  rw [graphTranslate_eq_setTime, add_sub_cancel]

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- A structured family is transverse to a function at which it is cylindrical. -/
theorem IsCylindricalAt.isTransverseAt (h : IsCylindricalAt G a)
    (hG : IsStructuredFamily F E d Set.univ G) : IsTransverseAt G a := fun z hz hza =>
  LongManifold.isRegularLevel_of_isCylindricalAt hG h.setTime (graphParam z) z hz
    (Prod.ext (funext fun i => (congrArg z.1.1.2.1 (Subsingleton.elim i 0)).trans hza) rfl)

/-- The product of the line with the slice of a family at a cylindrical time is a structured
family. -/
theorem IsCylindricalAt.isStructuredFamily (h : IsCylindricalAt G a) (ha : ExtSimplex.IsSmooth a)
    (hG : IsStructuredFamily F E d Set.univ G) : IsStructuredFamily F E d Set.univ
      {z | graphTranslate (a (graphParam z) - graphTime z) z ∈ G} := by
  obtain ⟨A, hA, hAa⟩ := ha
  have e : {z | graphTranslate (a (graphParam z) - graphTime z) z ∈ G} =
      LongManifold.graphMove (fun _ s => A s) (fun _ _ => 0) G := by
    rw [LongManifold.graphMove_const hG (fun _ => hAa) (fun _ _ => rfl) h.setTime]
    ext z
    rw [Set.mem_ofPred_eq, graphTranslate_eq_setTime, add_sub_cancel]
    rfl
  rw [e]
  refine LongManifold.isStructuredFamily_graphMove ⟨hA.comp contDiff_snd, fun u s =>
    hasDerivAt_const u (A s)⟩ (fun _ _ => le_rfl) (fun _ => Iff.rfl) hG fun p _ => ?_
  have hp := LongManifold.isRegularLevel_of_isCylindricalAt hG h.setTime p.2
  rwa [← hAa] at hp

end Published2.LongManifold
