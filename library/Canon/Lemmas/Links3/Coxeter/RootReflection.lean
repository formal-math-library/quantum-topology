/-
The positive roots of a Coxeter group and their reflections.
-/
import Canon.Lemmas.GarsideBaxter.Artin.Root
import Canon.Published3.Coxeter.BilinearForm
import Canon.Published3.Coxeter.PositiveRoots

/-!
# Positive roots and their reflections

* `Published3.Coxeter.mem_positiveRoots_iff`: the positive roots are the translates of the simple
  roots with nonnegative coordinates.
* `Published3.Coxeter.reflection_single`: the reflection of a simple root is the simple reflection.
* `Published3.Coxeter.eq_of_reflection_eq`: a positive root is determined by its reflection.
-/

namespace Published3.Coxeter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {f g : B → ℝ}

/-- The two ways to say that a vector is a root. -/
theorem mem_rootSystem_iff : f ∈ rootSystem M ↔ GarsideBaxter.IsRoot M f := by
  constructor <;> rintro ⟨w, s, rfl⟩ <;> refine ⟨w, s, ?_⟩ <;> unfold root <;> congr!

/-- The positive roots are the roots with nonnegative coordinates. -/
theorem mem_positiveRoots_iff : f ∈ positiveRoots M ↔ GarsideBaxter.IsRoot M f ∧ 0 ≤ f :=
  and_congr_left fun _ => mem_rootSystem_iff

/-- The two reflections of a vector agree. -/
theorem reflectionOf_eq_reflection (M : CoxeterMatrix B) (f : B → ℝ) :
    GarsideBaxter.reflectionOf M f = reflection M f := by
  obtain rfl : ‹DecidableEq B› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- The simple roots are positive roots. -/
theorem single_mem_positiveRoots (M : CoxeterMatrix B) (s : B) :
    Pi.single s 1 ∈ positiveRoots M :=
  mem_positiveRoots_iff.2 ⟨GarsideBaxter.isRoot_single M s, Pi.single_nonneg.2 zero_le_one⟩

/-- The reflection of a simple root is the simple reflection. -/
theorem reflection_single (M : CoxeterMatrix B) (s : B) :
    reflection M (Pi.single s 1) = M.simple s := by
  rw [← reflectionOf_eq_reflection, GarsideBaxter.reflectionOf_single]

/-- Positive roots with the same reflection are equal. -/
theorem eq_of_reflection_eq (hf : f ∈ positiveRoots M) (hg : g ∈ positiveRoots M)
    (h : reflection M f = reflection M g) : f = g := by
  rw [mem_positiveRoots_iff] at hf hg
  rw [← reflectionOf_eq_reflection, ← reflectionOf_eq_reflection] at h
  exact GarsideBaxter.eq_of_reflectionOf_eq hf.1 hg.1 hf.2 hg.2 h

end Published3.Coxeter
