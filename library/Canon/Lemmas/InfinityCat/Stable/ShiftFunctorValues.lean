import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.SuspensionCorners
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension

/-!
# The shift functors of a stable ∞-category

A stable ∞-category has shift functors.  Their values are unique up to isomorphism in the homotopy
category, each of them inverts the other there, and they send exactly the zero objects to zero
objects (Lurie, *Higher algebra*, Section 1.1.2).

## Main results

* `InfinityCat.exists_areShiftFunctors`
* `InfinityCat.nonempty_iso_of_areShiftFunctors`
* `InfinityCat.nonempty_iso_suspension_loop`, `InfinityCat.nonempty_iso_loop_suspension`
* `InfinityCat.isZeroVertex_suspension_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- In a stable ∞-category loop squares and suspension squares are the same. -/
theorem loopDiagrams_eq_suspensionDiagrams (hC : IsStableCategory C) :
    loopDiagrams C = suspensionDiagrams C := by
  refine Subfunctor.ext (funext fun d => Set.ext fun σ => ?_)
  exact ⟨fun h f => ⟨⟨(h f).1.1, (hC.pullback_iff_pushout _ _ (h f).1.1).1 (h f).1.2⟩, (h f).2⟩,
    fun h f => ⟨⟨(h f).1.1, (hC.pullback_iff_pushout _ _ (h f).1.1).2 (h f).1.2⟩, (h f).2⟩⟩

/-- The value of a suspension functor is a suspension. -/
theorem isSuspension_app_of_areShiftFunctors {S L : C ⟶ C} (h : AreShiftFunctors C S L)
    (c : C _⦋0⦌) : IsSuspension C c (S.app _ c) := by
  obtain ⟨⟨s, h₀, h₁⟩, -⟩ := h
  exact ⟨(s.app _ c).1, (s.app _ c).2,
    (evalAt_app_eq_homOfVertex_app _ _).symm.trans (congrArg (fun φ => φ.app _ c) h₀),
    (evalAt_app_eq_homOfVertex_app _ _).symm.trans (congrArg (fun φ => φ.app _ c) h₁)⟩

/-- In a stable ∞-category an object is the suspension of the value of a loop functor on it. -/
theorem isSuspension_app_loop_of_areShiftFunctors (hC : IsStableCategory C) {S L : C ⟶ C}
    (h : AreShiftFunctors C S L) (c : C _⦋0⦌) : IsSuspension C (L.app _ c) c := by
  obtain ⟨-, l, h₀, h₁⟩ := h
  exact ⟨(l.app _ c).1, loopDiagrams_eq_suspensionDiagrams hC ▸ (l.app _ c).2,
    (evalAt_app_eq_homOfVertex_app _ _).symm.trans (congrArg (fun φ => φ.app _ c) h₁),
    (evalAt_app_eq_homOfVertex_app _ _).symm.trans (congrArg (fun φ => φ.app _ c) h₀)⟩

/-- **A stable ∞-category has shift functors.** -/
theorem exists_areShiftFunctors (hC : IsStableCategory C) :
    ∃ S L : C ⟶ C, AreShiftFunctors C S L := by
  have := hC.quasicategory
  obtain ⟨s, hs⟩ := exists_suspensionSection hC
  obtain ⟨l, hl⟩ : ∃ l : C ⟶ (loopDiagrams C : SSet.{u}),
      l ≫ (loopDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1) = 𝟙 C := by
    rw [loopDiagrams_eq_suspensionDiagrams hC]
    exact (exists_section_of_hasLiftingProperty_boundary _
      (hasLiftingProperty_suspensionLastCorner hC)).imp fun _ h => h.1
  exact ⟨_, _, ⟨s, hs, rfl⟩, l, hl, rfl⟩

variable {S L S' L' : C ⟶ C}

/-- **The values of shift functors are unique up to isomorphism in the homotopy category.** -/
theorem nonempty_iso_of_areShiftFunctors (hC : IsStableCategory C)
    (h : AreShiftFunctors C S L) (h' : AreShiftFunctors C S' L') (c : C _⦋0⦌) :
    Nonempty (hoObj (S.app _ c) ≅ hoObj (S'.app _ c)) ∧
      Nonempty (hoObj (L.app _ c) ≅ hoObj (L'.app _ c)) :=
  ⟨(nonempty_iso_iff_of_isSuspension hC (isSuspension_app_of_areShiftFunctors h c)
      (isSuspension_app_of_areShiftFunctors h' c)).1 ⟨Iso.refl _⟩,
    (nonempty_iso_iff_of_isSuspension hC (isSuspension_app_loop_of_areShiftFunctors hC h c)
      (isSuspension_app_loop_of_areShiftFunctors hC h' c)).2 ⟨Iso.refl _⟩⟩

/-- The suspension of the loop object of `c` is `c`. -/
theorem nonempty_iso_suspension_loop (hC : IsStableCategory C)
    (h : AreShiftFunctors C S L) (c : C _⦋0⦌) :
    Nonempty (hoObj (S.app _ (L.app _ c)) ≅ hoObj c) :=
  (nonempty_iso_iff_of_isSuspension hC (isSuspension_app_of_areShiftFunctors h _)
    (isSuspension_app_loop_of_areShiftFunctors hC h c)).1 ⟨Iso.refl _⟩

/-- The loop object of the suspension of `c` is `c`. -/
theorem nonempty_iso_loop_suspension (hC : IsStableCategory C)
    (h : AreShiftFunctors C S L) (c : C _⦋0⦌) :
    Nonempty (hoObj (L.app _ (S.app _ c)) ≅ hoObj c) :=
  (nonempty_iso_iff_of_isSuspension hC (isSuspension_app_loop_of_areShiftFunctors hC h _)
    (isSuspension_app_of_areShiftFunctors h c)).2 ⟨Iso.refl _⟩

/-- **Suspension is not degenerate: it kills zero objects alone.** -/
theorem isZeroVertex_suspension_iff (hC : IsStableCategory C)
    (h : AreShiftFunctors C S L) (c : C _⦋0⦌) :
    IsZeroVertex C (S.app _ c) ↔ IsZeroVertex C c := by
  have := hC.quasicategory
  refine ⟨fun hc => ?_, fun hc =>
    isZeroVertex_of_isSuspension hc (isSuspension_app_of_areShiftFunctors h c)⟩
  obtain ⟨z, hz⟩ := hC.exists_zero
  have hz' := isZeroVertex_of_isSuspension hz (isSuspension_app_of_areShiftFunctors h z)
  obtain ⟨e⟩ := (nonempty_iso_iff_of_isSuspension hC (isSuspension_app_of_areShiftFunctors h z)
    (isSuspension_app_of_areShiftFunctors h c)).2 ⟨(isZero_hoObj hz').iso (isZero_hoObj hc)⟩
  exact isZeroVertex_of_iso e hz

end InfinityCat

end
