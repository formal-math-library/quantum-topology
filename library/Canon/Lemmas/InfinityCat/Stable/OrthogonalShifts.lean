import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Orthogonals of right exact maps are closed under shifts

The image of a right exact map of stable ∞-categories is, up to equivalence, closed under the
shifts of the homotopy category, so what receives nothing from it receives nothing from it in
any degree.

## Main results

* `InfinityCat.exists_iso_shift_of_isRightExact`
* `InfinityCat.eq_zero_of_orthogonal_of_isRightExact`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityFoundations

namespace InfinityCat

variable {C A : SSet.{u}} [Quasicategory C] [Quasicategory A] [HasShift (hoFunctor.obj A) ℤ]
  (φ : SuspensionIso A (shiftFunctor (hoFunctor.obj A) (1 : ℤ)))
  (hC : IsStableCategory C) (hA : IsStableCategory A) {F : C ⟶ A} (hF : SSet.IsRightExact F)
include φ hC hA hF

/-- The image of a right exact map is closed under shifts up to isomorphism. -/
theorem exists_iso_shift_of_isRightExact (n : ℤ) (a : C _⦋0⦌) :
    ∃ b : C _⦋0⦌, Nonempty ((hoObj (F.app _ a))⟦n⟧ ≅ hoObj (F.app _ b)) := by
  have hone : ∀ {x y : C _⦋0⦌}, IsSuspension C x y →
      Nonempty ((hoObj (F.app _ x))⟦(1 : ℤ)⟧ ≅ hoObj (F.app _ y)) := fun h =>
    nonempty_shift_iso_of_isSuspension φ (isSuspension_map
      ((isRightExact_iff_isColimitCocone F).1 hF _)
      (fun v hv => isZeroVertex_of_isStronglyInitial hA.exists_zero
        (isStronglyInitial_app_of_isRightExact hF (isStronglyInitial_of_isHomInitial hv.1))) h)
  induction n using Int.induction_on with
  | zero => exact ⟨a, ⟨(shiftFunctorZero _ ℤ).app _⟩⟩
  | succ n ih =>
    obtain ⟨b, ⟨e⟩⟩ := ih
    obtain ⟨c, hc⟩ := exists_isSuspension hC b
    obtain ⟨e'⟩ := hone hc
    exact ⟨c, ⟨(shiftFunctorAdd' _ (n : ℤ) 1 ((n : ℤ) + 1) rfl).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso e ≪≫ e'⟩⟩
  | pred n ih =>
    obtain ⟨b, ⟨e⟩⟩ := ih
    obtain ⟨c, hc⟩ := exists_isSuspension_to hC b
    obtain ⟨e'⟩ := hone hc
    exact ⟨c, ⟨(shiftFunctorAdd' _ (-(n : ℤ)) (-1) (-(n : ℤ) - 1) (by omega)).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (e ≪≫ e'.symm) ≪≫
        (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).app _⟩⟩

/-- **What receives nothing from the image of a right exact map receives nothing from it in any
degree.** -/
theorem eq_zero_of_orthogonal_of_isRightExact [Preadditive (hoFunctor.obj A)]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj A) n).Additive] {y : A _⦋0⦌}
    (hy : ∀ a, Subsingleton (hoObj (F.app (op ⦋0⦌) a) ⟶ hoObj y)) (a : C _⦋0⦌) (i : ℤ)
    (f : hoObj (F.app _ a) ⟶ (hoObj y)⟦i⟧) : f = 0 := by
  obtain ⟨b, ⟨e⟩⟩ := exists_iso_shift_of_isRightExact φ hC hA hF (-i) a
  refine (shiftFunctor _ (-i)).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono ((shiftFunctorCompIsoId _ i (-i) (by omega)).hom.app
    (hoObj y)), Limits.zero_comp, ← cancel_epi e.inv, Limits.comp_zero]
  exact @Subsingleton.elim _ (hy b) _ _

end InfinityCat
