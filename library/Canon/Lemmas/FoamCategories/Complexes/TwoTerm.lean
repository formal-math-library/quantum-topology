/-
Cochain complexes whose terms vanish outside one or two degrees.
-/
import Mathlib.Algebra.Homology.Double

/-!
# Complexes in one or two degrees

A cochain complex whose terms outside the degree `i` are zero objects is the single complex on its
term in degree `i`, and one whose terms outside two neighbouring degrees are zero objects is the
double complex of its differential between them.  The image of a Rickard complex in a category of
foams is of this kind, the ladders with a label out of range being zero.

## Main results

* `FoamCat.nonempty_iso_single_of_isZero`, `FoamCat.nonempty_iso_double_of_isZero`.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace FoamCat

variable {V : Type*} [Category V] [HasZeroMorphisms V] [HasZeroObject V]

/-- A cochain complex with zero terms outside the degree `i` is the single complex on any object
isomorphic to its term there. -/
theorem nonempty_iso_single_of_isZero (K : CochainComplex V ℤ) (i : ℤ) {X : V} (φ : K.X i ≅ X)
    (hz : ∀ j, j ≠ i → IsZero (K.X j)) :
    Nonempty (K ≅ (single V (ComplexShape.up ℤ) i).obj X) := by
  have hd : ∀ j, (ComplexShape.up ℤ).Rel i j → φ.inv ≫ K.d i j = 0 := fun j hj =>
    (hz j fun h => by subst h; simp at hj).eq_of_tgt _ _
  have : ∀ j, IsIso ((mkHomFromSingle φ.inv hd).f j) := by
    intro j
    by_cases h : j = i
    · subst h
      rw [mkHomFromSingle_f]
      infer_instance
    · exact ⟨0, (isZero_single_obj_X _ i X j h).eq_of_src _ _, (hz j h).eq_of_src _ _⟩
  have := Hom.isIso_of_components (mkHomFromSingle φ.inv hd)
  exact ⟨(asIso (mkHomFromSingle φ.inv hd)).symm⟩

/-- A cochain complex with zero terms outside the degrees `i` and `i + 1` is the double complex
of any morphism isomorphic to its differential between them. -/
theorem nonempty_iso_double_of_isZero (K : CochainComplex V ℤ) {i i' : ℤ}
    (h : (ComplexShape.up ℤ).Rel i i') {X₀ X₁ : V} (f : X₀ ⟶ X₁) (φ₀ : K.X i ≅ X₀)
    (φ₁ : K.X i' ≅ X₁) (hcomm : φ₀.inv ≫ K.d i i' = f ≫ φ₁.inv)
    (hz : ∀ j, j ≠ i → j ≠ i' → IsZero (K.X j)) :
    Nonempty (K ≅ double f h) := by
  have hne : i ≠ i' := fun e => by subst e; simp at h
  have hd : ∀ k, (ComplexShape.up ℤ).Rel i' k → φ₁.inv ≫ K.d i' k = 0 := fun k hk => by
    refine (hz k (fun e => ?_) fun e => ?_).eq_of_tgt _ _
    · simp only [ComplexShape.up_Rel] at h hk
      omega
    · simp only [ComplexShape.up_Rel] at hk
      omega
  let g := mkHomFromDouble h hne φ₀.inv φ₁.inv hcomm hd
  have : ∀ j, IsIso (g.f j) := by
    intro j
    by_cases h₀ : j = i
    · subst h₀
      rw [mkHomFromDouble_f₀]
      infer_instance
    · by_cases h₁ : j = i'
      · subst h₁
        rw [mkHomFromDouble_f₁]
        infer_instance
      · exact ⟨0, (isZero_double_X f h j h₀ h₁).eq_of_src _ _, (hz j h₀ h₁).eq_of_src _ _⟩
  have := Hom.isIso_of_components g
  exact ⟨(asIso g).symm⟩

end FoamCat
