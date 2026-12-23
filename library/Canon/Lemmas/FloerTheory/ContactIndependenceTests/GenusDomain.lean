import Canon.Lemmas.FloerAnalysis.UnknotTrace.Example
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType

/-!
# Closed fibres of genus less than two

The class of an open book is read off a fibration with closed fibres of genus two or more.  A
closed surface has one genus, so a fibre of genus zero or one leaves that domain; the circle factor
of the zero surgery on the unknot, whose fibres are spheres, is such a fibration.

## Main results

* `FloerTheory.ContactIndependenceTests.not_exists_two_le`: a closed surface of genus less than two
  is none of genus two or more.
* `FloerTheory.ContactIndependenceTests.exists_two_le_iff`: for a closed surface of genus `h` the
  condition of genus two or more says `2 ≤ h`.
* `FloerTheory.ContactIndependenceTests.isOfType_factorFibre`: the fibres of the circle factor of
  the surgered unknot are spheres.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric FloerAnalysis FloerAnalysis.UnknotTrace

namespace FloerTheory.ContactIndependenceTests

/-- A closed surface of genus less than two is not also one of genus at least two. -/
theorem not_exists_two_le {S : Type*} [TopologicalSpace S] {h : ℕ}
    (hS : Surface.IsOfType S h 0 0) (hh : h < 2) :
    ¬ ∃ g, 2 ≤ g ∧ Surface.IsOfType S g 0 0 := by
  rintro ⟨g, hg, hg'⟩
  have := hS.genus_unique hg'
  omega

/-- For a closed surface of genus `h` the condition says `2 ≤ h`. -/
theorem exists_two_le_iff {S : Type*} [TopologicalSpace S] {h : ℕ}
    (hS : Surface.IsOfType S h 0 0) :
    (∃ g, 2 ≤ g ∧ Surface.IsOfType S g 0 0) ↔ 2 ≤ h :=
  ⟨fun ⟨_, hg, hg'⟩ => hS.genus_unique hg' ▸ hg, fun hh => ⟨h, hh, hS⟩⟩

/-- The standard surfaces of genus two and three satisfy it. -/
theorem exists_two_le_standard :
    (∃ g, 2 ≤ g ∧ Surface.IsOfType (Surface.standard 2) g 0 0) ∧
      ∃ g, 2 ≤ g ∧ Surface.IsOfType (Surface.standard 3) g 0 0 :=
  ⟨⟨2, le_rfl, Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩,
    3, by norm_num, Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩

/-- The fibre of the circle factor of `S² × S¹` over `1` is the sphere. -/
def factorFibreHomeomorph :
    ↥{y : N3 | ((factors y).2 : ℂ) = 1} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun y := (factors y.1).1
  invFun v := ⟨factors.symm (v, 1), by simp⟩
  left_inv y := by
    apply Subtype.ext
    have h : (factors y.1).2 = 1 := Subtype.ext y.2
    show factors.symm ((factors y.1).1, 1) = y.1
    rw [← h]
    exact factors.symm_apply_apply y.1
  right_inv v := by simp
  continuous_toFun :=
    (continuous_fst.comp factors.contMDiff.continuous).comp continuous_subtype_val
  continuous_invFun :=
    (factors.symm.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
      fun v => by simp

/-- The fibres of the circle factor are closed surfaces of genus zero. -/
theorem isOfType_factorFibre :
    Surface.IsOfType ↥{y : sideBased.carrier | (((factors y).2 : Circle) : ℂ) = 1} 0 0 0 :=
  Surface.isOfType_of_homeomorph_standard
    (factorFibreHomeomorph.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))

/-- So the circle factor is outside the domain of the class of an open book. -/
theorem not_two_le_factorFibre :
    ¬ ∃ g, 2 ≤ g ∧
      Surface.IsOfType ↥{y : sideBased.carrier | (((factors y).2 : Circle) : ℂ) = 1} g 0 0 :=
  not_exists_two_le isOfType_factorFibre zero_lt_two

end FloerTheory.ContactIndependenceTests

end
