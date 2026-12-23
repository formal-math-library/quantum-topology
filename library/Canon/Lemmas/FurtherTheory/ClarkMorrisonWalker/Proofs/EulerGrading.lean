/-
The grading of the disoriented cobordism category by the Euler characteristic.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Degree
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Realisation
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Proofs.UndottedCategory

/-!
# The grading by the Euler characteristic

Clark, Morrison and Walker take surfaces without dots, over a ring in which two is invertible, and
grade them by the Euler characteristic.  The grading of the dotted theory is theirs: its part of
degree `n` is spanned by the smooth surfaces without dots whose Euler characteristic is `n`.

## Main results

* `ClarkMorrisonWalker.DisCob.ofDegree_eq_span_eulerCharacteristic`
-/

open AlgebraicTopology

namespace ClarkMorrisonWalker

variable {S T : DisorientedSmoothing}

/-- A handle has the degree of the dot which it replaces. -/
theorem DisorientedSurface.degree_handled (Y : DisorientedSurface S T) :
    Y.handled.degree = Y.degree := by
  let _ := Fintype.ofFinite Y.Region
  have h : ∑ᶠ r, (Y.euler r - 2 * (Y.dots r : ℤ)) =
      ∑ᶠ r, Y.euler r - 2 * ∑ᶠ r, (Y.dots r : ℤ) := by
    simp only [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.mul_sum]
  show ∑ᶠ r, (Y.euler r - 2 * (Y.dots r : ℤ)) - _ - 2 * ∑ᶠ _ : Y.Region, ((0 : ℕ) : ℤ) =
    ∑ᶠ r, Y.euler r - _ - _
  rw [h, Nat.cast_zero, finsum_zero, mul_zero, sub_zero, sub_right_comm]

/-- **The grading by the Euler characteristic.**  If two is invertible, the morphisms of degree `n`
of the dotted theory are the combinations of the smooth disoriented surfaces without dots whose
Euler characteristic is `n`. -/
theorem DisCob.ofDegree_eq_span_eulerCharacteristic (R : Type) [CommRing R] [Invertible (2 : R)]
    (ω : Rˣ) (n : ℤ) (S T : DisorientedSmoothing) :
    ofDegree R ω n S T = Submodule.span R {z | ∃ (M : SmoothCobordism S T)
      (Y : DisorientedSurface S T), M.HasType Y ∧ (∀ r, M.dots r = 0) ∧
        eulerCharacteristic M.carrier = n ∧ z = ofSurface Y} := by
  have key : ∀ (M : SmoothCobordism S T) (Y : DisorientedSurface S T), M.HasType Y →
      (∀ r, M.dots r = 0) → Y.degree = eulerCharacteristic M.carrier := fun M Y h h₀ => by
    simp [h.degree_eq, h₀]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨f, hf, rfl⟩
    induction f using Quotient.ind with | _ Y => ?_
    obtain ⟨M, hM⟩ := SmoothCobordism.exists_smoothCobordism Y.handled
    have h₀ : ∀ r, M.dots r = 0 := fun r => by
      obtain ⟨-, e, -, -, -, h⟩ := hM
      exact (h r).2.symm
    refine Eq.mpr (congrArg (· ∈ _) (ofSurface_eq_handled Y)) (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨M, Y.handled, hM, h₀, ?_, rfl⟩))
    exact (key M _ hM h₀).symm.trans (Y.degree_handled.trans hf)
  · rintro _ ⟨M, Y, hM, h₀, hn, rfl⟩
    exact ⟨DisorientedCobordism.mk Y, (key M Y hM h₀).trans hn, rfl⟩

end ClarkMorrisonWalker
