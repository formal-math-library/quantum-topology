/-
Invariants of marked 3-manifolds depend on the class of the curve only.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueJoined

/-!
# Changes of the curve of a marked manifold

A diffeomorphism of marked 3-manifolds need not carry the curve to the curve: for an invariant it is
enough that all double covers have the same values on the two curves.

## Main results

* `InstantonKnot.Marked.apply_eq_of_hasSign`: marked manifolds with the same invariant.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot.Marked

/-- **An invariant of marked manifolds** depends on the class of the curve modulo two only. -/
theorem apply_eq_of_hasSign {X : Type*} {χ : Marked → X}
    (hχ : ∀ {A B : Marked}, A.IsDiffeo B → χ A = χ B) {A B : Marked} (hg : A.genus = B.genus)
    (F : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y) (hF : A.orientation.Preserves B.orientation F)
    (hs : SameClassOn univ A.surface (B.surface ∘ F))
    (hd : SameClassOn univ A.grading (B.grading ∘ F))
    (h : ∀ r e, HasSign r B.curve e → HasSign r (F '' A.curve) e) : χ A = χ B := by
  have h0 : IsTransverseCurve (𝓡 3) (fun _ : B.Y => -1) (F '' A.curve) :=
    isTransverseCurve_image (isTransverseCurve_neg_one A.isTransverseCurve) contMDiff_const
      F.injective.injOn fun y _ => ⟨F.contMDiff.contMDiffAt,
        (F.mfderivToContinuousLinearEquiv (by simp) y).injective, .rfl⟩
  obtain ⟨κ, h1, h2, h3, h4, h5⟩ := exists_curve_pushOff B.orientation
    ⟨B.contMDiff_surface, B.norm_surface⟩ B.isTransverseCurve B.odd_ncard h0
  let C := B.change ⟨B.contMDiff_surface, B.norm_surface⟩ B.regular_surface
    ⟨B.contMDiff_grading, B.norm_grading⟩ h1 h2
  have hA : BoundsModTwo (symmDiff (F '' A.curve) κ) :=
    boundsModTwo_symmDiff B.orientation h0 h1 h4.symm fun ρ ε hε => by
      obtain ⟨ε', hε'⟩ := exists_hasSign B.isTransverseCurve ρ
      exact hε.unique (h ρ ε' hε') ▸ h5 ρ ε' hε'
  have hB : BoundsModTwo (symmDiff (id '' B.curve) κ) := by
    rw [image_id]
    exact boundsModTwo_symmDiff B.orientation B.isTransverseCurve h1 h3.symm h5
  have hAC : A.IsDiffeo C := ⟨hg, F, hF, hs, hd, hA⟩
  have hBC : B.IsDiffeo C := ⟨rfl, .refl _ _ _, fun y => B.orientation.preservesAt_id y,
    .refl _ _, .refl _ _, hB⟩
  exact (hχ hAC).trans (hχ hBC).symm

end FurtherProofs.InstantonKnot.Marked
