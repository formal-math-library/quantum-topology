/-
A wide tube of the binding with strips in a page.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Fibration
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook

/-!
# A wide tube of the binding

The tube of a surgery on the binding of an open book is framed by the pages.  So is the tube of
twice the radius, and a page has a basis of arcs with strips that are straight in the wide tube.

## Main result

* `FurtherProofs.ContactClass.exists_wideBook`
-/

open Set FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : FloerAnalysis.BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {π : X.carrier → ℂ}

/-- **A wide tube with strips.**  The tube of twice the radius of that of a surgery on the binding
of an open book has strips in a page that cut it into a disc. -/
theorem exists_wideBook (hB : Manifold3.IsSupportingOpenBook.IsOpenBook X.orientation K π)
    (S : BindingSurgery X K π) :
    ∃ (T : Knot.Tube K) (d : ℕ) (δ : ℝ) (F : Fin d → ℝ × ℝ → X.carrier),
      (∀ s w, T 0 (s, w) = S.tube.1 0 (s, 2 * w)) ∧ IsStripBook X.orientation T π δ F := by
  have hT := Knot.Tube.scale_preservesOrientation S.isTwoHandle.1 (two_pos (α := ℝ))
  have hπ : ∀ i t (w : ℂ), w ≠ 0 →
      π (S.tube.1.scale 2 two_ne_zero i (t, w)) = w / (‖w‖ : ℂ) := fun i t w hw => by
    rw [Knot.Tube.scale_apply, S.tube.2 i t _ (mul_ne_zero (by norm_num) hw), norm_mul,
      Complex.norm_real, Real.norm_ofNat]
    push_cast
    exact mul_div_mul_left _ _ (by norm_num)
  obtain ⟨d, F, δ, Q, a, hF, hQ, g, hd, hg⟩ := exists_arcBasis one_pos hT hB.1 hπ
  exact ⟨_, d, δ, F, fun s w => by rw [Knot.Tube.scale_apply]; push_cast; rfl,
    one_pos, hB, hT, hπ, hF, ⟨Q, a, hQ⟩, g, hd, hg⟩

end FurtherProofs.ContactClass

end
