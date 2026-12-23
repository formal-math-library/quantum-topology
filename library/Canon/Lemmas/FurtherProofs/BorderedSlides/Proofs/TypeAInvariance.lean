/-
Invariance of the type A module of a manifold whose boundary is not a sphere.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSlides
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSlideModules

/-!
# Invariance of the type A module

Slides keep the module near the puncture.  So the type A module is an invariant of a bordered
manifold whose boundary has positive genus.

## Main results

* `FurtherProofs.BorderedSlides.typeAInvariant`: invariance of the type A module.
-/

open scoped Manifold ContDiff
open BorderedFloer FurtherProofs.BorderedInvariance

namespace FurtherProofs.BorderedSlides

/-- **Invariance of the type A module** of a manifold whose boundary has positive genus. -/
theorem typeAInvariant {k : ℕ} [NeZero k] {Z : PointedMatchedCircle k} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} (h : IsBorderedManifold Z o φ) :
    TypeAInvariant o φ := by
  have hk := NeZero.pos k
  obtain ⟨c, hc⟩ := Gluing.conj_homeomorph Z
  obtain ⟨L, -, hL⟩ := (BorderedNice.isBorderedManifold_neg h hc).exists_isAdmissible_represents
  have : NeZero L.genus := ⟨(Nat.add_pos_left hk _).ne'⟩
  exact BorderedInvariance.typeAInvariant (fun S T hS hT hst => hst.elim
    (haveNearModule_of_isBetaSlide hL hS hT)
    (.of_alphaSlide hk (fun S => haveNearModule_self hL) hL hS hT)) h

end FurtherProofs.BorderedSlides
