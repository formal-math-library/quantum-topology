/-
Maps of a 2-handlebody for a tube of the standard orientation.
-/
import Canon.Lemmas.DehnSurgery.ConjugateCorePair
import Canon.Lemmas.Kirby.TwoHandlebodyTransfer

/-!
# Tubes of the standard orientation

A 2-handlebody is built on a tube which preserves orientations: reflecting the solid tori of a
tube changes neither the parallels nor the handlebody.

## Main results

* `Kirby.IsTwoHandlebody.exists_preservesOrientation`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **A 2-handlebody has maps along a tube of the standard orientation.** -/
theorem IsTwoHandlebody.exists_preservesOrientation (h : IsTwoHandlebody L W o) :
    ∃ T : Knot.Tube L.toLink, T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        ∃ (φ : Trace (attachingMap T) ≃ₜ W) (g : EuclideanSpace ℝ (Fin 4) → W)
          (η : Fin n → ℂ × ℂ → W), IsTwoHandlebodyData o T φ g η := by
  obtain ⟨-, T, hlk, φ, g, η, hd⟩ := h
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  let flip : Bool → ℂ ≃ₗᵢ[ℝ] ℂ := fun b =>
    bif b then Complex.conjLIE else LinearIsometryEquiv.refl ℝ ℂ
  have hflip : ∀ (b : Bool) (p : ℝ × ℂ), Knot.Tube.discConjIf b p = (p.1, flip b p.2) := by
    intro b p; cases b <;> rfl
  obtain ⟨φ', h'⟩ := hd.exists_transfer (T.conjOn c) (Equiv.refl _) contDiff_id contDiff_id
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by simp [ContinuousLinearMap.det, LinearMap.det_id])
    (fun _ => LinearIsometryEquiv.refl ℝ ℂ) (fun i => flip (c i)) fun i a b _ => by
      rw [Knot.Tube.conjOn_apply, hflip]
      rfl
  exact ⟨T.conjOn c, hc, fun i => by rw [Knot.Tube.corePair_conjOn, hlk], φ', _, _, h'⟩

end Kirby

end
