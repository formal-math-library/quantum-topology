/-
The blackboard framing of one component of a framed link, in both descriptions.
-/
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.Links3.Proofs.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Framing
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy
import Canon.Published3.Knot.BlackboardComponent

/-!
# The blackboard framing of one component

`Canon.BraidTwist.IsBlackboardAt` compares the framing of a component with the horizontal normal
field of its projection, and the official `Published3.IsBlackboardAt` with the vertical field.  The
two fields can be turned into each other, so both say the same.

## Main results

* `Published3.Links.BlackboardComponent.isBlackboardAt_iff`: the two notions agree.
-/

noncomputable section

open Real

namespace Published3.Links.BlackboardComponent

private abbrev vertical : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ => EuclideanSpace.single 2 1

/-- Along a curve with immersed projection the horizontal normal field can be turned into the
vertical field. -/
theorem areFramingsHomotopic_vertical {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Canon.IsShadowImmersed γ) :
    Canon.AreFramingsHomotopic γ (Canon.blackboardField γ) vertical := by
  have hf : ∀ s : ℝ, Canon.IsFraming γ fun t => (1 - s) • Canon.blackboardField γ t +
      s • vertical t := fun s => by
    have hv : !₂[0, 0, 1] = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    have h := hγ.isFraming_normalField (b := fun _ => 1 - s) (c := fun _ => s) contDiff_const
      contDiff_const (fun _ => rfl) (fun _ => rfl) fun _ => by
        by_contra! h
        linarith
    unfold Canon.normalField at h
    rwa [hv] at h
  exact Canon.areFramingsHomotopic_of_segment (by simpa using hf 0) (by simpa using hf 1)
    fun s _ => (hf s).ne_smul_deriv

/-- **The blackboard framing of one component.** The framing of a component of a framed link is the
blackboard framing up to homotopy in one description exactly when it is in the other. -/
theorem isBlackboardAt_iff {n : ℕ} (F : Canon.SpatialFramedLink)
    (e : Fin n ≃ Fin F.numComponents) (i : Fin n) :
    Canon.BraidTwist.IsBlackboardAt F (e i) ↔
      IsBlackboardAt (Knot.FramedLink.ofPeriodOneFramed F e) i := by
  let γ := F.curve (e i)
  have h0 : Canon.AreFramingsHomotopic γ (F.framing (e i)) vertical ↔
      IsBlackboardAt (Knot.FramedLink.ofPeriodOneFramed F e) i := areFramingsHomotopic_iff
  have key : (∀ t, ¬(deriv γ t 0 = 0 ∧ deriv γ t 1 = 0)) →
      Canon.AreFramingsHomotopic γ (Canon.blackboardField γ) vertical := fun h =>
    areFramingsHomotopic_vertical ⟨F.smooth _, F.periodic _, fun t => by
      by_contra! ht
      exact h t ⟨by nlinarith [sq_nonneg (deriv γ t 1)], by nlinarith [sq_nonneg (deriv γ t 0)]⟩⟩
  rw [← h0]
  constructor <;> rintro ⟨G, hG, hf, hv, hw⟩
  · refine .trans ⟨G, hG, hf, hv, hw⟩ (key fun t ht => (hf 1).ne_smul_deriv t 0 ?_)
    have hb : Canon.blackboardField γ t = !₂[-(deriv γ t 1), deriv γ t 0, 0] := rfl
    rw [hw, hb, ht.1, ht.2]
    ext j
    fin_cases j <;> simp
  · refine .trans ⟨G, hG, hf, hv, hw⟩ (key fun t ht => ?_).symm
    have hne : deriv γ t 2 ≠ 0 := fun h2 => F.deriv_ne_zero _ t <| by
      ext j
      fin_cases j
      exacts [ht.1, ht.2, h2]
    refine (hf 1).ne_smul_deriv t (deriv γ t 2)⁻¹ ?_
    rw [hw]
    ext j
    fin_cases j <;> simp [ht.1, ht.2, hne]

end Published3.Links.BlackboardComponent
