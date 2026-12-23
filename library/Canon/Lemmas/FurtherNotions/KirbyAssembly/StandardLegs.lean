/-
Realisations of normal forms whose cores follow the legs of the standard form.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Slab
import Canon.Lemmas.FurtherNotions.KirbyValue.MiddleTangle
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Placing
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFrames

/-!
# Realisations with legs

Every normal form is realised by a relative 2-handlebody whose attaching link is swept by bands
whose cores follow the legs of the standard form.  Between the legs the picture of these bands shows
the undotted tangle of the normal form.

## Main results

* `FurtherNotions.KirbyHandles.NormalForm.exists_realises_hasLegs`
-/

open CategoryTheory Kirby RibbonGraphB Set Skein
open scoped Manifold

noncomputable section

namespace FurtherNotions.KirbyHandles.NormalForm

open RelativeHandlebody KirbyPlug KirbyPlug.Enlargement

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t : ℕ}

/-- **Normal forms are realised with legs**, and the part of the picture between the legs has the
class of the undotted tangle as value, for any number of other handles. -/
theorem exists_realises_hasLegs (x : NormalForm (2 * s) (2 * t)) :
    ∃ (W : Handlebody s t) (n : ℕ) (b : Fin n → ℝ × ℝ → W.region.Front) (w : ℝ),
      x.Realises W ∧ IsBandFamily (𝓡 3) b ∧ (W.link : Set W.region.Front) = bandSet b ∧
        W.toOneHandlebody.HasLegs x.states.length x.legNumber w b ∧
        ∀ {N : ℕ} {P Q : Boundary (KirbyFeet N)} (hP : P.IsCentred) (hQ : Q.IsCentred)
          (E : Diagram P Q), E.figure = slabFigure 1 (W.height - 2)
            (W.toOneHandlebody.IsPicturePoint (cutRadius fun _ => 1) b) (KirbyPlug.strands 1) ∅ →
              Arrow.mk (E.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hP hQ) =
                Arrow.mk (incl (Undotted.toKirby.map x.hom) : (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩) := by
  obtain ⟨a, c, S₀, hx, hS₀, -⟩ := x.exists_isPlaced
  obtain ⟨S, hiso, hS, hSc, hSh⟩ := hS₀.exists_isCollared (1 / 10)
  replace hx := hx.of_freeEndIsotopic hiso
  obtain ⟨W, n, b, hW, hb, hlink, hL, h1, h2⟩ := hS.exists_followsLegs hSc
  refine ⟨W, n, b, S.width, ⟨a, c, S, hx, hW⟩, hb, hlink,
    ⟨hW.handles_eq, by rw [hW.height_eq]; linarith, hb.isBandGerm, hL⟩, fun hP hQ E hE => ?_⟩
  have hS2 : W.height - 2 = S.height := by rw [hW.height_eq, add_sub_cancel_right]
  have hρ : ∀ φ e, cutRadius (fun _ => 1) φ e = 1 := fun φ e => by cases e <;> simp [cutRadius]
  have hball : ∀ p : Space, p 2 ∈ Icc 1 (W.height - 1) →
      ∀ φ ∈ W.region.feet, ∀ e, p ∉ φ e '' Metric.ball 0 (cutRadius (fun _ => 1) φ e) := by
    rintro _ hp φ hφ e ⟨v, hv, rfl⟩
    rw [hρ, mem_ball_zero_iff] at hv
    have h3 := abs_lt.1 ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 2).trans_lt hv)
    have hφ' : φ ∈ standardFeet s 0 ∪ W.handles ∪ standardFeet t W.height := hφ
    rw [hW.handles_eq] at hφ'
    rcases hφ' with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;>
      simp only [standardFoot_apply_two, mem_Icc] at hp <;> linarith [hp.1, hp.2, h3.1, h3.2]
  rw [hS2] at hE
  refine arrow_mk_presentedVal_of_slabFigure hx (fun p τ ν hp hp2 => ?_) (fun q hq => ?_) hP hQ hE
  · cases hp with
    | outside hF =>
      obtain ⟨q, hq, e, -⟩ := h1 p τ ν hF hp2.1 (by linarith [hp2.2])
      exact ⟨q, hq, e⟩
    | floor hi hz hz' =>
      simp only [hρ, raise_apply_two, standardFoot_apply_two, mem_Icc] at hp2 hz'
      norm_num at hp2 hz'
      linarith [hp2.1]
    | ceiling hi hz hz' =>
      simp only [hρ, raise_apply_two, standardFoot_apply_two, mem_Icc] at hp2 hz
      norm_num at hp2 hz
      linarith [hp2.2]
  · obtain ⟨τ, y, hy, hF⟩ := h2 q hq
    obtain ⟨v, hv⟩ := (KirbySteps.exists_mem_framing_iff S).1 ⟨q.2, hq⟩
    have h3 := S.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hv
    have hz : boxPoint q.1 2 = q.1.2.2 + 1 := rfl
    exact ⟨τ, y, hy, .outside hF (hball _ ⟨by linarith [h3.1], by linarith [h3.2]⟩)⟩

end FurtherNotions.KirbyHandles.NormalForm

end
