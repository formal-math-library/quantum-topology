/-
The legs of the coupons of a cancelling pair.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.Picture
import Canon.Lemmas.FurtherNotions.KirbyRoute.CrossingRoute
import Canon.Lemmas.FurtherNotions.KirbyRoute.Stage

/-!
# The legs of the coupons of a cancelling pair

The new 2-handle of a cancelling pair runs over the new 1-handle once.  So in the picture the coupon
of each foot of the new 1-handle has one leg above it and none below it.

## Main results

* `FurtherNotions.RelativeHandlebody.IsPairPosition.exists_legs`: the leg above the coupon.
-/

open CategoryTheory Set Skein FurtherNotions.KirbyPlug FurtherNotions.KirbyRoute
open RibbonGraphB hiding strands

noncomputable section

namespace FurtherNotions.RelativeHandlebody.IsPairPosition

attribute [local instance] KirbyValue.rightRigidCategory

variable {N s t n : ℕ} {V V' : OneHandlebody s t} {φ : AttachingMap} {c : ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n → ℝ × ℝ → V'.region.Front}
  {k : ℝ × ℝ → V'.region.Front} (h : IsPairPosition V V' φ c g g' k)
include h

/-- In the picture with the new 2-handle, the coupons of the new 1-handle have one leg, which is
above them and belongs to the core of the new 2-handle. -/
theorem exists_legs {ι : Fin N → AttachingMap} {u : AttachingMap → Bool → Arrow (KirbyFeet N)}
    (hu : V'.IsPlugged (cutRadius fun _ => c) (Fin.append g' fun _ : Fin 1 => k) ι u)
    {D : FeetDiagram N s t} (hD : V'.IsDrawn (cutRadius fun _ => c)
      (Fin.append g' fun _ : Fin 1 => k) (strands 1) u D) (e : Bool) :
    ∃ d z, EqOn (D.plaque d) (V'.footSquare (cutRadius fun _ => c) φ e) unitSquare ∧
      D.graph.legs d false = [] ∧ D.graph.legs d true = [z] ∧
      ∃ v, ‖v‖ = cutRadius (fun _ => c) φ e ∧ φ e v ∈ V'.region.trace {k (0, 0)} ∧
        D.strand z.1 (level z.2) = toCube V'.height (φ e v) := by
  have hφ := h.isAttached.mem_feet
  have hr : 0 < cutRadius (fun _ => c) φ e := by
    linarith [(cutRadius_mem (c := fun _ => c) (φ := φ) h.mem_Ioo e).1]
  obtain ⟨j, hj⟩ := hu.range_eq.ge hφ
  have hc := hu.colour_eq j e
  rw [hj, h.legCount_append, h.legCount_append] at hc
  replace hD : D.figure = V'.picture (cutRadius fun _ => c) (Fin.append g' fun _ : Fin 1 => k)
    (strands 1) u := hD
  obtain ⟨d, hd⟩ : (unitSquare.domRestrict (V'.footSquare (cutRadius fun _ => c) φ e), u φ e) ∈
      D.figure.2 := by
    rw [hD]
    exact ⟨φ, hφ, e, rfl⟩
  obtain ⟨hd₁, hd₂⟩ := Prod.mk.inj hd
  have hd : EqOn (D.plaque d) (V'.footSquare (cutRadius fun _ => c) φ e) unitSquare :=
    fun q hq => congrFun hd₁ ⟨q, hq⟩
  have hrib : D.colouring.ribbon = fun _ => strands 1 := funext fun r => by
    obtain ⟨p, τ, ν, -, a, -, b, -, k, hz⟩ := (congrArg Prod.fst hD).le
      ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    exact congrArg (fun z => z.2.2.2) hz
  have hlen : ∀ top, (D.graph.legs d top).length = if top then 1 else 0 := by
    have key : ∀ top, D.graph.baseColour D.colouring.ribbon d top =
        strands (D.graph.legs d top).length := fun top => by
      rw [hrib, baseColour_strands (fun _ => 1)]
      simp
    have hl := congrArg Comma.left (hd₂.trans hc)
    have hr := congrArg Comma.right (hd₂.trans hc)
    have hinj : ∀ {m n : ℕ}, (strands m : KirbyFeet N) = strands n → m = n := fun e =>
      congrArg (fun X : KirbyFeet N => X.base.ends) e
    rintro (_ | _)
    · exact hinj ((key false).symm.trans hl)
    · exact hinj ((key true).symm.trans hr)
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 (hlen true)
  obtain ⟨xs, -, hxs, hF⟩ := D.legs_attached d true
  rw [hz] at hF
  obtain ⟨x, _, hx, -, rfl⟩ := List.forall₂_cons_left_iff.1 hF
  have hx₁ := hxs x List.mem_cons_self
  have hq := Diagram.mem_unitSquare_level hx₁ true
  have hs := hx.1.trans (hd hq)
  have hv := (norm_couponSquare_eq_iff hr e hq).2 ⟨true, rfl⟩
  refine ⟨d, z, hd, List.length_eq_zero_iff.1 (hlen false), hz, _, hv, ?_, hs⟩
  obtain ⟨p, τ, ν, hp, h₁, -⟩ := (OneHandlebody.shows_of_figure_eq hD).exists_isPicturePoint z.1
    (level z.2) (by cases z.2 <;> simp [level])
  obtain rfl := V'.injective_toCube (h₁.trans hs)
  obtain ⟨⟨i, s, κ, -, hκ, h₂, -⟩, -⟩ := hp.isFrame h.isStraightUp.1.isCut
    (V'.mem_slab φ (h.isAttached.handles_eq ▸ mem_insert _ _) e _
      (mem_closedBall_zero_iff.2 (hv.trans_le (cutRadius_mem (c := fun _ => c) h.mem_Ioo e).2.le)))
  exact h.mem_trace_of_norm_eq hv (h₂ ▸ hκ.self_of_nhds)

end FurtherNotions.RelativeHandlebody.IsPairPosition

end
