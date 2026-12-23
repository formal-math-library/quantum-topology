/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.HomotopyInvariance.VerticalLift
import Canon.Lemmas.KTheory.TwistingLifts
import Mathlib.Topology.Homotopy.Basic

/-!
# Frames moved along a homotopy

Let a twisting be pulled back along the maps of a homotopy.  The frames at the time zero can be
moved to all times, continuously and compatibly with the unitary group; the group that acts on the
spaces is not involved.

## Main definitions

* `KTheory.CompactOperatorBundle.transfer`: a frame with given coordinates.

## Main results

* `KTheory.CompactOperatorBundle.exists_frame_transport`: the frames at all times.
-/

open Set Topology unitInterval

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G B Y H P Z : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B] [MulAction G B]
  [ContinuousSMul G B] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Z] (τ : CompactOperatorBundle G Y H P)

open Classical in
/-- The frame that has the same coordinates with respect to `r'` as `p` has with respect to `r`. -/
def transfer (r r' p : P) : P :=
  if h : ∃ u, τ.act r u = p then τ.act r' h.choose else r'

theorem transfer_act (r r' : P) (u : unitary (H →L[ℂ] H)) :
    τ.transfer r r' (τ.act r u) = τ.act r' u := by
  have h : ∃ v, τ.act r v = τ.act r u := ⟨u, rfl⟩
  obtain ⟨θ, hθ⟩ := τ.exists_phase_of_act_eq h.choose_spec
  rw [transfer, dif_pos h, hθ, τ.act_phase_mul]

theorem continuousOn_transfer {r r' p : Z → P} {s : Set Z} (hs : IsOpen s) (hr : ContinuousOn r s)
    (hr' : ContinuousOn r' s) (hp : ContinuousOn p s) (h : ∀ z ∈ s, τ.proj (p z) = τ.proj (r z)) :
    ContinuousOn (fun z => τ.transfer (r z) (r' z) (p z)) s := fun z hz => by
  obtain ⟨O, hO, hzO, hOs, u, hu, hu'⟩ := τ.exists_act_lift_near hs hp hr h hz
  refine (ContinuousOn.continuousAt (s := O) ?_ (hO.mem_nhds hzO)).continuousWithinAt
  refine (τ.continuousOn_act_of_strong hu (hr'.mono hOs)).congr fun y hy => ?_
  rw [← hu' y hy, transfer_act]

/-- **Frames at all times of a homotopy.** -/
theorem exists_frame_transport [NormalSpace B] [ParacompactSpace B] [LindelofSpace B]
    {f₀ f₁ : EquivariantMap G B Y} (F : f₀.1.Homotopy f₁.1) :
    ∃ S : τ.PullbackFrames f₀ × I → P, Continuous S ∧ (∀ q, S (q, 0) = q.1.2) ∧
      (∀ q t, τ.proj (S (q, t)) = F (t, q.1.1)) ∧
      ∀ q u t, S ((τ.pullback f₀).act q u, t) = τ.act (S (q, t)) u := by
  classical
  let E := {e : (B × I) × P // τ.proj e.2 = F (e.1.2, e.1.1)}
  let b : E → B := fun e => e.1.1.1
  let h : E → I := fun e => e.1.1.2
  let a : unitary (H →L[ℂ] H) → E → E := fun u e =>
    ⟨(e.1.1, τ.act e.1.2 u), (τ.proj_act _ _).trans e.2⟩
  have hb : Continuous b := continuous_subtype_val.fst.fst
  have hh : Continuous h := continuous_subtype_val.fst.snd
  have hloc : ∀ (m : B) (t : I), ∃ (O : Set B) (J : Set I) (T : E → I → E), IsOpen O ∧ m ∈ O ∧
      IsOpen J ∧ t ∈ J ∧ IsTransport b h a (id ⁻¹' O) J T := by
    intro m t
    obtain ⟨U, hU, hx, r, hr, hrp⟩ := τ.exists_section (F (t, m))
    have hF : IsOpen {z : B × I | F (z.2, z.1) ∈ U} :=
      hU.preimage (F.continuous.comp continuous_swap)
    obtain ⟨O, J, hO, hJ, hm, ht, hOJ⟩ := isOpen_prod_iff.1 hF m t hx
    -- the frame at the time `t` with the coordinates of `e`
    let T₀ : E → I → P := fun e t => τ.transfer (r (F (h e, b e))) (r (F (t, b e))) e.1.2
    have hT₀ : ∀ e t, b e ∈ O → h e ∈ J → t ∈ J → ∃ u,
        τ.act (r (F (h e, b e))) u = e.1.2 ∧ T₀ e t = τ.act (r (F (t, b e))) u :=
      fun e t he hs ht => by
        obtain ⟨u, hu⟩ := τ.exists_act_eq (r (F (h e, b e))) e.1.2
          ((hrp _ (hOJ (mk_mem_prod he hs))).trans e.2.symm)
        exact ⟨u, hu, by simp only [T₀, ← hu, transfer_act]⟩
    have hT₀p : ∀ e t, b e ∈ O → h e ∈ J → t ∈ J → τ.proj (T₀ e t) = F (t, b e) :=
      fun e t he hs ht => by
        obtain ⟨u, -, hu⟩ := hT₀ e t he hs ht
        rw [hu, τ.proj_act, hrp _ (hOJ (mk_mem_prod he ht))]
    let T : E → I → E := fun e t =>
      if h : τ.proj (T₀ e t) = F (t, b e) then ⟨((b e, t), T₀ e t), h⟩ else e
    have hT : ∀ e t, b e ∈ O → h e ∈ J → t ∈ J → (T e t).1 = ((b e, t), T₀ e t) :=
      fun e t he hs ht => by simp only [T, dif_pos (hT₀p e t he hs ht)]
    refine ⟨O, J, T, hO, hm, hJ, ht, ⟨?_, fun e t he hs ht => ?_, fun e t he hs ht => ?_,
      fun e he hs => Subtype.ext ?_, fun u e t he hs ht => Subtype.ext ?_⟩⟩
    · have hD : IsOpen {z : E × I | b z.1 ∈ id ⁻¹' O ∧ h z.1 ∈ J ∧ z.2 ∈ J} :=
        (hO.preimage (hb.comp continuous_fst)).inter
          ((hJ.preimage (hh.comp continuous_fst)).inter (hJ.preimage continuous_snd))
      refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
        (f := fun z : E × I => ((b z.1, z.2), T₀ z.1 z.2)) ?_ fun z hz => hT _ _ hz.1 hz.2.1 hz.2.2)
      refine ((hb.comp continuous_fst).prodMk continuous_snd).continuousOn.prodMk
        (τ.continuousOn_transfer hD (hr.comp ?_ fun z hz => hOJ (mk_mem_prod hz.1 hz.2.1))
          (hr.comp ?_ fun z hz => hOJ (mk_mem_prod hz.1 hz.2.2)) ?_ fun z hz => ?_)
      · exact (F.continuous.comp ((hh.comp continuous_fst).prodMk
          (hb.comp continuous_fst))).continuousOn
      · exact (F.continuous.comp (continuous_snd.prodMk (hb.comp continuous_fst))).continuousOn
      · exact (continuous_subtype_val.comp continuous_fst).snd.continuousOn
      · exact z.1.2.trans (hrp _ (hOJ (mk_mem_prod hz.1 hz.2.1))).symm
    · exact congrArg (fun z => z.1.1) (hT e t he hs ht)
    · exact congrArg (fun z => z.1.2) (hT e t he hs ht)
    · obtain ⟨u, hu, hu'⟩ := hT₀ e _ he hs hs
      rw [hT e _ he hs hs, hu', hu]
    · obtain ⟨v, hv, hv'⟩ := hT₀ e t he hs ht
      rw [hT (a u e) t he hs ht]
      change _ = ((T e t).1.1, τ.act (T e t).1.2 u)
      rw [hT e t he hs ht, hv', τ.act_mul]
      refine Prod.ext rfl ?_
      change τ.transfer _ _ (τ.act e.1.2 u) = _
      rw [← hv, τ.act_mul, transfer_act]
  let x : τ.PullbackFrames f₀ → E := fun q => ⟨((q.1.1, 0), q.1.2), by
    rw [F.apply_zero]; exact q.2.symm⟩
  have hx : Continuous x := ((continuous_subtype_val.fst.prodMk continuous_const).prodMk
    continuous_subtype_val.snd).subtype_mk _
  obtain ⟨L, hL, hL₀, hLb, hLh, hLa⟩ := exists_lift_of_isTransport (a := a) continuous_id
    hb hh (fun _ _ => rfl) (fun _ _ => rfl) hloc hx (fun _ => rfl)
    (c := fun u q => (τ.pullback f₀).act q u) fun _ _ => rfl
  exact ⟨fun z => (L z).1.2, (continuous_subtype_val.comp hL).snd,
    fun q => congrArg (fun e : E => e.1.2) (hL₀ q), fun q t => (L (q, t)).2.trans
      (congrArg₂ (fun s c => F (s, c)) (hLh (q, t)) (hLb (q, t))),
    fun q u t => congrArg (fun e : E => e.1.2) (hLa u q t)⟩

end KTheory.CompactOperatorBundle
