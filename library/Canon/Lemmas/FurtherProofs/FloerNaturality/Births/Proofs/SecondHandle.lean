/-
A second handle on the band that runs through the feet of the first one.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HalfTurnLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SecondCuts

/-!
# A second handle on a band

The arcs of two dual circles in round position are the halves of the core of a band. A second handle
stands on the same band, one unit below the first one. Half a turn of the band exchanges the feet of
both handles, so it comes from the surface with both of them. The shift of the band by one unit
carries the first handle to the second one.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsBelow`: the position of the second handle;
* `FurtherProofs.FloerNaturality.Cut.IsBelow.exists_induces_halfTurn`;
* `FurtherProofs.FloerNaturality.Cut.IsBelow.exists_induces_shift`.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

namespace Cut

/-- The place on the band of the point with coordinates `v` near a foot of height `s`. -/
def foot (b : Bool) (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (if b then v 0 else 1 / 2 - v 0, s + v 1)

/-- The place depends continuously on the point. -/
theorem continuous_foot (b : Bool) (s : ℝ) : Continuous (foot b s) := by
  cases b
  · exact Continuous.prodMk (f := fun v : EuclideanSpace ℝ (Fin 2) => 1 / 2 - v 0) (by fun_prop)
      (by fun_prop)
  · exact Continuous.prodMk (f := fun v : EuclideanSpace ℝ (Fin 2) => v 0) (by fun_prop)
      (by fun_prop)

/-- Near a foot the heights are near that of the foot. -/
theorem eventually_abs_foot_lt (b : Bool) {s c : ℝ} (hs : |s| < c) :
    ∀ᶠ v in 𝓝 0, |(foot b s v).2| < c :=
  ((continuous_foot b s).snd.abs.tendsto' 0 |s| (by simp [foot])).eventually_lt_const hs

/-- Near a foot off the core the heights are not zero. -/
theorem eventually_foot_ne (b : Bool) {s : ℝ} (hs : s ≠ 0) : ∀ᶠ v in 𝓝 0, (foot b s v).2 ≠ 0 :=
  (continuous_foot b s).snd.continuousAt.eventually_ne (by simpa [foot] using hs)

/-- Half a turn of a band near the height of two feet exchanges them. -/
theorem eventually_halfTurn_foot {S : BasedSurface} {B : ℝ × ℝ → S} (hB : IsAnnularBand (𝓡 2) B)
    {r : Diffeo S S} {s : ℝ} (hr : ∀ᶠ u in 𝓝 s, ∀ x, r (B (x, u)) = B (x + 1 / 2, u)) (b : Bool) :
    ∀ᶠ v : EuclideanSpace ℝ (Fin 2) in 𝓝 0,
      r (B (foot b s v)) = B (foot (!b) s !₂[-v 0, v 1]) := by
  filter_upwards [((continuous_foot b s).snd.tendsto' 0 s (by simp [foot])).eventually hr] with v hv
  refine (hv _).trans ?_
  cases b
  · have h2 := hB.periodic (-v 0) (s + v 1)
    simp only [foot, Bool.false_eq_true, if_false, Bool.not_false, if_true]
    rw [show 1 / 2 - v 0 + 1 / 2 = -v 0 + 1 by ring, h2]
    simp
  · simp [foot, add_comm]

namespace Dual.IsRound

variable {L : Cut F} {a a' : L.Dual} {B : ℝ × ℝ → L.base} (h : a.IsRound a' B)
include h

/-- The caps near their centres. -/
theorem eventually_disc (b : Bool) : ∀ᶠ v in 𝓝 0, L.disc b v = B (foot b 0 v) := by
  cases b
  · exact h.disc₂.mono fun v hv => hv.trans (congrArg B (by simp [foot]))
  · exact h.disc₁.mono fun v hv => hv.trans (congrArg B (by simp [foot]))

/-- The centres of the caps. -/
theorem disc_zero (b : Bool) : L.disc b 0 = B (if b then 0 else 1 / 2, 0) := by
  simpa [foot] using (h.eventually_disc b).self_of_nhds

/-- Off the core of the band there is no centre. -/
theorem notMem_centres_of_ne {q : ℝ × ℝ} (hq : q.2 ≠ 0) : B q ∉ L.cap.centres := by
  rw [← L.range_disc_zero]
  rintro ⟨b, hb⟩
  replace hb := (h.disc_zero b).symm.trans hb
  exact hq (h.isAnnularBand.injective_mod _ _ hb).1.symm

/-- The two dual circles are disjoint. -/
theorem disjoint : Disjoint a.curve.range a'.curve.range := by
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds one_half_pos)
  have h1 : L.curve.range ∩ a.curve.range = {L.curve 0} := a.inter_eq_of_ray (by
    filter_upwards [((tendsto_turnPolar 0).mono_left nhdsWithin_le_nhds).eventually h.disc₁, hlt,
      self_mem_nhdsWithin] with r hr hr1 (hr0 : 0 < r)
    rw [hr, h.arc]
    exact ⟨_, ⟨⟨by simpa [turnPolar_eq_cos_sin] using hr0.le,
      by simpa [turnPolar_eq_cos_sin] using hr1.le⟩, by simp [turnPolar_eq_cos_sin]⟩, rfl⟩)
  have h2 : L.curve.range ∩ a'.curve.range = {L.curve (1 / 2)} := a'.inter_eq_of_ray (by
    filter_upwards [((tendsto_turnPolar (1 / 2)).mono_left nhdsWithin_le_nhds).eventually h.disc₁,
      hlt, self_mem_nhdsWithin] with r hr hr1 (hr0 : 0 < r)
    rw [hr, h.arc', turnPolar_eq_cos_sin, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    exact ⟨(-r + 1, 0), ⟨⟨by simp only; linarith, by simp only; linarith⟩, rfl⟩,
      (h.isAnnularBand.periodic _ _).trans (congrArg B (by simp))⟩)
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  by_cases hxL : x ∈ L.curve.range
  · have h3 : x ∈ L.curve.range ∩ a.curve.range := ⟨hxL, hx⟩
    have h4 : x ∈ L.curve.range ∩ a'.curve.range := ⟨hxL, hx'⟩
    rw [h1, mem_singleton_iff] at h3
    rw [h2, mem_singleton_iff] at h4
    obtain ⟨m, hm⟩ := L.curve.injective_mod _ _ (h3.symm.trans h4)
    have h5 : (2 * m : ℝ) = 1 := by linarith
    norm_cast at h5
    omega
  · have h3 := (a.toFun_mem_arc_iff hxL).2 hx
    have h4 := (a'.toFun_mem_arc_iff hxL).2 hx'
    rw [h.arc] at h3
    rw [h.arc'] at h4
    obtain ⟨⟨u, s⟩, ⟨⟨hu0, hu1⟩, hs⟩, hu⟩ := h3
    obtain ⟨⟨u', s'⟩, ⟨⟨hu0', hu1'⟩, hs'⟩, hu'⟩ := h4
    obtain rfl : s = 0 := hs
    obtain rfl : s' = 0 := hs'
    simp only at hu0 hu1 hu0' hu1'
    obtain ⟨-, m, hm⟩ := h.isAnnularBand.injective_mod _ _ (hu.trans hu'.symm)
    simp only at hm
    have h6 : (m : ℝ) ≤ 1 := by linarith
    have h7 : (0 : ℝ) ≤ m := by linarith
    norm_cast at h6 h7
    refine L.cap.mapsTo_toFun hxL ?_
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · obtain rfl : u = 1 / 2 := by push_cast at hm; linarith
      exact .inr (hu.symm.trans (h.disc_zero false).symm)
    · obtain rfl : u = 0 := by push_cast at hm; linarith
      exact .inl (hu.symm.trans (h.disc_zero true).symm)

end Dual.IsRound

/-- The second handle `K` stands on the same band as `L`, one unit below. -/
def IsBelow (K : Cut F) (L : Cut K.base) (B : ℝ × ℝ → L.base) : Prop :=
  ∀ b, ∀ᶠ v in 𝓝 0, K.disc b v = L.cap.invFun (B (foot b (-1) v))

namespace IsBelow

section

variable {K : Cut F} {L : Cut K.base} {B : ℝ × ℝ → L.base} {a a' : L.Dual} (hK : K.IsBelow L B)
  (h : a.IsRound a' B)
include hK h

/-- The caps of the second handle on the surface without handles. -/
theorem eventually_toFun_disc (b : Bool) :
    ∀ᶠ v in 𝓝 0, K.disc b v ∉ L.curve.range ∧ L.cap.toFun (K.disc b v) = B (foot b (-1) v) := by
  filter_upwards [hK b, eventually_foot_ne b (neg_ne_zero.2 one_ne_zero)] with v hv hv'
  have h1 := h.notMem_centres_of_ne hv'
  rw [hv]
  exact ⟨L.cap.mapsTo_invFun h1, L.cap.rightInvOn h1⟩

/-- The feet of the second handle are off the first one. -/
theorem disjoint_centres : Disjoint K.cap.centres L.curve.range := by
  refine Set.disjoint_left.2 fun y hy => ?_
  rw [← K.range_disc_zero] at hy
  obtain ⟨b, rfl⟩ := hy
  exact (hK.eventually_toFun_disc h b).self_of_nhds.1

/-- **Half a turn of the band** comes from the surface with both handles. -/
theorem exists_induces_halfTurn {r₀ : Diffeo L.base L.base}
    (hr : ∀ x s, |s| ≤ 2 → r₀ (B (x, s)) = B (x + 1 / 2, s)) :
    ∃ (r : Diffeo K.base K.base) (s : Diffeo F F), L.Induces L r r₀ ∧ K.Induces K s r := by
  have hR : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => !₂[-v 0, v 1]) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => !₂[-v 0, v 1] := by fun_prop
    refine h1.tendsto' 0 0 ?_
    ext i
    fin_cases i <;> simp
  have hr' : ∀ s : ℝ, |s| < 2 → ∀ᶠ u in 𝓝 s, ∀ x, r₀ (B (x, u)) = B (x + 1 / 2, u) := fun s hs => by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hs] with u hu x
    exact hr x u hu.le
  obtain ⟨r, hrL⟩ := exists_induces_of_reflect (K := L) r₀ fun b => by
    filter_upwards [h.eventually_disc b, hR.eventually (h.eventually_disc !b),
      eventually_halfTurn_foot h.isAnnularBand (hr' 0 (by simp)) b] with v h1 h2 h3
    rw [h1, h2, h3]
  obtain ⟨s, hs⟩ := exists_induces_of_reflect (K := K) r fun b => by
    filter_upwards [hK b, hR.eventually (hK !b), eventually_foot_ne b (neg_ne_zero.2 one_ne_zero),
      eventually_halfTurn_foot h.isAnnularBand (hr' (-1) (by simp)) b] with v h1 h2 h3 h4
    rw [h1, h2, hrL.apply_invFun (h.notMem_centres_of_ne h3), h4]
  exact ⟨r, s, hrL, hs⟩

end

/-- **The shift of the band** carries the first handle to the second one. -/
theorem exists_induces_shift {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {k : Diffeo L'.base L.base} {B : ℝ × ℝ → L'.base} {a a' : L'.Dual} (hK : K.IsBelow L' B)
    (h : a.IsRound a' B) (hs : K.IsSquare K' L' L k) {ρ : ℝ} (hL : K'.IsAlong K L ρ)
    {t : Diffeo L'.base L'.base} (ht : ∀ x s, |s| ≤ 1 / 2 → t (B (x, s)) = B (x, s - 1)) :
    ∃ σ : Diffeo K.base K'.base, L'.Induces L σ (t.trans k) := by
  obtain ⟨σ, hσ, -⟩ := exists_induces_of_discs (K := L') (K' := L) (t.trans k) (σ := 1) (τ := 1)
    (A := id) (.inl rfl) (.inl rfl) (fun t r => by simp) fun b => by
      filter_upwards [eventually_abs_foot_lt b (abs_zero.trans_lt one_half_pos),
        h.eventually_disc b, hK.eventually_toFun_disc h b,
        hs.eventually_apply_disc hL (hK.disjoint_centres h) b] with v h1 h2 h3 h4
      rw [if_pos rfl, id, ← h4, h3.2, h2]
      refine congrArg k ((ht _ _ h1.le).trans (congrArg B ?_))
      simp [foot, sub_eq_neg_add]
  exact ⟨σ, hσ⟩

end IsBelow

end Cut

end FurtherProofs.FloerNaturality

end
