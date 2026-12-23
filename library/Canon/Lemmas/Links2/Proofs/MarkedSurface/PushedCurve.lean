/-
Curves with marked ends, pushed off the boundary inside a box.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.EndPush
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove

/-!
# Pushed curves

An immersed curve whose ends are marked points, and which does not meet the marked points otherwise,
stays one under the push off the boundary inside a box which is centred at a marked point or does
not contain marked points.

## Main results

* `Published2.Links.MarkedSurface.contMDiffOn_pushed`: smooth families stay smooth.
* `Published2.Links.MarkedSurface.curveVelocityWithin_pushed`: the velocities off the marked points.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {p : S.carrier} {B : BoundaryBox S p} {b : Bool}

/-- The box has no marked points, except its point if `b` holds. -/
def IsMarkedBox (B : BoundaryBox S p) (b : Bool) : Prop :=
  ∀ x ∈ B.nbhd, x ∈ S.marked ↔ b = true ∧ x = p

/-- The point of a box is the centre of the push at marked points only. -/
theorem IsMarkedBox.coord_ne (h : IsMarkedBox B b) {x : S.carrier} (hx : x ∉ S.marked) :
    x ∈ B.nbhd → b = true → B.coord x ≠ pushCentre b := fun hn hb e => by
  subst hb
  exact hx ((h x hn).2 ⟨rfl, (B.point_coord x hn).symm.trans ((congrArg B.point
    (e.trans B.coord_self.symm)).trans (B.point_coord p B.mem_nbhd))⟩)

/-- The marked points are not moved. -/
theorem IsMarkedBox.boxPush_eq (h : IsMarkedBox B b) {x : S.carrier} (hx : x ∈ S.marked) (u : ℝ) :
    boxPush B b u x = x := by
  by_cases hn : x ∈ B.nbhd
  · obtain ⟨rfl, rfl⟩ := (h x hn).1 hx
    exact boxPush_centre B u
  · exact if_neg hn

/-- Only the marked points are moved to marked points. -/
theorem IsMarkedBox.boxPush_mem_iff (h : IsMarkedBox B b) {x : S.carrier} (u : ℝ) :
    boxPush B b u x ∈ S.marked ↔ x ∈ S.marked :=
  ⟨fun hx => injective_boxPush (h.boxPush_eq hx u) ▸ hx, fun hx => (h.boxPush_eq hx u).symm ▸ hx⟩

/-- **Pushed families of curves are smooth.** -/
theorem contMDiffOn_pushed (hB : IsMarkedBox B b) {J : Set ℝ} (hJ : Convex ℝ J)
    (hJd : UniqueDiffOn ℝ J) {a : Bool} {γ : ℝ × ℝ → S.carrier}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ γ (J ×ˢ paramDomain a))
    (hin : ∀ s ∈ J, ∀ t ∈ innerDomain a, γ (s, t) ∉ S.marked)
    (hend : a = true → ∀ β, ∀ s ∈ J, ∀ s' ∈ J, γ (s, endParam β) = γ (s', endParam β))
    (hv : a = true → ∀ s ∈ J, ∀ β, endVelocity S (fun t => γ (s, t)) β ≠ 0)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => boxPush B b (u q.1) (γ q))
      (J ×ˢ paramDomain a) := by
  rintro ⟨s₀, t₀⟩ ⟨hs₀, ht₀⟩
  by_cases hm : γ (s₀, t₀) ∈ S.marked
  · by_cases hn : γ (s₀, t₀) ∈ B.nbhd
    · obtain ⟨rfl, hp⟩ := (hB _ hn).1 hm
      obtain ⟨rfl, β, rfl⟩ := (mem_innerDomain_or_eq_endParam ht₀).resolve_left
        fun h => hin s₀ hs₀ t₀ h hm
      have h0 : ∀ s ∈ J, γ (s, endParam β) = p := fun s hs => (hend rfl β s hs s₀ hs₀).trans hp
      have hv' := hv rfl s₀ hs₀ β
      cases β
      · exact contMDiffWithinAt_boxPush_comp B hJ hJd hγ h0 hs₀
          (fun h => hv' (by rw [endVelocity]; exact (congrArg _ h).trans (smul_zero _))) hu
      · have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, 1 - q.2) :=
          contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
        have hmaps : MapsTo (fun q : ℝ × ℝ => (q.1, 1 - q.2)) (J ×ˢ Icc 0 1) (J ×ˢ Icc 0 1) :=
          fun q hq => ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
        have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => γ (s₀, t)) (Icc 0 1)
            (endParam !false) :=
          ((hγ _ ⟨hs₀, ht₀⟩).mdifferentiableWithinAt (by simp)).comp _
            ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp)
              |>.mdifferentiableAt.mdifferentiableWithinAt) fun t ht => ⟨hs₀, ht⟩
        have h1 := contMDiffWithinAt_boxPush_comp B hJ hJd (γ := fun q => γ (q.1, 1 - q.2))
          (ContMDiffOn.comp hγ hr.contMDiff.contMDiffOn hmaps) (fun s hs => by
            simpa [endParam] using h0 s hs) hs₀ (fun h => hv'
              ((endVelocity_reverse (c := fun t => γ (s₀, t)) false hd).symm.trans
                ((congrArg ((1 : ℝ) • ·) h).trans (smul_zero _)))) hu
        refine (h1.comp_of_eq hr.contMDiff.contMDiffAt.contMDiffWithinAt hmaps
          (by simp [endParam])).congr (fun q _ => ?_) ?_ <;> simp
    · have hev := eventually_boxPush_eq (B := B) (b := b) fun h => absurd h hn
      refine (hγ _ ⟨hs₀, ht₀⟩).congr_of_eventuallyEq ?_ (if_neg hn)
      exact ((hγ.continuousOn _ ⟨hs₀, ht₀⟩).eventually hev).mono fun q hq => hq _
  · refine (contMDiffAt_boxPush (hB.coord_ne hm) (u s₀)).comp_contMDiffWithinAt (s₀, t₀)
      (f := fun q : ℝ × ℝ => (u q.1, γ q)) ?_
    exact ((hu.comp contDiff_fst).contMDiff.contMDiffAt.contMDiffWithinAt).prodMk
      (hγ _ ⟨hs₀, ht₀⟩)

section Curve

variable {a : Bool} {c : ℝ → S.carrier} (hB : IsMarkedBox B b)
  (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
  (hin : ∀ t ∈ innerDomain a, c t ∉ S.marked)
  (hv : ∀ t ∈ paramDomain a, curveVelocityWithin S a c t ≠ 0)

include hv in
/-- The directions of an immersed arc at its ends do not vanish. -/
theorem endVelocity_ne_zero_of_velocity (ha : a = true) (β : Bool) : endVelocity S c β ≠ 0 := by
  subst ha
  exact smul_ne_zero (by cases β <;> simp) (hv _ (endParam_mem_paramDomain β))

include hB hc hin hv

/-- A pushed curve is smooth. -/
theorem contMDiffOn_pushed_apply (u : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => boxPush B b u (c t)) (paramDomain a) :=
  (contMDiffOn_pushed hB convex_univ uniqueDiffOn_univ (γ := fun q => c q.2) (a := a)
    (hc.comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2) (fun _ _ => hin)
    (fun _ _ _ _ _ _ => rfl) (fun ha _ _ => endVelocity_ne_zero_of_velocity hv ha)
    (contDiff_const (c := u))).comp (f := fun t : ℝ => ((0 : ℝ), t))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun _ ht => ⟨mem_univ _, ht⟩

omit hin hv in
/-- The velocity of a pushed curve off the marked points. -/
theorem curveVelocityWithin_pushed (u : ℝ) {t : ℝ} (ht : t ∈ paramDomain a) (hm : c t ∉ S.marked) :
    curveVelocityWithin S a (fun t => boxPush B b u (c t)) t =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (boxPush B b u) (c t) (curveVelocityWithin S a c t) :=
  curveVelocityWithin_map
    ((contMDiffAt_boxPush_apply (hB.coord_ne hm) u).mdifferentiableAt (by simp))
    ((hc t ht).mdifferentiableWithinAt (by simp)) ht

/-- The direction of a pushed arc at an end at the point of the box. -/
theorem differential_endVelocity_pushed (ha : a = true) {β : Bool} (hb : b = true)
    (h0 : c (endParam β) = p) (u : ℝ) :
    0 ≤ Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p (endVelocity S c β) 0 ∧
      Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p
          (endVelocity S (fun t => boxPush B b u (c t)) β) =
        rayPush u (Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p (endVelocity S c β)) := by
  subst ha hb
  have hp := contMDiffOn_pushed_apply hB hc hin hv u
  have hone : ∀ c : ℝ → S.carrier, endVelocity S c false = curveVelocityWithin S true c 0 :=
    fun c => one_smul ℝ _
  cases β
  · rw [hone, hone]
    exact differential_velocity_boxPush B hc h0 (hv 0 (endParam_mem_paramDomain false)) u
  · have h1 := endVelocity_reverse (c := c) false
      ((hc _ (endParam_mem_paramDomain true)).mdifferentiableWithinAt (by simp))
    have h2 := endVelocity_reverse (c := fun t => boxPush B true u (c t)) false
      ((hp _ (endParam_mem_paramDomain true)).mdifferentiableWithinAt (by simp))
    rw [Bool.not_false] at h1 h2
    rw [← h1, ← h2, hone, hone]
    refine differential_velocity_boxPush B (c := fun t => c (1 - t))
      (hc.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simpa [endParam] using h0) ?_ u
    rw [← hone, h1]
    exact endVelocity_ne_zero_of_velocity hv rfl true

omit hB hin hv in
/-- The direction of a pushed arc at an end outside the box. -/
theorem endVelocity_pushed_of_notMem (ha : a = true) {β : Bool} (h0 : c (endParam β) ∉ B.nbhd)
    (u : ℝ) : endVelocity S (fun t => boxPush B b u (c t)) β = endVelocity S c β := by
  subst ha
  have he : (fun t => boxPush B b u (c t)) =ᶠ[𝓝[paramDomain true] (endParam β)] c :=
    ((hc.continuousOn _ (endParam_mem_paramDomain β)).eventually
      (eventually_boxPush_eq fun h => absurd h h0)).mono fun t ht => ht u
  rw [endVelocity, endVelocity, curveVelocityWithin, curveVelocityWithin,
    he.mfderivWithin_eq (if_neg h0)]
  rfl

/-- **The directions of a pushed arc at its ends**: they do not vanish, are not tangent to the
boundary if they were not before, and are not tangent to the boundary at the point of the box. -/
theorem endVelocity_pushed_ne_zero (ha : a = true) {β : Bool} (hm : c (endParam β) ∈ S.marked)
    (u : ℝ) : endVelocity S (fun t => boxPush B b u (c t)) β ≠ 0 ∧
      (c (endParam β) ∈ S.boundary → (endVelocity S c β 0 ≠ 0 ∨ 0 < u ∧ c (endParam β) ∈ B.nbhd) →
        endVelocity S (fun t => boxPush B b u (c t)) β 0 ≠ 0) := by
  have hne := endVelocity_ne_zero_of_velocity hv ha β
  by_cases hn : c (endParam β) ∈ B.nbhd
  · obtain ⟨hb, hp⟩ := (hB _ hn).1 hm
    obtain ⟨hpos, hD⟩ := differential_endVelocity_pushed hB hc hin hv ha hb hp u
    have hpb : p ∈ S.boundary := (B.coord_zero_iff p B.mem_nbhd).1 (by rw [B.coord_self]; rfl)
    set D := Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p
    have hdom : D (endVelocity S c β) ∈ HalfPolar.domain := HalfPolar.mem_domain hpos fun h =>
      hne (B.eq_zero_of_differential_coord B.mem_nbhd h)
    refine ⟨fun h => rayPush_ne_zero hdom (u := u) (by rw [← hD, h, map_zero]), fun _ h h0 => ?_⟩
    have h1 : D (endVelocity S (fun t => boxPush B b u (c t)) β) 0 = 0 :=
      (B.differential_zero_iff B.mem_nbhd hpb _).2 h0
    rw [hD] at h1
    rcases h with h | h
    · refine (rayPush_apply_zero_pos_of_pos (lt_of_le_of_ne hpos fun e => h ?_)).ne' h1
      exact (B.differential_zero_iff B.mem_nbhd hpb _).1 e.symm
    · exact (rayPush_apply_zero_pos hdom hpos h.1).ne' h1
  · rw [endVelocity_pushed_of_notMem hc ha hn]
    exact ⟨hne, fun _ h => h.resolve_right fun h => hn h.2⟩

/-- A pushed curve is immersed. -/
theorem curveVelocityWithin_pushed_ne_zero (hend : a = true → ∀ β, c (endParam β) ∈ S.marked)
    (u : ℝ) {t : ℝ} (ht : t ∈ paramDomain a) :
    curveVelocityWithin S a (fun t => boxPush B b u (c t)) t ≠ 0 := by
  rcases mem_innerDomain_or_eq_endParam ht with h | ⟨rfl, β, rfl⟩
  · rw [curveVelocityWithin_pushed hB hc u ht (hin t h)]
    exact fun h0 => hv t ht (injective_mfderiv_boxPush (hB.coord_ne (hin t h)) u
      (h0.trans (map_zero _).symm))
  · exact fun h0 => (endVelocity_pushed_ne_zero hB hc hin hv rfl (hend rfl β) u).1 (by
      rw [endVelocity, h0, smul_zero])

end Curve

/-- **Pushed arcs leave a marked point along different rays** if the arcs do. -/
theorem endVelocity_eq_smul_of_pushed (hB : IsMarkedBox B b) {c c' : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true))
    (hin : ∀ t ∈ innerDomain true, c t ∉ S.marked)
    (hv : ∀ t ∈ paramDomain true, curveVelocityWithin S true c t ≠ 0)
    (hc' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c' (paramDomain true))
    (hin' : ∀ t ∈ innerDomain true, c' t ∉ S.marked)
    (hv' : ∀ t ∈ paramDomain true, curveVelocityWithin S true c' t ≠ 0) {β β' : Bool}
    (hm : c (endParam β) ∈ S.marked) (he : c (endParam β) = c' (endParam β')) {u r : ℝ}
    (hr : 0 < r) (h : endVelocity S (fun t => boxPush B b u (c t)) β =
      r • endVelocity S (fun t => boxPush B b u (c' t)) β') :
    endVelocity S c β = r • endVelocity S c' β' := by
  by_cases hn : c (endParam β) ∈ B.nbhd
  · obtain ⟨hb, hp⟩ := (hB _ hn).1 hm
    obtain ⟨h1, h2⟩ := differential_endVelocity_pushed hB hc hin hv rfl hb hp u
    obtain ⟨h1', h2'⟩ := differential_endVelocity_pushed hB hc' hin' hv' rfl hb (he ▸ hp) u
    set D := Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p
    have hdom : ∀ {w}, 0 ≤ D w 0 → w ≠ 0 → D w ∈ HalfPolar.domain := fun h hw =>
      HalfPolar.mem_domain h fun h => hw (B.eq_zero_of_differential_coord B.mem_nbhd h)
    rw [h, map_smul, h2'] at h2
    have h3 := eq_smul_of_rayPush_eq_smul (hdom h1 (endVelocity_ne_zero_of_velocity hv rfl β))
      (hdom h1' (endVelocity_ne_zero_of_velocity hv' rfl β')) hr h2.symm
    rw [← sub_eq_zero]
    refine B.eq_zero_of_differential_coord B.mem_nbhd ?_
    show D _ = 0
    rw [map_sub, map_smul, h3, sub_self]
  · rwa [endVelocity_pushed_of_notMem hc rfl hn,
      endVelocity_pushed_of_notMem hc' rfl (he ▸ hn)] at h

end Published2.Links.MarkedSurface
