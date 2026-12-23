/-
A generic closed curve with one of its two parts at a double point reversed.
-/
import Canon.Lemmas.FurtherNotions.LoopClass.Subloop

/-!
# Reversing one part of a closed curve at a double point

A generic closed curve that passes through a double point at the parameters `s < t` can be run
through with the part between `s` and `t` reversed.  This closed curve has two corners at the
double point; when they are rounded off, a generic closed curve is left.

* `FurtherNotions.LoopClass.reversal c s t v`: the path with the part between `s` and `t` reversed.
* `FurtherNotions.LoopClass.IsGenericLoop.reversed`: the closed curve with the corners rounded off.
-/

open Set Topology MarkedSurface

namespace FurtherNotions.LoopClass

variable {S : Type*} [TopologicalSpace S]

open Classical in
/-- The path `c` with the part between the parameters `s` and `t` reversed. -/
noncomputable def reversal (c : ℝ → S) (s t v : ℝ) : S :=
  if v ∈ Icc s t then c (s + t - v) else c v

/-- The sign that tells the two corners of the reversed curve apart. -/
noncomputable def reversalSign (s t v : ℝ) : ℝ := if v < (s + t) / 2 then -1 else 1

/-- The sign of a reversal has absolute value one. -/
theorem abs_reversalSign (s t v : ℝ) : |reversalSign s t v| = 1 := by
  unfold reversalSign
  split_ifs <;> simp

/-- The path with one part reversed is continuous, if the reversed part has equal ends. -/
theorem continuous_reversal {c : ℝ → S} (hc : Continuous c) {s t : ℝ} (hst : s < t)
    (h : c s = c t) : Continuous (reversal c s t) := by
  have h1 : reversal c s t =
      fun v => if v ≤ s then c v else if v ≤ t then c (s + t - v) else c v := by
    funext v
    unfold reversal
    rcases lt_trichotomy v s with hv | rfl | hv
    · rw [if_neg fun h2 => not_le.2 hv h2.1, if_pos hv.le]
    · rw [if_pos ⟨le_rfl, hst.le⟩, if_pos le_rfl, add_sub_cancel_left, h]
    · rw [if_neg (not_le.2 hv)]
      by_cases h2 : v ≤ t
      · rw [if_pos ⟨hv.le, h2⟩, if_pos h2]
      · rw [if_neg fun h3 => h2 h3.2, if_neg h2]
  rw [h1]
  refine hc.if_le ((Continuous.if_le (by fun_prop) hc continuous_id continuous_const ?_))
    continuous_id continuous_const ?_
  · rintro v rfl
    rw [add_sub_cancel_right, h]
  · rintro v rfl
    rw [if_pos hst.le, add_sub_cancel_left, h]

section

variable {c : ℝ → S} {T s t η : ℝ} {e : OpenPartialHomeomorph S ℂ}

/-- Congruence is not changed when a period is subtracted on the right. -/
theorem Congruent.sub_period {T u v : ℝ} (h : Congruent T u v) : Congruent T u (v - T) :=
  h.trans ⟨1, by push_cast; ring⟩

/-- **The two corners of the reversed curve.** In the fundamental interval around the middle of
the reversed part, the curve is in the domain of the corner chart only near `s`, where it runs
along the half axes to the left and above, and near `t`, where it runs along the two others. -/
theorem reversal_mem_corner (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η) {v : ℝ}
    (hv : v ∈ Ico ((s + t - T) / 2) ((s + t - T) / 2 + T)) (hve : reversal c s t v ∈ e.source) :
    (|v - s| < η ∧ e (reversal c s t v) ∈ corner (-1) 1) ∨
      (|v - t| < η ∧ e (reversal c s t v) ∈ corner 1 (-1)) := by
  have hη := he.pos
  have h1 := he.lt_left
  have h2 := he.lt_right
  have h3 := hv.1
  have h4 := hv.2
  by_cases hst : v ∈ Icc s t
  · have hr : reversal c s t v = c (s + t - v) := if_pos hst
    have h5 := hst.1
    have h6 := hst.2
    rw [hr] at hve ⊢
    rcases he.cases h hve with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
      ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨-, h0, hc | hc⟩
    · have h7 := hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith [hb.1, hb.2], by
        linarith [hb.1, hb.2]⟩)
      exact Or.inr ⟨abs_lt.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩, Or.inl ⟨him, by linarith⟩⟩
    · exact (hc.false_of_lt (by linarith [hb.1]) (by linarith [hb.2])).elim
    · have h7 := hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith [hb.1, hb.2], by
        linarith [hb.1, hb.2]⟩)
      exact Or.inl ⟨abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩, Or.inr ⟨hre, by linarith⟩⟩
    · exact (hc.sub_period.false_of_lt (by linarith [hb.2]) (by linarith [hb.1])).elim
    · have h7 := hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact Or.inr ⟨abs_lt.2 ⟨by linarith, by linarith⟩, Or.inl (by simp [h0])⟩
    · have h7 := hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact Or.inl ⟨abs_lt.2 ⟨by linarith, by linarith⟩, Or.inl (by simp [h0])⟩
  · have hr : reversal c s t v = c v := if_neg hst
    rw [hr] at hve ⊢
    have h5 : v < s ∨ t < v := by
      by_contra hcon
      push Not at hcon
      exact hst hcon
    rcases he.cases h hve with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
      ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨-, -, hc | hc⟩
    · rcases h5 with h5 | h5
      · exact (hc.sub_period.false_of_lt (by linarith [hb.2]) (by linarith [hb.1])).elim
      · exact (hc.false_of_lt (by linarith [hb.2]) (by linarith [hb.1])).elim
    · rcases h5 with h5 | h5
      · have h7 := hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith [hb.1, hb.2], by
          linarith [hb.1, hb.2]⟩)
        exact Or.inl ⟨abs_lt.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩, Or.inl ⟨him, by linarith⟩⟩
      · exact (hc.false_of_lt (by linarith [hb.1]) (by linarith [hb.2])).elim
    · rcases h5 with h5 | h5
      · exact (hc.sub_period.false_of_lt (by linarith [hb.1]) (by linarith [hb.2])).elim
      · exact (hc.false_of_lt (by linarith [hb.1]) (by linarith [hb.2])).elim
    · rcases h5 with h5 | h5
      · exact (hc.sub_period.false_of_lt (by linarith [hb.2]) (by linarith [hb.1])).elim
      · have h7 := hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith [hb.1, hb.2], by
          linarith [hb.1, hb.2]⟩)
        exact Or.inr ⟨abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩, Or.inr ⟨hre, by linarith⟩⟩
    · have h7 := hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact absurd ⟨h7.ge, by linarith⟩ hst
    · have h7 := hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact absurd ⟨by linarith, h7.le⟩ hst

/-- A parameter is congruent to its representative in a half-open interval. -/
theorem congruent_toIcoMod (hT : 0 < T) (a u : ℝ) : Congruent T u (toIcoMod hT a u) := by
  refine ⟨toIcoDiv hT a u, ?_⟩
  have h1 := toIcoMod_add_toIcoDiv_zsmul hT a u
  rw [zsmul_eq_mul] at h1
  exact h1.symm

/-- **The closed curve with one part reversed,** with its two corners at the double point rounded
off, is a generic closed curve. -/
theorem IsGenericLoop.reversed [T2Space S] (h : IsGenericLoop c T)
    (he : IsCornerChart c T s t e η) :
    IsGenericLoop (fun u => bend e (reversalSign s t (toIcoMod h.pos ((s + t - T) / 2) u))
      (-reversalSign s t (toIcoMod h.pos ((s + t - T) / 2) u))
      (reversal c s t (toIcoMod h.pos ((s + t - T) / 2) u))) T := by
  have hη := he.pos
  have hl := he.lt_left
  have hr := he.lt_right
  have hT := h.pos
  set a := (s + t - T) / 2 with ha
  set ρ := fun u => toIcoMod h.pos a u with hρ
  set k := fun u => reversal c s t (ρ u) with hk
  set D := fun u => reversalSign s t (ρ u) with hD
  have hmod : ∀ u, ρ u ∈ Ico a (a + T) := fun u => toIcoMod_mem_Ico h.pos a u
  have hρc : ∀ u, Congruent T u (ρ u) := fun u => congruent_toIcoMod h.pos a u
  have hD1 : ∀ u, |D u| = 1 := fun u => abs_reversalSign s t _
  have hD2 : ∀ u, |-D u| = 1 := fun u => by rw [abs_neg, hD1]
  have hn : ¬ Congruent T t s := fun h1 => h1.false_of_lt (by linarith) (by linarith)
  have hpre := (h.double t s he.double.symm hn).1
  rw [← he.double] at hpre
  have hkc : Continuous k := continuous_wrap h.pos
    (continuous_reversal h.continuous (by linarith) he.double).continuousOn (by
      unfold reversal
      rw [if_neg fun h1 => by linarith [h1.1], if_neg fun h1 => by linarith [h1.2]]
      exact (h.periodic a).symm)
  have hkcorner : ∀ u, k u ∈ e.source → e (k u) ∈ corner (D u) (-D u) := by
    intro u hu
    rcases reversal_mem_corner h he (hmod u) hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : D u = -1 := if_pos (by linarith [(abs_lt.1 h1).2])
      rwa [h3, neg_neg]
    · have h3 : D u = 1 := if_neg (by linarith [(abs_lt.1 h1).1])
      rwa [h3]
  -- the sign is constant near the corners
  have hDloc : ∀ u, k u ∈ e.source → ∀ᶠ y in 𝓝 u, D y = D u := by
    intro u hu
    have h1 : a < ρ u ∧ ρ u ≠ (s + t) / 2 := by
      rcases reversal_mem_corner h he (hmod u) hu with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        exact ⟨by linarith [(abs_lt.1 h1).1], fun h2 => by
          linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2]⟩
    have h2 : ContinuousAt (fun y => ρ u + (y - u)) u := by fun_prop
    have h3 : ∀ᶠ y in 𝓝 u, (ρ u + (y - u) < (s + t) / 2 ↔ ρ u < (s + t) / 2) := by
      rcases lt_or_gt_of_ne h1.2 with h4 | h4
      · filter_upwards [h2.eventually_lt_const (by simpa using h4)] with y hy
        exact ⟨fun _ => h4, fun _ => hy⟩
      · filter_upwards [h2.eventually_const_lt (by simpa using h4)] with y hy
        exact ⟨fun h5 => absurd h5 hy.not_gt, fun h5 => absurd h5 h4.not_gt⟩
    filter_upwards [eventually_toIcoMod h.pos h1.1, h3] with y hy hy'
    change reversalSign s t (toIcoMod h.pos a y) = reversalSign s t (ρ u)
    rw [hy]
    unfold reversalSign
    simp only [← hρ, hy']
  have hout : ∀ u, bend e (D u) (-D u) (k u) ∉ closedSquare e → k u ∉ closedSquare e :=
    fun u hx hx' => hx (apply_bend he.square (hD1 u) (hD2 u) hx').1
  have hin : ∀ u, bend e (D u) (-D u) (k u) ∈ closedSquare e → k u ∈ closedSquare e :=
    fun u hx => by
      by_contra hcon
      exact hcon (by rwa [bend_of_notMem hcon] at hx)
  have hopen := (isCompact_closedSquare he.square).isClosed.isOpen_compl
  have hcont : Continuous fun u => bend e (D u) (-D u) (k u) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    by_cases hu : k u ∈ closedSquare e
    · have h1 : ContinuousAt (fun y => bend e (D u) (-D u) (k y)) u :=
        ((continuous_bend he.square (hD1 u) (hD2 u)).comp hkc).continuousAt
      refine h1.congr ?_
      filter_upwards [hDloc u hu.1] with y hy
      rw [hy]
    · refine hkc.continuousAt.congr ?_
      filter_upwards [hkc.continuousAt (hopen.mem_nhds hu)] with y hy
      exact (bend_of_notMem hy).symm
  -- the parameter of `c` that belongs to a parameter of the reversed curve
  classical
  set φ := fun u => if ρ u ∈ Icc s t then s + t - ρ u else u with hφ
  have hkφ : ∀ u, k u = c (φ u) := by
    intro u
    by_cases hu : ρ u ∈ Icc s t
    · simp only [hk, hφ, reversal, if_pos hu]
    · simp only [hk, hφ, reversal, if_neg hu]
      exact (h.apply_eq (hρc u)).symm
  have hkey : ∀ u v, ρ u ∈ Icc s t → ρ v ∉ Icc s t → ¬ Congruent T (s + t - ρ u) v := by
    intro u v hu hv h1
    have h2 := (h1.trans (hρc v)).eq_of_abs_sub_lt hT (abs_lt.2
      ⟨by linarith [hu.1, hu.2, (hmod v).1, (hmod v).2],
        by linarith [hu.1, hu.2, (hmod v).1, (hmod v).2]⟩)
    exact hv (h2 ▸ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  have hφc : ∀ u v, Congruent T (φ u) (φ v) → Congruent T u v := by
    intro u v huv
    by_cases hu : ρ u ∈ Icc s t <;> by_cases hv : ρ v ∈ Icc s t
    · simp only [hφ, if_pos hu, if_pos hv] at huv
      obtain ⟨n, hn⟩ := huv
      exact (hρc u).trans (Congruent.trans ⟨-n, by push_cast; linarith⟩ (hρc v).symm)
    · simp only [hφ, if_pos hu, if_neg hv] at huv
      exact absurd huv (hkey u v hu hv)
    · simp only [hφ, if_neg hu, if_pos hv] at huv
      exact absurd huv.symm (hkey v u hv hu)
    · simpa only [hφ, if_neg hu, if_neg hv] using huv
  refine h.transfer hT hcont (fun u => ?_) (Q := closedSquare e) (φ := φ)
    (ε := fun u => if ρ u ∈ Icc s t then -1 else 1) (fun u hu => ?_) (fun u v _ _ => hφc u v)
    fun u v hu huv => ?_
  · rw [toIcoMod_add_right]
  · have hku := hout u hu
    have hev : ∀ᶠ y in 𝓝 u, bend e (D y) (-D y) (k y) = k y := by
      filter_upwards [hkc.continuousAt (hopen.mem_nhds hku)] with y hy
      exact bend_of_notMem hy
    by_cases hst : ρ u ∈ Icc s t
    · have h1 : ρ u ∈ Ioo s t := by
        have h3 : φ u = s + t - ρ u := if_pos hst
        refine ⟨lt_of_le_of_ne hst.1 fun h2 => hku ?_, lt_of_le_of_ne hst.2 fun h2 => hku ?_⟩
        · rw [hkφ, h3, ← h2, add_sub_cancel_left, ← he.double]
          exact he.mem_closedSquare
        · rw [hkφ, h3, h2, add_sub_cancel_right]
          exact he.mem_closedSquare
      have h2 : ContinuousAt (fun y => ρ u + (y - u)) u := by fun_prop
      filter_upwards [hev, eventually_toIcoMod h.pos (by linarith [h1.1] : a < ρ u),
        h2.eventually_mem (by simpa using Ioo_mem_nhds h1.1 h1.2)] with y hy hy' hy''
      have h3 : ρ y ∈ Icc s t := by
        change toIcoMod h.pos a y ∈ _
        rw [hy']
        exact Ioo_subset_Icc_self hy''
      change bend e (D y) (-D y) (k y) = _
      rw [hy, hkφ]
      simp only [hφ, if_pos hst, if_pos h3]
      congr 1
      have h4 : ρ y = ρ u + (y - u) := hy'
      rw [h4]
      ring
    · have h1 : ∀ᶠ y in 𝓝 u, ρ y ∉ Icc s t := by
        have : Fact (0 < T) := ⟨hT⟩
        have h0 : ∀ y, ((ρ y : ℝ) : AddCircle T) = (y : AddCircle T) := fun y => by
          change ((toIcoMod h.pos a y : ℝ) : AddCircle T) = _
          rw [toIcoMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
            sub_zero]
        have h2 : {y | ρ y ∈ Icc s t} = ((↑) : ℝ → AddCircle T) ⁻¹' ((↑) '' Icc s t) := by
          ext y
          refine ⟨fun hy => ⟨ρ y, hy, h0 y⟩, ?_⟩
          rintro ⟨x, hx, hxy⟩
          have h4 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := T) (a := a)
            ⟨by linarith [hx.1], by linarith [hx.2]⟩ (hmod y)).1 (hxy.trans (h0 y).symm)
          change ρ y ∈ Icc s t
          rwa [← h4]
        have h3 : IsClosed {y | ρ y ∈ Icc s t} := by
          rw [h2]
          exact (isCompact_Icc.image (AddCircle.continuous_mk' T)).isClosed.preimage
            (AddCircle.continuous_mk' T)
        exact h3.isOpen_compl.mem_nhds hst
      filter_upwards [hev, h1] with y hy hy'
      change bend e (D y) (-D y) (k y) = _
      rw [hy, hkφ]
      simp only [hφ, if_neg hst, if_neg hy']
      congr 1
      ring
  · have hku := hin u hu
    have hkv := hin v (huv ▸ hu)
    have hu' := hkcorner u hku.1
    have hv' := hkcorner v hkv.1
    have h1 := (apply_bend he.square (hD1 u) (hD2 u) hku).2
    have h2 := (apply_bend he.square (hD1 v) (hD2 v) hkv).2
    have huv' : bend e (D u) (-D u) (k u) = bend e (D v) (-D v) (k v) := huv
    by_cases hDuv : D u = D v
    · rw [← hDuv] at h2 hv' huv'
      have h3 := e.injOn hku.1 hkv.1 (eq_of_bendPlane_eq (hD1 u) (hD2 u) hu' hv'
        (by rw [← h1, ← h2, huv']))
      by_cases h4 : k u = c s
      · -- both parameters are one of the two corners, and the sign tells which
        have h5 : ∀ w, k w = c s → (ρ w = s ∧ D w = -1) ∨ (ρ w = t ∧ D w = 1) := by
          intro w hw
          have h6 : ρ w = s ∨ ρ w = t := by
            rw [hkφ] at hw
            by_cases hw' : ρ w ∈ Icc s t
            · have h7 : φ w = s + t - ρ w := if_pos hw'
              rw [h7] at hw
              rcases hpre _ hw with h8 | h8
              · have h9 := h8.eq_of_abs_sub_lt hT (abs_lt.2
                  ⟨by linarith [hw'.1, hw'.2], by linarith [hw'.1, hw'.2]⟩)
                exact Or.inl (by linarith)
              · have h9 := h8.eq_of_abs_sub_lt hT (abs_lt.2
                  ⟨by linarith [hw'.1, hw'.2], by linarith [hw'.1, hw'.2]⟩)
                exact Or.inr (by linarith)
            · have h7 : φ w = w := if_neg hw'
              rw [h7] at hw
              rcases hpre _ hw with h8 | h8
              · exact Or.inr (((hρc w).symm.trans h8).eq_of_abs_sub_lt hT (abs_lt.2
                  ⟨by linarith [(hmod w).1, (hmod w).2], by linarith [(hmod w).1, (hmod w).2]⟩))
              · exact Or.inl (((hρc w).symm.trans h8).eq_of_abs_sub_lt hT (abs_lt.2
                  ⟨by linarith [(hmod w).1, (hmod w).2], by linarith [(hmod w).1, (hmod w).2]⟩))
          rcases h6 with h6 | h6
          · exact Or.inl ⟨h6, if_pos (by rw [h6]; linarith)⟩
          · exact Or.inr ⟨h6, if_neg (by rw [h6]; linarith)⟩
        have h6 : ρ u = ρ v := by
          rcases h5 u h4 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;>
            rcases h5 v (h3 ▸ h4) with ⟨h8, h9⟩ | ⟨h8, h9⟩
          · rw [h6, h8]
          · rw [h7, h9] at hDuv
            norm_num at hDuv
          · rw [h7, h9] at hDuv
            norm_num at hDuv
          · rw [h6, h8]
        exact (hρc u).trans (h6 ▸ (hρc v).symm)
      · rw [hkφ u, hkφ v] at h3
        rw [hkφ] at h4
        exact hφc u v (he.inj _ _ (by rw [← hkφ]; exact hku.1) h4 h3)
    · -- the two corners are rounded off along opposite sides
      have h3 : D v = -D u := by
        rcases abs_eq_abs.1 ((hD1 u).trans (hD1 v).symm) with h3 | h3
        · exact absurd h3 hDuv
        · rw [h3, neg_neg]
      have h4 := bendPlane_mem_side (hD1 u) (hD2 u) hu' hku.2
      have h5 := bendPlane_mem_side (hD1 v) (hD2 v) hv' hkv.2
      rw [← h1] at h4
      rw [← h2, ← huv', h3] at h5
      exact (disjoint_left.1 (disjoint_side_neg _ _ (hD1 u) (hD2 u)) h4 h5).elim

end

end FurtherNotions.LoopClass
