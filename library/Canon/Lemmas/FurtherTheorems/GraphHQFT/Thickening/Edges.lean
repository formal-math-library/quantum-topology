/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Straighten
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Bijections of the unit square that keep its bases

A bijection of the unit square with invertible derivatives that keeps the bottom and the top edge
and the orientation keeps the left and the right edge, too.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.mapsTo_openSquare`: the interior of the square is kept.
* `FurtherTheorems.GraphHQFT.Thickening.fst_edge`: the left and the right edge are kept.
-/

open Set Filter Function Topology RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

variable {α : ℝ × ℝ → ℝ × ℝ}

theorem interior_unitSquare : interior unitSquare = openSquare := by
  rw [unitSquare, interior_prod_eq, interior_Icc, openSquare]

/-- A map of the unit square with invertible derivatives keeps the interior. -/
theorem mapsTo_openSquare (hm : MapsTo α unitSquare unitSquare)
    (hα : ∀ x ∈ unitSquare, ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      HasStrictDerivWithinAt α (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) unitSquare x) :
    MapsTo α openSquare openSquare := by
  intro x hx
  rw [← interior_unitSquare] at hx ⊢
  have hn := mem_interior_iff_mem_nhds.1 hx
  obtain ⟨A, hA⟩ := hα x (interior_subset hx)
  have h : HasStrictFDerivAt α (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) x := by
    unfold HasStrictDerivWithinAt at hA
    rwa [nhdsWithin_eq_nhds.2 (prod_mem_nhds hn hn)] at hA
  rw [mem_interior_iff_mem_nhds, ← h.map_nhds_eq_of_equiv]
  exact mem_of_superset (image_mem_map hn) hm.image_subset

/-- **The left and the right edge are kept.** -/
theorem fst_edge (hb : BijOn α unitSquare unitSquare)
    (hα : ∀ x ∈ unitSquare, ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      HasStrictDerivWithinAt α (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) unitSquare x)
    (hh : ∀ x ∈ unitSquare, ∀ e, x.2 = level e ↔ (α x).2 = level e) {A : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hA : HasStrictDerivWithinAt α A unitSquare (1 / 2, 0))
    (hdet : 0 < (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1) (e : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (α (level e, t)).1 = level e := by
  have hαc : ContinuousOn α unitSquare := fun x hx => by
    obtain ⟨A, hA⟩ := hα x hx
    exact hA.continuousWithinAt hx
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hlev : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hmid : ((1 / 2, 0) : ℝ × ℝ) ∈ unitSquare := ⟨by norm_num, h0⟩
  have hbot : ∀ s ∈ Icc (0 : ℝ) 1, (α (s, 0)).2 = 0 := fun s hs => by
    simpa [level] using (hh (s, 0) ⟨hs, h0⟩ false).1 (by simp [level])
  -- the bottom edge is run through from left to right
  have hpos : 0 < (A (1, 0)).1 := by
    have hd := hA.hasFDerivWithinAt hmid
    have hd₂ : HasFDerivWithinAt (fun x => (α x).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp A)
        unitSquare
        (1 / 2, 0) := hd.snd
    have hmin : IsLocalMinOn (fun x => (α x).2) unitSquare (1 / 2, 0) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hbot _ (by norm_num)]
      exact (hb.mapsTo hx).2.1
    have hcone : ∀ v : ℝ × ℝ, ((1 / 2, 0) : ℝ × ℝ) + v ∈ unitSquare →
        v ∈ posTangentConeAt unitSquare (1 / 2, 0) := fun v hv =>
      mem_posTangentConeAt_of_segment_subset
        (((convex_Icc 0 1).prod (convex_Icc 0 1)).segment_subset hmid hv)
    have h₁ : 0 ≤ (A (0, 1)).2 :=
      hmin.hasFDerivWithinAt_nonneg hd₂ (hcone (0, 1) (by norm_num [unitSquare]))
    have h₂ : (A (1 / 2, 0)).2 = 0 := hmin.hasFDerivWithinAt_eq_zero hd₂
      (hcone (1 / 2, 0) (by norm_num [unitSquare])) (hcone _ (by norm_num [unitSquare]))
    have h₃ : (A (1, 0)).2 = 0 := by
      have e : ((1 / 2, 0) : ℝ × ℝ) = (1 / 2 : ℝ) • (1, 0) := by simp
      rw [e, map_smul, Prod.smul_snd, smul_eq_mul] at h₂
      linarith
    rw [h₃, zero_mul, sub_zero] at hdet
    exact pos_of_mul_pos_left hdet h₁
  have hk : StrictMonoOn (fun s => (α (s, 0)).1) (Icc 0 1) := by
    have hc : ContinuousOn (fun s => (α (s, 0)).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn (hαc.comp (by fun_prop) fun s hs => ⟨hs, h0⟩)
    refine (hc.strictMonoOn_of_injOn_Icc' zero_le_one fun s hs s' hs' h => ?_).resolve_right
      fun hanti => ?_
    · have := hb.injOn (x₁ := (s, 0)) (x₂ := (s', 0)) ⟨hs, h0⟩ ⟨hs', h0⟩
        (Prod.ext h ((hbot s hs).trans (hbot s' hs').symm))
      exact (Prod.ext_iff.1 this).1
    · have h₁ : HasFDerivWithinAt (fun s => (α (s, 0)).1) _ (Icc (0 : ℝ) 1) (1 / 2) :=
        ((hA.hasFDerivWithinAt hmid).comp (f := fun s : ℝ => (s, (0 : ℝ))) (1 / 2 : ℝ)
          ((hasFDerivWithinAt_id _ _).prodMk (hasFDerivWithinAt_const _ _ _))
          fun s hs => ⟨hs, h0⟩).fst
      have h₂ := hanti.antitoneOn.derivWithin_nonpos (x := 1 / 2)
      rw [h₁.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one _ (by norm_num))] at h₂
      exact hpos.not_ge (by simpa using h₂)
  have hcorner : ∀ e, (α (level e, 0)).1 = level e := fun e => by
    obtain ⟨x, hx, hxe⟩ := hb.surjOn (show (level e, (0 : ℝ)) ∈ unitSquare from ⟨hlev e, h0⟩)
    have hx₂ : x.2 = 0 := by
      simpa [level] using (hh x hx false).2 (by simp [hxe, level])
    have hxe' : (α (x.1, 0)).1 = level e := by
      rw [← hx₂]
      exact congrArg Prod.fst hxe
    have hm := (hb.mapsTo (show (level e, (0 : ℝ)) ∈ unitSquare from ⟨hlev e, h0⟩)).1
    cases e
    · exact le_antisymm ((hk.monotoneOn (hlev false) hx.1 (by simpa [level] using hx.1.1)).trans
        hxe'.le) (by simpa [level] using hm.1)
    · exact le_antisymm (by simpa [level] using hm.2) (hxe'.ge.trans
        (hk.monotoneOn hx.1 (hlev true) (by simpa [level] using hx.1.2)))
  -- the boundary is kept
  choose! A' hA' using hα
  have hβ : MapsTo (invFunOn α unitSquare) openSquare openSquare :=
    mapsTo_openSquare (fun y hy => invFunOn_mem (hb.surjOn hy)) fun y hy =>
      ⟨_, hasStrictDerivWithinAt_invFunOn hb hA' hy⟩
  have hside : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, (α (level e, t)).1 ∈ ({0, 1} : Set ℝ) := by
    intro e t ht
    have hx : (level e, t) ∈ unitSquare := ⟨hlev e, Ioo_subset_Icc_self ht⟩
    have h₁ : α (level e, t) ∉ openSquare := fun h => by
      have h₂ := hβ h
      rw [hb.injOn.leftInvOn_invFunOn hx] at h₂
      cases e <;> simp [openSquare, level] at h₂
    have h₂ : (α (level e, t)).2 ∈ Ioo (0 : ℝ) 1 := by
      have h₃ := (hb.mapsTo hx).2
      have h₄ := fun e' => (hh _ hx e').not.1
      refine ⟨h₃.1.lt_of_ne' fun h => ?_, h₃.2.lt_of_ne fun h => ?_⟩
      · exact h₄ false (by simpa [level] using ht.1.ne') (by simpa [level] using h)
      · exact h₄ true (by simpa [level] using ht.2.ne) (by simpa [level] using h)
    have h₃ := (hb.mapsTo hx).1
    by_contra h
    rw [mem_insert_iff, mem_singleton_iff, not_or] at h
    exact h₁ ⟨⟨h₃.1.lt_of_ne' h.1, h₃.2.lt_of_ne h.2⟩, h₂⟩
  have hc : ContinuousOn (fun t => (α (level e, t)).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn (hαc.comp (by fun_prop) fun s hs => ⟨hlev e, hs⟩)
  have hm : MapsTo (fun t => (α (level e, t)).1) (Icc 0 1) {0, 1} := by
    have h := MapsTo.closure_of_continuousOn (hside e) (by rwa [closure_Ioo zero_ne_one])
    rw [closure_Ioo zero_ne_one] at h
    exact h.mono_right (toFinite {(0 : ℝ), 1}).isClosed.closure_subset
  have := isPreconnected_Icc.constant_of_mapsTo (toFinite _).isDiscrete hc hm ht h0
  exact this.trans (hcorner e)

end FurtherTheorems.GraphHQFT.Thickening

end
