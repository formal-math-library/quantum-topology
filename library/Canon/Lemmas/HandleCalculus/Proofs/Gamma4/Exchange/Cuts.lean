/-
The value of a slab ball with a loop is carried through the exchange of its saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cancel
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cuts.Capped
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cuts.Inner
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cuts.Shifted
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Discs
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Exists

/-!
# Cuts for the exchange

While the disc of the loop holds a circle of the top section, a cut along an innermost one leaves
the core in a ball which is again given by the model with that loop, with fewer circles on the
levels. When the disc is empty, a cut along the loop leaves the core in a capped ball. On the
other sides the shift rests, so the value of a slab ball is carried through the exchange.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.IsLoop.isValue_exchange`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4.SaddlePair

variable {X Y : SaddlePair} {A : Finset ℝ} {V : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Models with the same level and unit have the same relative heights. -/
theorem relHeight_eq_of_eq (hl : Y.level = X.level) (hu : Y.unit = X.unit) (p : ℂ × ℝ) :
    Y.relHeight p = X.relHeight p := by
  simp [relHeight, hl, hu]

/-- Shifts pass to models with the same level, unit and charts. -/
theorem IsExchangeShift.of_eq (hV : X.IsExchangeShift V) (hl : Y.level = X.level)
    (hu : Y.unit = X.unit) (hc : Y.chart = X.chart) : Y.IsExchangeShift V where
  isDiffeoPath := hV.isDiffeoPath
  zero := hV.zero
  fst_eq := hV.fst_eq
  strictMono := hV.strictMono
  eq_self u p h := hV.eq_self u p (by rwa [hc, relHeight_eq_of_eq hl hu] at h)
  shift_first := by
    simpa only [hc, hl, hu] using hV.shift_first
  shift_second := by
    simpa only [hc, hl, hu] using hV.shift_second

/-- **The value of a slab ball with a loop is carried through the exchange.** -/
theorem IsLoop.isValue_exchange
    {ψ : ℂ ≃ₘ[ℝ] ℂ} (hL : X.IsLoop ψ) (hconn : X.chart 1 0 ∈ X.nodeComponent) {h : ℝ}
    {B : Set (ℂ × ℝ)} {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hh : 7 / 2 < h)
    (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (hlev : X.bandLevels ⊆ A)
    (hA : ∀ a ∈ A, a ∈ X.bandLevels ∨ 4 < |(a - X.level) / X.unit|) (hst : IsStraight A B)
    (hadm : IsAdmissible A B) (hV : X.IsExchangeShift V) (hφ : IsValue A B φ) :
    IsValue A (V 1 '' B) (φ.trans (V 1)) := by
  obtain ⟨F, hF⟩ := hst.exists_circleFamily hB.1
  induction hn : F.card using Nat.strong_induction_on generalizing X h B φ F with
  | _ n ih =>
  by_cases hne : ∃ v ∈ ψ '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v = 0
  · -- a circle of the top section in the disc of the loop
    obtain ⟨γ, K', hγψ, hγ, hK', hd, hZ⟩ := hL.exists_inner_circle X hconn hne
    obtain ⟨a, c, κ, B₁, B₂, P, Q, m, hcA, hc, ha, hs, hcore, hcs, hm, hmh, hfar⟩ :=
      hB.exists_cut_inner hh hconn hlev hst hγ hK' hd hZ
    refine hB.isValue_trans (by linarith) hV hφ hst hadm hcA hc ha hs hcore hL fun φ₂ h₂ => ?_
    obtain ⟨Y, hl, hu, hch, hf, hYconn, hpl, hmem⟩ := hB.exists_piece hconn hs hcore
      (by linarith) hmh hfar ((isCompact_sphere (0 : ℂ) 1).image ψ.continuous)
      (((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
        (0 : ℂ) zero_le_one).image _ ψ.continuous.continuousOn).isPreconnected)
      (hL.nonempty_inter_coreBase X) (fun p hp hpD hpf =>
        hB.mem_upper_of_core (by linarith) hc ha hs hcore hL (hp.trans_lt hmh)
          ((hB.mem_frontier_iff (hp.trans_lt hmh)).1 hpf) (.inr hpD) (.inl fun hm' => by
            obtain ⟨x, hx, e'⟩ := hpD
            obtain ⟨y, hy, e⟩ := hγψ (image_mono sphere_subset_closedBall (hcs ▸ hm'))
            rw [ψ.injective (e.trans e'.symm)] at hy
            exact absurd (mem_sphere_zero_iff_norm.1 hx) (mem_ball_zero_iff.1 hy).ne))
    obtain ⟨F₂, hF₂, hlt⟩ := hs.divides.exists_circleFamily hcA hF
    have hY : Y.bandLevels = X.bandLevels := by simp [bandLevels, levels, hl, hu]
    exact ih _ (hn ▸ hlt) (hL.of_eqOn hch hf fun v hv => hpl v (.inl hv)) hYconn
      (h := (7 / 2 + m) / 2) (by linarith)
      ⟨hs.isBall₂, fun p hp => hmem p (by rw [relHeight_eq_of_eq hl hu] at hp; linarith)⟩
      (hY ▸ hlev) (by simpa only [hY, hl, hu] using hA)
      (hs.divides.isStraight_right hcA hst) (hs.divides.isAdmissible_right hcA hst hadm)
      (hV.of_eq hl hu hch) h₂ F₂ hF₂ rfl
  · -- the disc of the loop is empty
    push Not at hne
    obtain ⟨K', hK', hd, hZ⟩ := hL.exists_loop_slice X hne
    have hl3 : X.level + 3 * X.unit ∈ A := hlev (by simp [bandLevels, levels])
    obtain ⟨c, κ, B₁, B₂, P, Q, hcA, hc, hσ, -, ⟨hcb, hcs, hci⟩, hs⟩ := X.exists_cutAt hB.1 hst
      hl3 hK' hd (by rw [hB.slice_eq (by norm_num) (by linarith), hZ]) one_pos
    have hLc : X.IsLoop c.chart :=
      ⟨hcs ▸ hL.sectionFun_eq_zero, hcs ▸ hL.left_mem, hcb ▸ hL.right_notMem,
        hcb ▸ hL.disjoint_box⟩
    have hemc : ∀ v ∈ c.chart '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0 := hci ▸ hne
    obtain ⟨hcore, Y, hl, hu, hch, hLY, hemY, hP⟩ := hB.exists_isCappedBall hh hconn hc hσ hLc hemc
        hs
    refine hB.isValue_trans (by linarith) hV hφ hst hadm hcA.flip hc.flip (by norm_num) hs.flip
      hcore hL fun φ₁ h₁ => ?_
    obtain ⟨K, C, hC⟩ := Y.exists_cancellation hLY hemY (by norm_num : (-(3 / 2) : ℝ) ≤ 0) hP
    have hY : Y.levels = X.levels := by simp [levels, hl, hu]
    refine hP.isValue_exchange hLY hC (hY ▸ (Finset.subset_union_left.trans hlev))
      (fun b hb => ?_) (hs.flip.divides.isStraight_right hcA.flip hst)
      (hs.flip.divides.isAdmissible_right hcA.flip hst hadm) (hV.of_eq hl hu hch) h₁
    rw [hY, hl, hu]
    rcases hA b hb with hb' | hb'
    · rcases Finset.mem_union.1 hb' with h' | h'
      · exact .inl h'
      · refine .inr ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at h'
        rcases h' with rfl | rfl <;>
          simp only [sub_sub_cancel_left, add_sub_cancel_left, neg_div, abs_neg, mul_div_assoc,
            div_self X.unit_ne_zero, mul_one] <;> norm_num
    · exact .inr (by linarith)

end HandleCalculus.Gamma4.SaddlePair

end
