/-
Regular cobordisms near the trivial one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.CobordismFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.GenericCobordisms
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ChangedStructures

/-!
# Regular cobordisms near the trivial one

A sequence of cobordisms that tends to the trivial one may be changed a little between the ends, so
that the discs that are counted are regular, and it still tends to the trivial one.

## Main results

* `KnotContact.IsVariedFamily.exists_norm_iteratedFDeriv_rescale_combine_le`: small coefficients
  give small changes at all scales.
* `KnotContact.IsNearTrivial.exists_isRegular`: the regular cobordisms.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (punctured isOpen_punctured)

/-- The derivatives of the sums are bounded at all scales by the coefficients. -/
theorem IsVariedFamily.exists_norm_iteratedFDeriv_rescale_combine_le
    {J W : Phase → Phase →L[ℝ] Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase}
    (h : IsVariedFamily J W μ) (k : ℕ) :
    ∃ C : ℝ, ∀ (t : Parameters), ∀ c > 0, ∀ x : Phase, 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2 →
      ‖iteratedFDeriv ℝ k (rescale c (combine μ t)) x‖ ≤ C * ‖t‖ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDerivWithin_tsum_le
    (μ := fun (c : Ioi (0 : ℝ)) i => rescale c (μ i))
    (h.bound.comp_index fun a : Ioi (0 : ℝ) × ℕ => (some a.2, a.1)) isOpen_shell k
  refine ⟨C, fun t c hc x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k isOpen_shell hx,
    iteratedFDerivWithin_congr (fun y _ => rescale_combine hc.ne' t y) hx]
  exact (hC ⟨c, hc⟩ t).2 x hx

variable {K K' : ℕ → SpaceKnot} {p p' : ℕ → Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} {R R' : ℝ}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)}

/-- **Regular cobordisms near the trivial one**, with the given diffeomorphisms. -/
theorem IsNearTrivial.exists_isRegular (h : IsNearTrivial C R J₀) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hn : ∀ n, HasMorseLinkChords (K n) (p n))
    (hn' : ∀ n, HasMorseLinkChords (K' n) (p' n)) (hR : R ≤ R')
    (hb : ∀ n, (∀ s, ‖K n 0 s‖ < R') ∧ ‖p n‖ < R' ∧
      ∀ q, ‖fderiv ℝ (C n).map q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4) :
    ∃ C' : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n), IsNearTrivial C' R' J₀ ∧
      (∀ n, (C' n).map = (C n).map) ∧ ∀ n, (C' n).IsShort → ∀ D : (C' n).Disc, D.IsCountedShape →
        (∀ E : LinkDisc (K' n) (p' n) (J' n), E.top = D.top →
          E.arity = 0 ∨ E.arity = 1 ∧ E.IsProductShape → E.IsRegular) → D.problem.IsRegular := by
  set O : Set Phase := {x | 2 < ‖x.2‖ ∧ ‖x.2‖ < 3 ∧ ‖x.1‖ < R'} with hO
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_snd.norm).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))
  have hOb : Bornology.IsBounded O := by
    refine (Metric.isBounded_ball (x := (0 : Phase)) (r := max R' 3)).subset fun x hx => ?_
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (hx.2.2.trans_le (le_max_left _ _)) (hx.2.1.trans_le (le_max_right _ _))
  choose μ hμ hμC using fun n => (C n).exists_isLocalFamily (hJ n) (hJ' n) hOo hOb fun x hx => by
    rw [h.ratio_eq n]
    exact ⟨by linarith [hx.1], by linarith [(norm_cotangentLift_le (hb n).2.2 x).1, hx.2.1]⟩
  choose G hG hGd hGr using fun n => (C n).exists_isGδ_isRegular (hJ n) (hJ' n) (hn n) (hn' n)
    (hb n).1 (hb n).2.1 (fun x hx hxR => h.far n x hx (hR.trans hxR)) one_le_two
    (by norm_num : (2 : ℝ) < 3) (h.upper n) (hμ n)
  -- small coefficients
  have h1 (n : ℕ) : ∃ t ∈ G n, ‖t‖ < 1 ∧ ∀ k ≤ n, ∀ c > 0, ∀ x : Phase,
      1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2 →
        ‖iteratedFDeriv ℝ k (rescale c (combine (μ n) t)) x‖ ≤ 1 / (n + 1) := by
    choose B hB using (hμ n).exists_norm_iteratedFDeriv_rescale_combine_le
    set S : ℝ := ∑ k ∈ Finset.range (n + 1), |B k| + 1
    have hS : 0 < S := by positivity
    obtain ⟨t, htG, ht⟩ := (hGd n).exists_dist_lt 0 (show 0 < min 1 (1 / (n + 1) / S) by positivity)
    rw [dist_zero_left, lt_min_iff, lt_div_iff₀ hS] at ht
    refine ⟨t, htG, ht.1, fun k hk c hc x hx => (hB k t c hc x hx).trans (le_trans ?_ ht.2.le)⟩
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) ?_) (norm_nonneg t)
    exact (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans (le_add_of_nonneg_right one_pos.le)
  choose t htG ht htn using h1
  choose C' hmap hratio hacs using fun n => hμC n (t n) (ht n)
  have hsame (n : ℕ) {x : Phase} (hx : x.2 ≠ 0) (hxO : x ∉ O) : (C' n).acs x = (C n).acs x := by
    rw [hacs, (hμ n).vary_eq (t n) hx hxO]
    exact ((hJ n).isCompatible hx).uncayley_cayley ((C n).isTamed hx)
  refine ⟨C', ⟨?_, ?_, fun n x hx hx2 => ?_, fun n x hx3 => ?_, fun n => ?_, fun n x hx hxR => ?_⟩,
    hmap, fun n => hGr n (t n) (htG n) (ht n) (C' n) (hmap n) (hratio n) (hacs n)⟩
  · simpa only [hmap] using h.tendsto_map
  · refine h.tendstoAtScales_vary hJ (V := fun n => combine (μ n) (t n)) (fun s hs =>
      isSmoothLimit_rescale (fun n => (hμ n).contDiffOn_combine (t n)) htn hs)
      (fun n => (hμ n).isContraction (t n) (ht n)) fun n x _ => ?_
    rw [hacs]
    rfl
  · rw [hsame n hx fun hxO => hxO.1.not_ge hx2, h.lower n x hx hx2]
  · have hx : x.2 ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [hsame n hx fun hxO => hxO.2.1.not_ge hx3, h.upper n x hx3, hmap]
  · rw [hratio, h.ratio_eq]
  · rw [hsame n hx fun hxO => hxO.2.2.not_ge hxR, hmap]
    exact h.far n x hx (hR.trans hxR)

end KnotContact

end
