import Canon.Lemmas.FurtherTheorems.ToricThreshold.LongRuns
import Canon.Lemmas.FurtherTheorems.ToricThreshold.SharpPeierls

/-!
# Failures of the likeliest chain

The qubit errors and the wrong measurements of `T` rounds on the `L × L` torus are independent,
each with its own probability, none above `0.0114`.  With high probability every likeliest chain of
the history graph that has the boundary of the actual errors differs from them by a chain that
projects to a boundary of faces.

## Main results

* `FurtherTheorems.ToricThreshold.sum_errorWeight_le_of_likeliest`: the probability that some likeliest
  chain is wrong is at most `80 * L ^ 2 * (T + 1) * 0.9999 ^ L`.
-/

open Finset EdgeTrail TorusChain

namespace FurtherTheorems.ToricThreshold

variable {L T : ℕ} [NeZero L]

/-- A cycle of the history graph that does not project to a boundary of faces contains a closed
trail of at least `L` edges. -/
theorem exists_long_trail {S : Finset (History L T)}
    (hS : IsCycle (histSrc src) (histTgt tgt) S) (hnot : ¬ ∃ x, faceBoundary x = proj (chain S)) :
    ∃ v l, IsWalk (histSrc src) (histTgt tgt) v l v ∧ l.Nodup ∧ l.toFinset ⊆ S ∧ L ≤ l.length := by
  obtain ⟨b, hb⟩ : ∃ b, ∑ e, proj (chain S) e * seam b 0 e ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot (exists_faceBoundary_eq
      (boundary_proj_eq_zero (isCycle_iff_boundary_eq_zero.mp hS)) h)
  let φ : ZMod L → History L T → ZMod 2 := fun c => Sum.elim (fun y => seam b c y.1) fun _ => 0
  have hφ : ∀ (c : ZMod L) (A : Finset (History L T)),
      ∑ y ∈ A, φ c y = ∑ e, proj (chain A) e * seam b c e := fun c A => by
    rw [sum_eq_sum_chain_mul, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [φ, proj, sum_mul]
  have hone : ∑ y ∈ S, φ 0 y = 1 := by
    rw [hφ]
    exact ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_left hb
  obtain ⟨v, l, hw, hl, hsub, hodd⟩ := hS.exists_odd_closed_trail (φ 0) hone
  have hall : ∀ c, ∑ y ∈ l.toFinset, φ c y = 1 := fun c => by
    rw [hφ, winding_eq (boundary_proj_eq_zero (isCycle_iff_boundary_eq_zero.mp (hw.isCycle hl))),
      ← hφ, hodd]
  have hcov : (univ : Finset (ZMod L)) ⊆
      l.toFinset.image (Sum.elim (fun y => coord b y.1.1) fun y => coord b y.1) := fun c _ => by
    obtain ⟨y, hy, hne⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hall c]; decide)
    refine mem_image.mpr ⟨y, hy, ?_⟩
    cases y with
    | inl y => exact by_contra fun hc => hne (if_neg fun hh => hc hh.2)
    | inr y => exact absurd rfl hne
  refine ⟨v, l, hw, hl, hsub, ?_⟩
  simpa [List.toFinset_card_of_nodup hl] using (card_le_card hcov).trans card_image_le

/-- On the torus of length at least four, let every edge of the history graph fail with its own
probability of at most `0.0114`. The probability that some likeliest chain with the boundary of the
failed edges differs from them by a chain that does not project to a boundary of faces is at most
`80 * L ^ 2 * (T + 1) * 0.9999 ^ L`. -/
theorem sum_errorWeight_le_of_likeliest (hL : 4 ≤ L) {p : History L T → ℝ} (h0 : ∀ e, 0 ≤ p e)
    (h1 : ∀ e, p e ≤ 0.0114) (P : Finset (Finset (History L T)))
    (hP : ∀ E ∈ P, errorWeight p E ≠ 0 → ∃ C : Finset (History L T),
      IsCycle (histSrc src) (histTgt tgt) (symmDiff E C) ∧ errorWeight p C ≠ 0 ∧
      (∀ Z, IsCycle (histSrc src) (histTgt tgt) Z →
        errorWeight p (symmDiff C Z) ≤ errorWeight p C) ∧
      ¬ ∃ x, faceBoundary x = proj (chain (symmDiff E C))) :
    ∑ E ∈ P, errorWeight p E ≤ 80 * (L ^ 2 * (T + 1)) * 0.9999 ^ L := by
  have hlt : ∀ e, p e < 1 := fun e => (h1 e).trans_lt (by norm_num)
  have hD : ∀ v, #(edgesAt (histSrc src) (histTgt tgt) v : Finset (History L T)) ≤ 5 + 1 :=
    card_incident_hist_le card_incident_le
  refine (sum_errorWeight_le_of_trail (y := 0.1074) (z := 0.1062) (ρ := 0.9999) (r := 0.991)
    (κ := fun x u => longWeight 0.1074 (numSteps (position u - position x))) h0 hlt (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun e => ?_) (fun e => ?_)
    (fun x u => longWeight_nonneg (by norm_num) _)
    (fun x l u => pow_length_le_longWeight hL (by norm_num) (by norm_num)) hD
    (sum_longWeight_le (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by omega : 0 < L) P fun E hE hE0 => ?_).trans ?_
  · rw [div_le_iff₀ (sub_pos.mpr (hlt e))]
    nlinarith [h0 e, h1 e]
  · nlinarith [h0 e, h1 e]
  · obtain ⟨C, hcyc, hC0, hmax, hnot⟩ := hP E hE hE0
    obtain ⟨v, l, hw, hl, hsub, hlen⟩ := exists_long_trail hcyc hnot
    exact ⟨v, v, l, hw, hl, hlen, prod_odds_le h0 hlt hC0 (hmax _ (hw.isCycle hl)) hsub⟩
  · have hcard : (Fintype.card (Site L × Fin (T + 1)) : ℝ) = L ^ 2 * (T + 1) := by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]
      push_cast
      ring
    rw [hcard, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (0 : ℝ) ≤ L ^ 2 * (T + 1) := by positivity
    norm_num
    linarith

end FurtherTheorems.ToricThreshold
