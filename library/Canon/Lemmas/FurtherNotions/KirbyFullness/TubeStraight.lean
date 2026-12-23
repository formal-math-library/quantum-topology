/-
Framed links are isotoped to links that run straight through the tube of a 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Tube
import Canon.Lemmas.FurtherNotions.KirbyFullness.Zoom

/-!
# Framed links that run straight through the tube of a handle

A framed link that meets the tube of a handle in rays of a cone of directions only is isotopic to
one that runs radially through the tube, in given directions.

## Main results

* `FurtherNotions.KirbyFullness.exists_straight_tube`.
-/

open Set Function Filter Topology Skein FurtherNotions.RelativeHandlebody FurtherNotions.KirbyIsotopy
open FurtherNotions.RelativeHandlebody.Region
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

variable {R : Region} {φ : AttachingMap} {m : ℝ} {N : E2 → Space} {P : Space → E2} {D : Set Space}

/-- A compact set that meets the tube in rays of a cone of directions only meets a smaller tube in
rays of a compact set of directions. -/
theorem exists_isCompact_directions (hR : HasWideFeet R m) (hφ : φ ∈ R.feet)
    (hN : IsDirections N P D) (hD : ∀ b, ∀ v ∈ D, ‖v‖ < 2 ^ m → φ b v ∈ R.carrier) (x₀ : R.Front)
    {A : Set R.Front} (hA : IsCompact A) (hAD : ∀ b v, ‖v‖ < 2 ^ m → ∀ h : φ b v ∈ R.outside,
      R.toFront ⟨φ b v, h⟩ ∈ A → v ∈ D) {β : ℝ} (hβ : 1 ≤ β) (hβm : β < m) :
    ∃ K, IsCompact K ∧ ∀ u ∈ Icc (-β) β, ∀ x, tubeChart x₀ φ N (u, x) ∈ A → x ∈ K := by
  have hB := isBox_tubeChart hR hφ hN hD x₀
  have h2 : (2 : ℝ) ^ β < 2 ^ m := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβm
  let S : Set R.Front := A ∩ tube R φ (Metric.closedBall 0 (2 ^ β))
  have hS : IsCompact S := hA.inter_right (isClosed_tube hR hφ (by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hβ) h2)
  have hsub : S ⊆ tubeChart x₀ φ N '' (Ioo (-m) m ×ˢ univ) := by
    rintro _ ⟨hy, b, v, hv, h, rfl⟩
    have hv := mem_closedBall_zero_iff.1 hv
    obtain ⟨u, hu, -, e⟩ := toFront_eq_tubeChart hR hφ hN hD x₀ b (hAD b v (hv.trans_lt h2) h hy)
      (hv.trans_lt h2) h
    exact ⟨_, ⟨abs_lt.1 hu, mem_univ _⟩, e.symm⟩
  refine ⟨(fun y => (invFunOn (tubeChart x₀ φ N) (Ioo (-m) m ×ˢ univ) y).2) '' S,
    hS.image_of_continuousOn fun y hy => ?_, fun u hu x hx => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hsub hy
    exact (isLocalDiffeomorphAt_invFunOn hB.isOpen_prod hB.injOn hz
      (hB.isLocalDiffeomorphAt z hz)).contMDiffAt.continuousAt.snd.continuousWithinAt
  · have hu' : |u| ≤ β := abs_le.2 hu
    obtain ⟨b, h, e⟩ := exists_tubeChart_eq hR hφ hN hD x₀ (hu'.trans_lt hβm) x
    refine ⟨_, ⟨hx, b, _, ?_, h, e.symm⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, hN.norm_smul_rpow]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hu'
    · exact congrArg Prod.snd (hB.injOn.leftInvOn_invFunOn
        ⟨abs_lt.1 (hu'.trans_lt hβm), mem_univ x⟩)

/-- The crossings of the cores of the bands `b` with the sphere of radius `r` round the centre of
the foot `φ false`, each core being run through once. -/
def sphereCrossings (R : Region) (φ : AttachingMap) {n : ℕ} (b : Fin n → ℝ × ℝ → R.Front) (r : ℝ) :
    Set (Fin n × ℝ) :=
  {p | p.2 ∈ Ico (0 : ℝ) 1 ∧ ∃ v, ‖v‖ = r ∧ φ false v ∈ R.trace {b p.1 (p.2, 0)}}

/-- **Straightening in a tube.**  Let the bands `b` meet the tube of a handle in rays of a cone of
directions only.  Then an isotopy in the tube carries thin bands to bands that run radially through
a smaller tube, in directions given by short arcs of the curves `γ`.  The number of curves is the
number of crossings of the cores with a sphere in the tube, and what lies in the smaller tube
afterwards was in the tube of radius `2` before. -/
theorem exists_straight_tube (hR : HasWideFeet R m) (hφ : φ ∈ R.feet)
    (hN : IsDirections N P D) (hD : ∀ b, ∀ v ∈ D, ‖v‖ < 2 ^ m → φ b v ∈ R.carrier) {n : ℕ}
    {b : Fin n → ℝ × ℝ → R.Front} (hb : IsBandFamily (𝓡 3) b)
    (hbD : ∀ e v, ‖v‖ < 2 ^ m → ∀ h : φ e v ∈ R.outside,
      R.toFront ⟨φ e v, h⟩ ∈ bandSet b → v ∈ D) {r : ℝ} (hr : 2 ≤ r) (hrm : r < 2 ^ m)
    {γ : ∀ k, Fin k → ℝ → E2} (hγ : ∀ k j, ContDiff ℝ ∞ (γ k j))
    (hγ0 : ∀ k, Injective fun j => γ k j 0) (hγ' : ∀ k j, deriv (γ k j) 0 ≠ 0) :
    ∃ (w : ℝ) (g : R.Front → R.Front), 0 < w ∧ w ≤ 1 ∧
      IsIsotopyEnd (𝓡 3) (tube R φ (D ∩ Metric.ball 0 (2 ^ m))) g ∧
      (∀ y ∈ bandSet (thinBand w b), g y ∈ tube R φ (D ∩ Metric.closedBall 0 r) →
        y ∈ tube R φ (Metric.ball 0 2)) ∧ ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 2,
        ∀ t, |t| ≤ 1 → ∀ e, ∀ v ∈ D, ‖v‖ ≤ r → ∀ h : φ e v ∈ R.outside,
          (∃ i s, g (b i (s, w * t)) = R.toFront ⟨φ e v, h⟩) ↔
            ∃ j, γ (sphereCrossings R φ b r₀).ncard j (w * t) = P v := by
  rcases isEmpty_or_nonempty R.Front with he | ⟨⟨x₀⟩⟩
  · exact ⟨1, id, one_pos, le_rfl, .id _, fun y => (he.false y).elim, 1,
      ⟨by norm_num, one_lt_two⟩, fun t _ e v _ _ h => (he.false (R.toFront ⟨_, h⟩)).elim⟩
  have hB := isBox_tubeChart hR hφ hN hD x₀
  have hr2 : (2 : ℝ) ^ Real.logb 2 r = r := Real.rpow_logb two_pos (by norm_num) (by linarith)
  have h1 : 1 ≤ Real.logb 2 r := by
    rw [← Real.rpow_le_rpow_left_iff one_lt_two, hr2, Real.rpow_one]
    exact hr
  have hm : Real.logb 2 r < m := by rwa [← Real.rpow_lt_rpow_left_iff one_lt_two, hr2]
  obtain ⟨β, hβ, hβm⟩ := exists_between hm
  obtain ⟨K, hK, hKb⟩ := exists_isCompact_directions hR hφ hN hD x₀
    (FramedLink.isCompact_coe ⟨bandSet b, n, b, hb, rfl⟩) hbD (h1.trans hβ.le) hβm
  obtain ⟨w, g, hw, hw1, hg, hgb, u₀, hu₀, h⟩ := hB.exists_straight hb
    (Icc_subset_Ioo (neg_lt_neg hβm) hβm) (neg_lt_neg hβ) (by linarith) hβ
    (show (-1 : ℝ) < 1 by norm_num) (Ioo_subset_Ioo (by linarith) (by linarith)) hK (subset_univ K)
    (fun u hu x _ hx => hKb u hu x hx) hγ hγ0 (fun _ _ => mem_univ _) hγ'
  have hcr : crossings univ (tubeChart x₀ φ N) b u₀ = sphereCrossings R φ b (2 ^ u₀) := by
    ext p
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨⟨u, x⟩, ⟨hu, -⟩, e⟩
      obtain rfl : u = u₀ := hu
      obtain ⟨h, e'⟩ := exists_tubeChart_eq_false hR hφ hN hD x₀ hu₀.1 (hu₀.2.trans_le hR.one_le) x
      exact ⟨_, hN.norm_smul_rpow x u, h, e'.symm.trans e⟩
    · rintro ⟨v, hv, h, e⟩
      have e : R.toFront ⟨φ false v, h⟩ = b p.1 (p.2, 0) := e
      have hvD := hbD false v (hv.trans_lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (hu₀.2.trans_le hR.one_le))) h (e ▸ ⟨p.1, p.2, 0, by simp, rfl⟩)
      obtain ⟨h', e'⟩ := exists_tubeChart_eq_false hR hφ hN hD x₀ hu₀.1
        (hu₀.2.trans_le hR.one_le) (P v)
      refine ⟨(u₀, P v), ⟨rfl, mem_univ _⟩, e'.trans (Eq.trans ?_ e)⟩
      congr 2
      rw [← hv, hN.norm_smul_apply v hvD]
  refine ⟨w, g, hw, hw1, hg.mono ?_, ?_, 2 ^ u₀, two_rpow_mem_Ioo_iff.2 hu₀,
    fun t ht e v hv hvr h' => ?_⟩
  · rintro _ ⟨⟨u, x⟩, ⟨hu, -⟩, rfl⟩
    obtain ⟨b, h, e⟩ := exists_tubeChart_eq hR hφ hN hD x₀ (abs_lt.2 hu) x
    refine ⟨b, _, ⟨hN.smul_mem x _ (two_rpow_pos _), ?_⟩, h, e.symm⟩
    rw [mem_ball_zero_iff, hN.norm_smul_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (abs_lt.2 hu)
  · rintro y hy ⟨e, v, ⟨hv, hvr⟩, h', e'⟩
    have hvr := mem_closedBall_zero_iff.1 hvr
    obtain ⟨u, -, hu, e₁⟩ := toFront_eq_tubeChart hR hφ hN hD x₀ e hv (hvr.trans_lt hrm) h'
    obtain ⟨⟨u', x⟩, ⟨hu', -⟩, rfl⟩ := hgb y hy ⟨(u, P v),
      ⟨abs_le.1 (hu _ h1 (hvr.trans_eq hr2.symm)), mem_univ _⟩, e₁.symm.trans e'⟩
    have hu'' := abs_lt.2 hu'
    obtain ⟨b, h₁, e₂⟩ := exists_tubeChart_eq hR hφ hN hD x₀ (hu''.trans_le hR.one_le) x
    refine ⟨b, _, ?_, h₁, e₂.symm⟩
    rw [mem_ball_zero_iff, hN.norm_smul_rpow]
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hu''
  · obtain ⟨u, -, hu, e⟩ := toFront_eq_tubeChart hR hφ hN hD x₀ e hv (hvr.trans_lt hrm) h'
    rw [e, ← hcr]
    exact h t ht u (abs_le.1 (hu _ h1 (hvr.trans_eq hr2.symm))) (P v) (mem_univ _)

end FurtherNotions.KirbyFullness

end
