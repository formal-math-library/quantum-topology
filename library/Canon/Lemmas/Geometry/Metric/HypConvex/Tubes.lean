/-
Disjointness of the tubes about the ends of a group of isometries.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Isometry

/-!
# A Margulis lemma for tubes

Each end `A` has, at each level `t`, a signed distance `h t A` from its tube: the distance from an
axis less `arsinh (t / α)`, or a Busemann function less a constant, normalised so that the turn
`m A` about the end moves the points of the tube by about `t`.  If at a disjoint level the turn
moves the points at most `2t` outside the tube by at most `3t`, the tubes stay disjoint: at a point
of contact the turn about one end carries the other tube onto a third one that overlaps it.

## Main results

* `HypConvex.tubes_disjoint`.
-/

open Real Set Filter
open scoped Topology

namespace HypConvex

variable {X ι : Type*} [MetricSpace X]

/-- **Disjoint tubes**: two tubes of the top level are disjoint. -/
theorem tubes_disjoint {h : ℝ → ι → X → ℝ} {m : ι → X → X} {act : ι → ι → ι} {t₁ t₀ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₀ : t₁ ≤ t₀) (hlip : ∀ t A x y, h t A x ≤ h t A y + dist x y)
    (hmono : ∀ t t' A x, t₁ ≤ t → t ≤ t' → t' ≤ t₀ → h t' A x ≤ h t A x ∧
      h t A x ≤ h t' A x + log (t' / t))
    (hdesc : ∀ t A x s, t₁ ≤ t → t ≤ t₀ → 0 ≤ s → s ≤ h t A x + 2 * t → ∀ ε > 0,
      ∃ y, dist x y ≤ s + ε ∧ h t A y ≤ h t A x - s)
    (hequiv : ∀ t A B x, h t (act A B) (m A x) = h t B x)
    (hne : ∀ A B, A ≠ B → act A B ≠ B)
    (hrot : ∀ t, t₁ ≤ t → t ≤ t₀ → (∀ A B, A ≠ B → ∀ x, 0 ≤ h t A x + h t B x) →
      ∀ A q, h t A q ≤ 2 * t → dist q (m A q) ≤ 3 * t)
    (hstart : ∀ A B, A ≠ B → ∀ x, 0 ≤ h t₁ A x + h t₁ B x)
    {A B : ι} (hAB : A ≠ B) (x : X) : 0 ≤ h t₀ A x + h t₀ B x := by
  set S := {t | t₁ ≤ t ∧ t ≤ t₀ ∧ ∀ A B, A ≠ B → ∀ x, 0 ≤ h t A x + h t B x} with hSdef
  have hne' : S.Nonempty := ⟨t₁, le_rfl, ht₁₀, hstart⟩
  have hbdd : BddAbove S := ⟨t₀, fun t ht => ht.2.1⟩
  set T := sSup S with hT
  have hT₁ : t₁ ≤ T := le_csSup hbdd ⟨le_rfl, ht₁₀, hstart⟩
  have hT0 : 0 < T := ht₁.trans_le hT₁
  have hT₀ : T ≤ t₀ := csSup_le hne' fun t ht => ht.2.1
  have hlogto : Tendsto (fun u => log (u / T)) (𝓝 T) (𝓝 0) := by
    have hc : ContinuousAt (fun u => log (u / T)) T :=
      (continuousAt_id.div_const T).log (by simp [hT0.ne'])
    simpa [hT0.ne'] using hc.tendsto
  have hTS : ∀ A B, A ≠ B → ∀ x, 0 ≤ h T A x + h T B x := by
    intro A B hAB x
    obtain ⟨u, -, hulim, huS⟩ := exists_seq_tendsto_sSup hne' hbdd
    refine ge_of_tendsto (x := atTop) (f := fun n => h T A x + h T B x + 2 * log (T / u n))
      ?_ (Eventually.of_forall fun n => ?_)
    · have hc : ContinuousAt (fun u => log (T / u)) T :=
        (continuousAt_const.div continuousAt_id hT0.ne').log (div_ne_zero hT0.ne' hT0.ne')
      have h1 := ((hc.tendsto.comp hulim).const_mul 2).const_add (h T A x + h T B x)
      rw [div_self hT0.ne', log_one, mul_zero, add_zero] at h1
      exact h1
    · have hu := huS n
      have e₁ := (hmono _ T A x hu.1 (le_csSup hbdd hu) hT₀).2
      have e₂ := (hmono _ T B x hu.1 (le_csSup hbdd hu) hT₀).2
      linarith [hu.2.2 A B hAB x]
  rcases hT₀.eq_or_lt with hT₀' | hlt
  · exact hT₀' ▸ hTS A B hAB x
  exfalso
  obtain ⟨δ, hδ, hlog⟩ := Metric.eventually_nhds_iff.1
    ((tendsto_order.1 hlogto).2 (T / 8) (by positivity))
  set T' := min t₀ (T + δ / 2) with hT'
  have hTT' : T < T' := lt_min hlt (by linarith)
  have hη : log (T' / T) < T / 8 := by
    refine hlog ?_
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hTT')]
    linarith [min_le_right t₀ (T + δ / 2)]
  obtain ⟨A, B, hAB, x, hneg⟩ : ∃ A B, A ≠ B ∧ ∃ x, h T' A x + h T' B x < 0 := by
    by_contra hall
    push Not at hall
    exact absurd (le_csSup hbdd
      ⟨hT₁.trans hTT'.le, min_le_left _ _, fun A B hAB x => hall A B hAB x⟩) (not_le.2 hTT')
  have eA := (hmono T T' A x hT₁ hTT'.le (min_le_left _ _)).2
  have eB := (hmono T T' B x hT₁ hTT'.le (min_le_left _ _)).2
  have hsum0 := hTS A B hAB x
  -- a point deep in the tube of `B` at most `2T` outside that of `A`
  obtain ⟨y, hyA, hyB⟩ : ∃ y, h T A y ≤ 2 * T ∧ h T B y < T / 4 + T / 8 - 2 * T := by
    rcases le_total (2 * T) (h T A x) with hA | hA
    · obtain ⟨y, hy, hyA⟩ := hdesc T A x (h T A x - 2 * T) hT₁ hT₀ (by linarith) (by linarith)
        (T / 8) (by positivity)
      exact ⟨y, by linarith,
        by linarith [hlip T B y x, dist_comm x y]⟩
    · obtain ⟨y, hy, hyB⟩ := hdesc T B x (2 * T - h T A x) hT₁ hT₀ (by linarith) (by linarith)
        (T / 32) (by positivity)
      have hyA : h T A y ≤ 2 * T + T / 32 := by linarith [hlip T A y x, dist_comm x y]
      rcases le_total (h T A y) (2 * T) with h' | h'
      · exact ⟨y, h', by linarith⟩
      · obtain ⟨w, hw, hwA⟩ := hdesc T A y (h T A y - 2 * T) hT₁ hT₀ (by linarith) (by linarith)
          (T / 32) (by positivity)
        exact ⟨w, by linarith, by linarith [hlip T B w y, dist_comm w y]⟩
  have hd := hrot T hT₁ hT₀ hTS A y hyA
  have hmove := hlip T (act A B) y (m A y)
  rw [hequiv] at hmove
  linarith [hTS (act A B) B (hne A B hAB) y]

end HypConvex
