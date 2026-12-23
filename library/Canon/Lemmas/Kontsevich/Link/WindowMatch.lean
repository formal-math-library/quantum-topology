/-
Links that differ inside a window of one component, and the step between two links with the same
zigzag pattern.
-/
import Canon.Lemmas.Kontsevich.Link.Window
import Canon.Lemmas.Kontsevich.Link.Segment
import Canon.Lemmas.Kontsevich.Invariance.WindowMatch

/-!
# Matching two links in a window

Two Morse links that are modifications of one link inside a window of its component `i`, near
enough to it, and whose heights on that component have the same zigzag pattern on the window,
are the two ends of one step (`Kontsevich.LinkInvariance.morseStep_of_same_pattern`): the
segment between them is a family of Morse links with pairwise different critical values.  For
the knots of the component `i` this is `Kontsevich.Invariance.morseStep_of_same_pattern`; the
other components are the same for the three links, they stay away from the window, and their
critical levels stay away from the level of the window.

## Main results

* `Kontsevich.LinkInvariance.IsWindowBase.of_modif`,
  `Kontsevich.LinkInvariance.IsWindowModif.trans`: links that differ inside a window.
* `Kontsevich.LinkInvariance.morseStep_of_same_pattern`: the matching step.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-! ### Links that differ in a window -/

/-- A modification of a link inside a window has the heights of the link on the other
components. -/
theorem IsWindowModif.height_eq_other {L₀ L : Link3 k} {i : Fin k} {s₀ r ν₀ ν₁ κ c₀ η : ℝ}
    (h : IsWindowModif L₀ L i s₀ r ν₀ ν₁ κ c₀ η) {j : Fin k} (hj : j ≠ i) :
    L.height j = L₀.height j :=
  funext fun s => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (h.eq_other j hj s)

/-- A modification of a link inside a window that stays nearer to the link than the window is
separated from the rest has the same window, with a smaller distance. -/
theorem IsWindowBase.of_modif {L₀ L : Link3 k} {i : Fin k} {s₀ r d c₀ η ν₀ ν₁ κ : ℝ}
    (hB : IsWindowBase L₀ i s₀ r d c₀ η) (h : IsWindowModif L₀ L i s₀ r ν₀ ν₁ κ c₀ η)
    (hκ : κ < d) : IsWindowBase L i s₀ r (d - κ) c₀ η where
  base := hB.base.of_modif h.modif hκ
  sep_other := by
    intro s hs j hj t
    have h1 := hB.sep_other s hs j hj t
    have h2 : dist (L i s) (L₀ i s) < κ := h.modif.close s
    have h3 : dist (L₀ i s) (L₀ j t) ≤ dist (L₀ i s) (L i s) + dist (L i s) (L₀ j t) :=
      dist_triangle _ _ _
    rw [dist_comm (L₀ i s) (L i s)] at h3
    rw [h.eq_other j hj t]
    linarith
  level_other := by
    intro j hj t ht
    rw [h.height_eq_other hj] at ht ⊢
    exact hB.level_other j hj t ht

/-- A modification of a modification of a link inside a window is a modification of the link;
the distances add. -/
theorem IsWindowModif.trans {L₀ L L' : Link3 k} {i : Fin k} {s₀ r ν₀ ν₁ κ κ' c₀ η : ℝ}
    (h : IsWindowModif L₀ L i s₀ r ν₀ ν₁ κ c₀ η) (h' : IsWindowModif L L' i s₀ r ν₀ ν₁ κ' c₀ η) :
    IsWindowModif L₀ L' i s₀ r ν₀ ν₁ (κ' + κ) c₀ η where
  modif := h.modif.trans h'.modif
  eq_other j hj s := (h'.eq_other j hj s).trans (h.eq_other j hj s)

/-! ### The matching step -/

/-- **Matching.**  Two Morse links that are modifications of one link inside a window of its
component `i`, near enough to it, and whose heights on that component have the same zigzag
pattern on the window, are the two ends of one step, if the first has pairwise different
critical values. -/
theorem morseStep_of_same_pattern {L₀ L₁ L₂ : Link3 k} {i : Fin k}
    {s₀ r d c₀ η ν₀ ν₁ β x₁ x₂ κ₁ κ₂ : ℝ}
    (hB : IsWindowBase L₀ i s₀ r d c₀ η) (h₁ : IsWindowModif L₀ L₁ i s₀ r ν₀ ν₁ κ₁ c₀ η)
    (h₂ : IsWindowModif L₀ L₂ i s₀ r ν₀ ν₁ κ₂ c₀ η) (hκ : 2 * κ₁ + κ₂ ≤ d) (hM₁ : L₁.IsMorse)
    (hM₂ : L₂.IsMorse) (hS₁ : HasDistinctCriticalValues L₁)
    (hp₁ : Invariance.HasZigzagPattern (L₁.component i) s₀ r β x₁ x₂)
    (hp₂ : Invariance.HasZigzagPattern (L₂.component i) s₀ r β x₁ x₂) : MorseStep L₁ L₂ := by
  have hr := hB.base.r_pos
  have hr1 := hB.base.r_lt
  have hpi := Real.two_le_pi
  have hin : ∀ s ∈ Icc (s₀ - r) (s₀ + r), |s - s₀| ≤ r :=
    fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hin' : ∀ s ∈ Icc (s₀ - 3 * r / 4) (s₀ + 3 * r / 4), |s - s₀| ≤ 3 * r / 4 :=
    fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc₁ : ∀ s, dist (L₁ i s) (L₀ i s) < κ₁ := h₁.modif.close
  have hc₂ : ∀ s, dist (L₂ i s) (L₀ i s) < κ₂ := h₂.modif.close
  refine morseStep_of_eq_off_window (A := s₀ - r) (A' := s₀ - 3 * r / 4)
    (B' := s₀ + 3 * r / 4) (B := s₀ + r) (by linarith) (by linarith) (by linarith)
    (by linarith) hM₁ hM₂ hS₁ ?_
    (fun j hj s => (h₂.eq_other j hj s).trans (h₁.eq_other j hj s).symm) (ν₀ := ν₀) (ν₁ := ν₁)
    (fun s hs => h₁.modif.graph s (hin s hs))
    (fun s hs => h₂.modif.graph s (hin s hs)) (d := d - κ₁) ?_ ?_ ?_
    (fun s hs => hp₁.sign_deriv_eq hp₂ hs.1 hs.2) (c₀ := c₀) (η := η)
    (fun s hs => h₁.modif.level s (hin s hs)) (fun s hs => h₂.modif.level s (hin s hs)) ?_ ?_ ?_
  · intro s hs
    have hn : ∀ n : ℤ, 3 * r / 4 ≤ |s + n * (2 * Real.pi) - s₀| :=
      fun n => (Invariance.lt_abs_sub_of_notMem_Icc (hs n)).le
    exact (h₂.modif.eq_out s hn).trans (h₁.modif.eq_out s hn).symm
  · intro s hs t ht
    have htn : ∀ n : ℤ, r ≤ |t + n * (2 * Real.pi) - s₀| :=
      fun n => Invariance.le_abs_sub_of_notMem_Ioo (ht n)
    have e1 : L₁ i t = L₀ i t := h₁.modif.eq_out t fun n => le_trans (by linarith) (htn n)
    have e2 : d ≤ dist (L₀ i s) (L₀ i t) := hB.base.sep s (hin' s hs) t htn
    have e3 := hc₁ s
    have e4 : dist (L₀ i s) (L₀ i t) ≤ dist (L₀ i s) (L₁ i s) + dist (L₁ i s) (L₀ i t) :=
      dist_triangle _ _ _
    rw [dist_comm (L₀ i s) (L₁ i s)] at e4
    rw [e1]
    linarith
  · intro s hs j hj t
    have e2 := hB.sep_other s (hin' s hs) j hj t
    have e3 := hc₁ s
    have e4 : dist (L₀ i s) (L₀ j t) ≤ dist (L₀ i s) (L₁ i s) + dist (L₁ i s) (L₀ j t) :=
      dist_triangle _ _ _
    rw [dist_comm (L₀ i s) (L₁ i s)] at e4
    rw [h₁.eq_other j hj t]
    linarith
  · intro s _
    have e1 := hc₂ s
    have e2 := hc₁ s
    have e3 : dist (L₂ i s) (L₁ i s) ≤ dist (L₂ i s) (L₀ i s) + dist (L₀ i s) (L₁ i s) :=
      dist_triangle _ _ _
    rw [dist_comm (L₀ i s) (L₁ i s)] at e3
    linarith
  · intro s hs h0
    have hn : ∀ n : ℤ, r < |s + n * (2 * Real.pi) - s₀| :=
      fun n => Invariance.lt_abs_sub_of_notMem_Icc (hs n)
    obtain ⟨e1, e2⟩ := h₁.modif.height_eq_of_out hr (t := s) fun n => (hn n).le
    have e1' : L₁.height i s = L₀.height i s := e1
    have e2' : deriv (L₁.height i) s = deriv (L₀.height i) s := e2
    rw [e1']
    exact hB.base.level s hn (e2' ▸ h0)
  · intro j hj t ht
    rw [h₁.height_eq_other hj] at ht ⊢
    exact hB.level_other j hj t ht
  · intro x hx x' hx' hlt h0 h0'
    have a : 0 < β * (L₁.height i x₁ - L₁.height i x₂) := hp₁.mul_sub_pos
    have b : 0 < β * (L₂.height i x₁ - L₂.height i x₂) := hp₂.mul_sub_pos
    rcases hp₁.eq_or_eq hx.1 hx.2 h0 with e1 | e1 <;>
      rcases hp₁.eq_or_eq hx'.1 hx'.2 h0' with e2 | e2
    · rw [e1, e2] at hlt
      exact absurd hlt (lt_irrefl _)
    · rw [e1, e2]
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos a with ⟨hβ, ha⟩ | ⟨hβ, ha⟩ <;>
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos b with ⟨hβ', hb⟩ | ⟨hβ', hb⟩
      · exact mul_pos ha hb
      · exact absurd hβ (not_lt.2 hβ'.le)
      · exact absurd hβ' (not_lt.2 hβ.le)
      · exact mul_pos_of_neg_of_neg ha hb
    · rw [e1, e2] at hlt
      exact absurd hlt (not_lt.2 hp₁.2.1.le)
    · rw [e1, e2] at hlt
      exact absurd hlt (lt_irrefl _)

end LinkInvariance

end Kontsevich

end
