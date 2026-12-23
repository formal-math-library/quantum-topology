/-
The closure of an upward string link as a partially closed braid.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.BraidedOff
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.Closure
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.LoopForm
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.StandardBase
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.Winding
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.WordForm

/-!
# Alexander's theorem for string links

The closure in `A × I` of a string link with upward components and matched ends is, up to annular
isotopy, a closed braid on `m ≥ n` strands seen from a vertical line with the slots `0, …, n - 1`
beyond it: the strands in the slots `≥ n` do not go round the annulus, so the string link is a
partial closure of the braid.

## Main results

* `FloerLinks.GrigsbyNi.Braiding.exists_closedBraid_of_upward`: for a link winding upwards.
* `FloerLinks.GrigsbyNi.Braiding.exists_closedBraid_of_closedStrands`: for closing data.
-/

open Braid Braid.ClosedBraid Knot Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {n : ℕ}

/-- **A link that winds upwards is a closed braid seen from a line.**  An annular link that
passes the half-plane of angle zero counterclockwise only, each component making `d i ≥ 1` turns
and `n` in all, is annularly isotopic to a closed braid seen from the line with the slots
`0, …, n - 1` beyond it, and every component of the braid passes one of these slots. -/
theorem exists_closedBraid_of_upward {l : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hL : L.IsAnnular) {d : Fin l → ℕ} (hd : ∀ i, 0 < d i)
    (hup : ∀ i t, L i t 1 = 0 → 0 < L i t 0 → 0 < deriv (L i) t 1)
    {θ : Fin l → ℝ → ℝ} (hθc : ∀ i, Continuous (θ i))
    (hθd : ∀ i t, θ i (t + 2 * π) = θ i t + d i * (2 * π))
    (hθ : ∀ i t, ∃ r > 0, L i t 0 = r * cos (θ i t) ∧ L i t 1 = r * sin (θ i t))
    (hsum : ∑ i, d i = n) :
    ∃ (m : ℕ) (_ : n ≤ m) (w : List (Fin (m - 1) × Bool)) (f : Fin l → Fin m)
      (C K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      IsClosedBraidFrom w f C ∧
      (∀ i t, K i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t)) ∧ K.IsAnnular ∧
      L.AnnularIsotopic K ∧
      ∀ i, ∃ k : Fin m, (k : ℕ) < n ∧ (strandPerm w).SameCycle (f i) k := by
  obtain ⟨a, ε, L₁, K₁, ha, hε, hang, hoff, hK₁, -, hi₁⟩ := exists_braided_off L hL hup
  obtain ⟨N, π', r, z, f, K₂, hc, hf, hbase, hK₂, -, hi₂⟩ :=
    exists_loop_form L₁ K₁ hang hoff hK₁
  obtain ⟨π'', g, n', hn', r', z', K₃, hc', hg, hbase', hK₃, hi₃⟩ :=
    exists_standard_base hc hbase ha hε.le hf hK₂
  have hK₃a : K₃.IsAnnular := by
    obtain ⟨_, F, -, -, h1, hA⟩ := hi₃
    exact h1 ▸ hA 1
  obtain ⟨w, hw, K₄, hK₄, hK₄a, hi₄⟩ := exists_word_form hn' hc' hbase' hg hK₃ hK₃a
  have hC := isClosedBraidFrom_closedBraid w g hw
  have hiso : L.AnnularIsotopic K₄ := hi₁.symm.trans (hi₂.trans (hi₃.trans hi₄))
  obtain ⟨rfl, hmeet⟩ := slots_eq_and_meet hn' hC hK₄ hiso.symm hd (θ := θ)
    (fun i => ⟨hθc i, hθ i⟩) (fun i => by
      have h := hθd i 0
      rw [zero_add] at h
      linarith) hsum
  exact ⟨N, hn', w, g, _, K₄, hC, hK₄, hK₄a, hiso, hmeet⟩

/-- **The closed strands of closing data are a partially closed braid.**  For every link whose
components are the closed strands of the data through the least slots of their cycles. -/
theorem exists_closedBraid_of_closedStrands (D : ClosingData n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (numCycles D.strandFamily.next)}
    (hL : ∀ a t, L a t = closedStrand D.strandFamily (cycleMin D.strandFamily.next a) t) :
    ∃ (m : ℕ) (_ : n ≤ m) (w : List (Fin (m - 1) × Bool))
      (f : Fin (numCycles D.strandFamily.next) → Fin m)
      (C K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (numCycles D.strandFamily.next)),
      IsClosedBraidFrom w f C ∧
      (∀ i t, K i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t)) ∧ K.IsAnnular ∧
      L.AnnularIsotopic K ∧
      ∀ i, ∃ k : Fin m, (k : ℕ) < n ∧ (strandPerm w).SameCycle (f i) k := by
  obtain ⟨L', d, θ, hL', -, ha, hd, hup, hθc, hθd, hθ, hsum⟩ := exists_upward_closedStrands D
  obtain rfl : L = L' := Link.ext fun a t => (hL a t).trans (hL' a t).symm
  exact exists_closedBraid_of_upward ha hd hup hθc hθd hθ hsum

end FloerLinks.GrigsbyNi.Braiding

end
