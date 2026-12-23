/-
Counts that obey the surgery triangle and the large surgery law grow with the first homology.
-/
import Canon.Lemmas.FloerTheory.LargeSurgery.AdjacentSlope
import Canon.Lemmas.FloerTheory.SlopeFillings.CoreSlopes
import Canon.Lemmas.FloerTheory.SlopeFillings.Order
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph

/-!
# Counts over integral surgeries on one knot

A count of closed oriented 3-manifolds which is an invariant, is subadditive in surgery triangles
of rational homology spheres and is proportional to the order of the first homology on the large
surgeries of each knot is proportional to it across every integral surgery on a knot between
rational homology spheres: the fillings of the exterior are the slopes of
`FloerTheory.LargeSurgery.rate_eq_of_adj`.

## Main results

* `FloerTheory.SlopeFillings.count_eq_of_knot_surgery`
-/

open scoped Manifold ContDiff
open Manifold3 Filter

noncomputable section

namespace FloerTheory.SlopeFillings

variable (n : BordismB.ClosedOrientedManifold 3 → ℤ)

/-- **Proportional counts.**  Of `htri` only the middle manifold, whose first homology is the
largest, is bounded; `hlarge` is needed for large coefficients of both signs. -/
theorem count_eq_of_knot_surgery
    (hdiffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
      (∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) →
      n M = n N)
    (htri : ∀ (Y N N' : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
      (T : Knot.Tube K) (a : ℤ), IsRationalHomologySphere (𝓡 3) Y.carrier →
      IsRationalHomologySphere (𝓡 3) N.carrier → IsRationalHomologySphere (𝓡 3) N'.carrier →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation →
      firstHomologyOrder N'.carrier = firstHomologyOrder Y.carrier + firstHomologyOrder N.carrier →
      n N' ≤ n Y + n N)
    (hlarge : ∀ (Y : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
      (T : Knot.Tube K), IsRationalHomologySphere (𝓡 3) Y.carrier →
      T.PreservesOrientation Y.orientation →
      ∃ B : ℕ, ∀ a : ℤ, B ≤ a.natAbs → ∀ N : BordismB.ClosedOrientedManifold 3,
        IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
        IsRationalHomologySphere (𝓡 3) N.carrier →
        (firstHomologyOrder Y.carrier : ℤ) * n N = firstHomologyOrder N.carrier * n Y)
    {M N : BordismB.ClosedOrientedManifold 3} (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier) {K : Knot.Link (𝓡 3) M.carrier 1}
    {T : Knot.Tube K} {a : ℤ}
    (hs : IsOrientedDehnSurgery M.orientation T (fun _ => a) (fun _ => 1) N.orientation) :
    (firstHomologyOrder N.carrier : ℤ) * n M = firstHomologyOrder M.carrier * n N := by
  classical
  have hT := hs.2.1
  obtain ⟨d, hd₁, hd⟩ := exists_slopeOrder hM hT
  let Fill : ℤ × ℤ → BordismB.ClosedOrientedManifold 3 → Prop := fun v W =>
    IsOrientedDehnSurgery M.orientation T (fun _ => v.1) (fun _ => v.2) W.orientation
  let adj : ℤ × ℤ → ℤ × ℤ → Prop := fun v g =>
    v.1 * g.2 - v.2 * g.1 = 1 ∨ v.1 * g.2 - v.2 * g.1 = -1
  let m : ℤ × ℤ → ℤ := fun v =>
    if h : ∃ W, Fill v W then n h.choose else 0
  have hm : ∀ {v W}, Fill v W → m v = n W := fun {v W} h => by
    simp only [m, dif_pos (⟨W, h⟩ : ∃ W, Fill v W)]
    exact hdiffeo _ _ ((Exists.choose_spec (⟨W, h⟩ : ∃ W, Fill v W)).exists_diffeomorph h)
  have hneg : ∀ {v W}, Fill (-v) W → Fill v W := fun {v W} h =>
    (isOrientedDehnSurgery_neg_iff v.1 v.2).1 h
  have hex : ∀ {v g}, adj v g → ∃ W, Fill v W := fun {v g} h =>
    exists_closed_isOrientedDehnSurgery M T hT (p := fun _ => v.1) (q := fun _ => v.2) fun _ => by
      rcases h with h | h
      · exact ⟨g.2, -g.1, by linear_combination h⟩
      · exact ⟨-g.2, g.1, by linear_combination -h⟩
  have hord : ∀ {v W}, Fill v W → 0 < d v →
      IsRationalHomologySphere (𝓡 3) W.carrier ∧ (firstHomologyOrder W.carrier : ℤ) = d v :=
    fun {v W} h h0 => by
      obtain ⟨h₁, h₂⟩ := hd v.1 v.2 W h
      exact ⟨h₂ h0.ne', by rw [h₁, Int.natAbs_of_nonneg h0.le]⟩
  have hsymm : ∀ v g, adj v g → adj g v := fun v g h => by
    rcases h with h | h
    · exact Or.inr (by linear_combination -h)
    · exact Or.inl (by linear_combination -h)
  have hadd : ∀ v g, adj v g → adj v (v + g) := fun v g h => by
    rcases h with h | h
    · exact Or.inl (by simp only [Prod.fst_add, Prod.snd_add]; linear_combination h)
    · exact Or.inr (by simp only [Prod.fst_add, Prod.snd_add]; linear_combination h)
  have hsub : ∀ v g, adj v g → adj v (g - v) := fun v g h => by
    rcases h with h | h
    · exact Or.inl (by simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination h)
    · exact Or.inr (by simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination h)
  have tri : ∀ v w, v.1 * w.2 - v.2 * w.1 = 1 → 0 < d v → 0 < d w → m (v + w) ≤ m v + m w := by
    intro v w h hv hw
    obtain ⟨V, hV⟩ := hex (Or.inl h : adj v w)
    obtain ⟨W, hW⟩ := hex (hsymm v w (Or.inl h))
    obtain ⟨X, hX⟩ := hex (hsymm v (v + w) (hadd v w (Or.inl h)))
    have hvw : 0 < d (v + w) := by rw [map_add]; exact add_pos hv hw
    obtain ⟨K', U, c, -, hc⟩ := exists_coreTube_adjacent hV h
    have h₀ : IsOrientedDehnSurgery V.orientation U (fun _ => c + 0) (fun _ => 1) W.orientation :=
      (hc 0 W.orientation).2 (by simpa using hW)
    rw [hm hV, hm hW, hm hX]
    refine htri V W X K' U c (hord hV hv).1 (hord hW hw).1 (hord hX hvw).1 (by simpa using h₀)
      ((hc 1 X.orientation).2 (by simpa [Fill, add_comm] using hX)) ?_
    exact_mod_cast (show (firstHomologyOrder X.carrier : ℤ) =
      firstHomologyOrder V.carrier + firstHomologyOrder W.carrier by
        rw [(hord hV hv).2, (hord hW hw).2, (hord hX hvw).2, map_add])
  have htri' : ∀ v w, adj v w → 0 < d v → 0 < d w → m (v + w) ≤ m v + m w := by
    intro v w h hv hw
    rcases h with h | h
    · exact tri v w h hv hw
    · rw [add_comm v w, add_comm (m v)]
      exact tri w v (by linear_combination -h) hw hv
  have hlarge' : ∀ v g, adj v g → 0 < d v →
      ∀ᶠ k : ℕ in atTop, d v * m (k • v + g) = d (k • v + g) * m v := by
    intro v g h hv
    obtain ⟨V, hV⟩ := hex h
    obtain ⟨g', hg', hgg⟩ : ∃ g', v.1 * g'.2 - v.2 * g'.1 = 1 ∧ (g' = g ∨ g' = -g) := by
      rcases h with h | h
      · exact ⟨g, h, Or.inl rfl⟩
      · exact ⟨-g, by simp only [Prod.fst_neg, Prod.snd_neg]; linear_combination -h, Or.inr rfl⟩
    obtain ⟨K', U, c, hU, hc⟩ := exists_coreTube_adjacent hV hg'
    obtain ⟨B, hB⟩ := hlarge V K' U (hord hV hv).1 hU
    filter_upwards [eventually_gt_atTop (B + c.natAbs + (d g).natAbs)] with k hk
    have hadj : adj v (k • v + g) := by
      clear hk
      induction k with
      | zero => simpa using h
      | succ j ih => rw [succ_nsmul', add_assoc]; exact hadd _ _ ih
    obtain ⟨W, hW⟩ := hex (hsymm _ _ hadj)
    have hpos : 0 < d (k • v + g) := by
      have hle : (k : ℤ) ≤ k * d v := le_mul_of_one_le_right (by positivity) hv
      have : -((d g).natAbs : ℤ) ≤ d g := by omega
      rw [map_add, map_nsmul, nsmul_eq_mul]
      omega
    obtain ⟨b, hb, hWb⟩ : ∃ b : ℤ, B ≤ b.natAbs ∧
        IsOrientedDehnSurgery V.orientation U (fun _ => b) (fun _ => 1) W.orientation := by
      rcases hgg with rfl | rfl
      · exact ⟨c + k, by omega, (hc k W.orientation).2 (by simpa [Fill] using hW)⟩
      · refine ⟨c + -k, by omega, (hc (-k) W.orientation).2 ?_⟩
        have := (isOrientedDehnSurgery_neg_iff _ _).2 hW
        simpa [add_comm] using this
    have := hB b hb W hWb (hord hW hpos).1
    rwa [(hord hV hv).2, (hord hW hpos).2, ← hm hV, ← hm hW] at this
  have hMfill : Fill (1, 0) M := isOrientedDehnSurgery_one_zero M.orientation T hT
  have hNfill : Fill (a, 1) N := hs
  obtain ⟨μ, hμ, hμ0, hMμ⟩ : ∃ μ : ℤ × ℤ, (μ = (1, 0) ∨ μ = -(1, 0)) ∧ 0 < d μ ∧ Fill μ M := by
    have h0 : d (1, 0) ≠ 0 := by
      rw [← Int.natAbs_ne_zero, hd₁]
      have := hM.2.2.2.2.2
      exact Nat.card_pos.ne'
    rcases h0.lt_or_gt with h | h
    · exact ⟨_, Or.inr rfl, by rw [map_neg]; linarith, hneg (by rwa [neg_neg])⟩
    · exact ⟨_, Or.inl rfl, h, hMfill⟩
  obtain ⟨g, hg, hg0, hNg⟩ : ∃ g : ℤ × ℤ, (g = (a, 1) ∨ g = -(a, 1)) ∧ 0 < d g ∧ Fill g N := by
    have h0 : d (a, 1) ≠ 0 := by
      rw [← Int.natAbs_ne_zero, ← (hd a 1 N hs).1]
      have := hN.2.2.2.2.2
      exact Nat.card_pos.ne'
    rcases h0.lt_or_gt with h | h
    · exact ⟨_, Or.inr rfl, by rw [map_neg]; linarith, hneg (by rwa [neg_neg])⟩
    · exact ⟨_, Or.inl rfl, h, hNfill⟩
  have hadjμg : adj μ g := by
    rcases hμ with rfl | rfl <;> rcases hg with rfl | rfl <;> simp [adj]
  have := LargeSurgery.rate_eq_of_adj hsymm hadd hsub htri' hlarge' hadjμg hμ0 hg0
  rwa [hm hMμ, hm hNg, ← (hord hMμ hμ0).2, ← (hord hNg hg0).2] at this

end FloerTheory.SlopeFillings

end
