/-
Normal charts of the arcs of a straight knot.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.ArcNormalChart.HalfDisc
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.NormalChartExists

/-!
# Normal charts of arcs

An arc of a knot in a collared side, straight at its two ends, has a normal chart over any
parametrised plane to whose shadow it is homotopic in the side off the knot.  In particular the
arc cut off by an embedded disc between the surface and the knot has one.

## Main results

* `FloerAnalysis.MOV.exists_arcNormalChart_of_homotopy`.
* `FloerAnalysis.MOV.exists_arcNormalChart`.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis.MOV
open Canon

variable {M : ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S] [CompactSpace S]
  [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {A : Set M.carrier} {u : S × ℝ → M.carrier}

omit [T2Space S] in
/-- An arc of a straight knot has a normal chart over a parametrised plane to whose shadow it is
homotopic in the side, rel its ends and off the knot, inside any open set about the homotopy. -/
theorem exists_arcNormalChart_of_homotopy (hu : Bridge.IsSideBicollar A u)
    (L : Knot.Link (𝓡 3) M.carrier 1) {θ θ' : ℝ} (hne : θ ≠ θ')
    (hper : |θ' - θ| < 2 * Real.pi) {σ : EuclideanSpace ℝ (Fin 2) → S}
    (hσ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ) (hσi : Injective σ)
    (h0 : L 0 θ = u (σ !₂[-1, 0], 0)) (h1 : L 0 θ' = u (σ !₂[1, 0], 0))
    (hI : ∀ s ∈ Ioo (0 : ℝ) 1, L 0 ((1 - s) * θ + s * θ') ∈ interior A)
    (hs0 : IsStraightAt u (range (L 0)) (σ !₂[-1, 0]))
    (hs1 : IsStraightAt u (range (L 0)) (σ !₂[1, 0])) {G : ℝ × ℝ → M.carrier}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1))
    (hGs : ∀ s ∈ Icc (0 : ℝ) 1,
      G (s, 0) = u (σ !₂[2 * s - 1, 0], 0) ∧ G (s, 1) = L 0 ((1 - s) * θ + s * θ'))
    (hGt : ∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = L 0 θ ∧ G (1, t) = L 0 θ')
    (hGA : MapsTo G (Icc 0 1 ×ˢ Icc 0 1) A)
    (hGK : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, G (s, t) ∉ range (L 0)) {U : Set M.carrier}
    (hU : IsOpen U) (hGU : MapsTo G (Icc 0 1 ×ˢ Icc 0 1) U) :
    ∃ η ψ, FloerAnalysis.MOV.IsNormalChart u A σ η (L 0 '' uIcc θ θ') ψ ∧ range ψ ⊆ U := by
  have hd : θ' - θ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hI' : ∀ x ∈ Ioo (min θ θ') (max θ θ'), L 0 x ∈ interior A := fun x hx => by
    have h : (x - θ) / (θ' - θ) ∈ Ioo (0 : ℝ) 1 := by
      rcases hne.lt_or_gt with h | h
      · rw [min_eq_left h.le, max_eq_right h.le] at hx
        exact ⟨div_pos (by linarith [hx.1]) (by linarith),
          (div_lt_one (by linarith)).2 (by linarith [hx.2])⟩
      · rw [min_eq_right h.le, max_eq_left h.le] at hx
        exact ⟨div_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith),
          (div_lt_one_of_neg (by linarith)).2 (by linarith [hx.1])⟩
    convert hI _ h using 2
    field_simp
    ring
  obtain ⟨ψ, η, hη, hψ, hψ0, hψ1, hψI, hψo, hαs, hαinj, hαd, hψe, hαI⟩ :=
    exists_arcCurve hu hne hper h0 h1 hs0 hs1 hI'
  set w : ℝ → ℝ := fun s => (ψ s - θ) / (θ' - θ) with hw
  have hww : ∀ s, (1 - w s) * θ + w s * θ' = ψ s := fun s => by simp only [hw]; field_simp; ring
  have hwmem : ∀ s ∈ Icc (-1 : ℝ) 1,
      w s ∈ Icc (0 : ℝ) 1 ∧ (s ∈ Ioo (-1 : ℝ) 1 → w s ∈ Ioo (0 : ℝ) 1) := fun s hs => by
    have h : ψ s ∈ uIcc θ θ' := hψI ▸ mem_image_of_mem ψ hs
    rcases hne.lt_or_gt with hl | hl
    · rw [uIcc_of_le hl.le] at h
      refine ⟨⟨div_nonneg (by linarith [h.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [h.2])⟩, fun h' => ?_⟩
      have := hψo h'
      rw [min_eq_left hl.le, max_eq_right hl.le] at this
      exact ⟨div_pos (by linarith [this.1]) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith [this.2])⟩
    · rw [uIcc_of_ge hl.le] at h
      refine ⟨⟨div_nonneg_of_nonpos (by linarith [h.2]) (by linarith),
        (div_le_one_of_neg (by linarith)).2 (by linarith [h.1])⟩, fun h' => ?_⟩
      have := hψo h'
      rw [min_eq_right hl.le, max_eq_left hl.le] at this
      exact ⟨div_pos_of_neg_of_neg (by linarith [this.2]) (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith [this.1])⟩
  set ξ : ℝ × ℝ → ℝ × ℝ := fun q => ((1 - q.2) * w q.1 + q.2 * ((q.1 + 1) / 2), 1 - q.2)
  have hξ : MapsTo ξ (Icc (-1) 1 ×ˢ Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun q hq =>
    ⟨convex_Icc (0 : ℝ) 1 (hwmem _ hq.1).1 (show (q.1 + 1) / 2 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩) (by linarith [hq.2.2]) hq.2.1 (by ring),
      by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hw0 : w (-1) = 0 ∧ w 1 = 1 := by simp [hw, hψ0, hψ1, div_self hd]
  obtain ⟨η', ψ', hN, hr⟩ := exists_normalChart (Manifold.Orientation.ofOther M.orientation) hu hσ
    hσi hη hαs hαinj
    (fun t _ => hαd t) hψe hαI
    (G := fun q => G (ξ q)) (hG.comp (Continuous.continuousOn (by fun_prop)) hξ)
    (fun s hs => ⟨by
      show G ((1 - 0) * w s + 0 * ((s + 1) / 2), 1 - 0) = L 0 (ψ s)
      rw [sub_zero, one_mul, zero_mul, add_zero, (hGs _ (hwmem s hs).1).2, hww], by
      show G ((1 - 1) * w s + 1 * ((s + 1) / 2), 1 - 1) = u (σ !₂[s, 0], 0)
      rw [sub_self, zero_mul, zero_add, one_mul,
        (hGs _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).1]
      ring_nf⟩)
    (fun t ht => ⟨by
      show G (ξ (-1, t)) = L 0 (ψ (-1))
      rw [show ξ (-1, t) = (0, 1 - t) by simp [ξ, hw0.1],
        (hGt _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).1, hψ0], by
      show G (ξ (1, t)) = L 0 (ψ 1)
      rw [show ξ (1, t) = (1, 1 - t) by simp [ξ, hw0.2],
        (hGt _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).2, hψ1]⟩)
    (fun q hq => hGA (hξ hq))
    (fun s hs t ht hm => hGK _ (convex_Ioo (0 : ℝ) 1 ((hwmem s (Ioo_subset_Icc_self hs)).2 hs)
        (show (s + 1) / 2 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (by linarith [ht.2]) ht.1.le (by ring)) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (image_subset_range _ _ (show G (ξ (s, t)) ∈ L 0 '' (ψ '' Icc (-1) 1) by
        rw [image_image]; exact hm)))
    hU (fun q hq => hGU (hξ hq))
  refine ⟨η', ψ', ?_, hr⟩
  rwa [← hψI, image_image]

/-- The arc which an embedded disc between the surface and a straight knot cuts off has a normal
chart over the shadow of a parametrised plane, inside any open set about the disc. -/
theorem exists_arcNormalChart (hu : Bridge.IsSideBicollar A u)
    (L : Knot.Link (𝓡 3) M.carrier 1) {D : closedBall (0 : ℂ) 1 → M.carrier} (hD : IsEmbedding D)
    (hDA : range D ⊆ A) (hDs : ∀ x, D x ∈ frontier A ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hDK : ∀ x, D x ∈ range (L 0) ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0)
    (hst : ∀ p, u (p, 0) ∈ range (L 0) → IsStraightAt u (range (L 0)) p) {U : Set M.carrier}
    (hU : IsOpen U) (hDU : range D ⊆ U) :
    ∃ σ η ψ, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ ∧ Injective σ ∧
      FloerAnalysis.MOV.IsNormalChart u A σ η (D '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤
          0}) ψ ∧ range ψ ⊆ U ∧
        ∀ x : closedBall (0 : ℂ) 1, ((x : ℂ) = -1 → u (σ !₂[-1, 0], 0) = D x) ∧
          ((x : ℂ) = 1 → u (σ !₂[1, 0], 0) = D x) := by
  obtain ⟨σ, η, α, G, hσ, hσi, hη, hα, hαi, hαd, hend, hαI, hG, hG0, hG1, hGm, hGa, him, hcor⟩ :=
    exists_arcHalfDisc hu hD hDA hDs hDK hst hU hDU
  obtain ⟨η', ψ, hN, hr⟩ := exists_normalChart (Manifold.Orientation.ofOther M.orientation) hu hσ
    hσi hη hα hαi
    (fun t _ => hαd t) hend hαI hG hG0 hG1
    (fun q hq => (hGm hq).2) hGa hU (fun q hq => (hGm hq).1)
  exact ⟨σ, η', ψ, hσ, hσi, him ▸ hN, hr, hcor⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
