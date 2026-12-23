/-
Smooth spheres near a set bound balls if those near the fibres of a function on it do.
-/
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Union

/-!
# Sets seen through the fibres of a function

Let a function on a compact set in a closed 3-manifold have fibres near which smooth spheres bound
balls.  By compactness the same holds for thin slabs, and the slabs are put together one after the
other.

## Main results

* `FurtherProofs.NearSpheres.BallsNear.of_fibres`
-/

open Set Metric
open scoped Manifold ContDiff

namespace FurtherProofs.NearSpheres

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- If smooth spheres near every fibre of a function on a compact set bound balls, and loops near
its slabs off the ends bound singular discs near them, spheres near the set bound balls. -/
theorem BallsNear.of_fibres {K : Set N} (hK : IsCompact K) {u : N → ℝ} (hu : Continuous u) {b : ℝ}
    (hu0 : ∀ x ∈ K, 0 ≤ u x) (hub : ∀ x ∈ K, u x ≤ b) (hf : ∀ t, BallsNear (K ∩ u ⁻¹' {t}))
    (hl : ∀ s t, 0 < s → s ≤ t → t < b → LoopsFill (K ∩ u ⁻¹' Icc s t)) : BallsNear K := by
  -- thin slabs
  have hslab : ∀ t, ∃ δ > 0, BallsNear (K ∩ u ⁻¹' ball t δ) := fun t => by
    obtain ⟨U, hU, hKU, hb⟩ := hf t
    obtain ⟨δ, hδ, hδK⟩ := (hK.diff hU).exists_forall_le' (f := fun x => dist (u x) t) (a := 0)
      (hu.dist continuous_const).continuousOn fun x hx => dist_pos.2 fun h => hx.2 (hKU ⟨hx.1, h⟩)
    exact ⟨δ, hδ, U, hU, fun x hx => by_contra fun hxU => (hδK x ⟨hx.1, hxU⟩).not_gt hx.2, hb⟩
  choose δ hδ hδK using hslab
  obtain ⟨ε, hε, hεδ⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := 0) (b := |b|))
    (c := fun t => ball t (δ t)) (fun _ => isOpen_ball)
    fun t _ => mem_iUnion.2 ⟨t, mem_ball_self (hδ t)⟩
  have hthin : ∀ t ∈ Icc 0 |b|, BallsNear (K ∩ u ⁻¹' ball t ε) := fun t ht =>
    let ⟨i, hi⟩ := hεδ t ht
    (hδK i).mono (inter_subset_inter_right _ (preimage_mono hi))
  -- the slabs put together
  have hind : ∀ n : ℕ, BallsNear (K ∩ {x | u x ≤ (n + 1) * (ε / 2)}) := fun n => by
    induction n with
    | zero =>
      refine (hthin 0 ⟨le_rfl, abs_nonneg b⟩).mono fun x hx => ⟨hx.1, ?_⟩
      have h1 := hu0 x hx.1
      have h2 : u x ≤ ((0 : ℕ) + 1) * (ε / 2) := hx.2
      rw [mem_preimage, mem_ball_zero_iff, Real.norm_of_nonneg h1]
      norm_num at h2
      linarith
    | succ n ih =>
      set t₀ := (n + 1) * (ε / 2) with ht₀
      have ht : t₀ + ε / 2 = ((n + 1 : ℕ) + 1) * (ε / 2) := by push_cast; ring
      have hn : 0 ≤ t₀ - ε / 2 := by rw [ht₀]; ring_nf; positivity
      rcases le_or_gt b t₀ with hb | hb
      · exact ih.mono fun x hx => ⟨hx.1, (hub x hx.1).trans hb⟩
      rw [← ht]
      refine of_cut (hK.inter_right (isClosed_le hu continuous_const)) hu (a := t₀ - ε / 2)
        (b := t₀) (by linarith) (ih.mono fun x hx => ⟨hx.1.1, hx.2⟩)
        ((hthin t₀ ⟨by linarith, hb.le.trans (le_abs_self b)⟩).mono fun x hx => ⟨hx.1.1, ?_⟩)
        fun s t hs hst ht => ?_
      · have h1 : u x ≤ t₀ + ε / 2 := hx.1.2
        have h2 : t₀ - ε / 2 ≤ u x := hx.2
        rw [mem_preimage, mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · have hst' : u ⁻¹' Icc s t ⊆ {x | u x ≤ t₀ + ε / 2} := fun x hx =>
          hx.2.trans (by linarith)
        rw [inter_assoc, inter_eq_right.2 hst']
        exact hl s t (by linarith) hst (ht.trans hb)
  obtain ⟨n, hn⟩ := exists_nat_ge (b / (ε / 2))
  rw [div_le_iff₀ (half_pos hε)] at hn
  exact (hind n).mono fun x hx => ⟨hx, show u x ≤ _ by nlinarith [hub x hx]⟩

end FurtherProofs.NearSpheres
