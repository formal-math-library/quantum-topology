/-
Pushing a point along a cocore.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Generic
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CocoreMove
import Canon.Lemmas.Manifold.SupportedMovePoints
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Pushing points along a cocore

A compact set of interior points stays away from the ends of the cocores.  In a closed set that
meets a cocore in finitely many points at most, nothing moves when a point of the cocore is
carried to another along it by an isotopy which keeps all cocores.

## Main results

* `Lasagna.HandleChart.exists_disjoint_cocore_of_compact`: the ends of the cocores.
* `Lasagna.HandleChart.exists_cocoreMove`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} (H : HandleChart o g η T)

omit [T2Space W] in
/-- A compact set of interior points misses the cocores near their ends. -/
theorem exists_disjoint_cocore_of_compact
    (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) {C : Set W} (hC : IsCompact C)
    (hCi : ∀ x ∈ C, (𝓡∂ 4).IsInteriorPoint x) :
    ∃ r < (1 : ℝ), ∀ i (z : ℂ), r < ‖z‖ → ‖z‖ < 1 → H i (0, z) ∉ C := by
  have hr : ∀ i, ∀ᶠ r in 𝓝[<] (1 : ℝ),
      ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → H i (0, z) ∉ C := fun i => by
    set K := ({0} : Set ℂ) ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i C
    have hK : IsCompact K := isCompact_prod_handlePart hg i hC hCi isClosed_singleton (by simp)
    have hK' : IsCompact ((fun q : ℂ × ℂ => ‖q.2‖) '' K) :=
      hK.image (continuous_norm.comp continuous_snd)
    obtain ⟨r₀, hr₀, hle⟩ : ∃ r₀ < (1 : ℝ), ∀ q ∈ K, ‖q.2‖ ≤ r₀ := by
      rcases K.eq_empty_or_nonempty with he | hne
      · exact ⟨0, one_pos, by simp [he]⟩
      · obtain ⟨s, ⟨q, hq, rfl⟩, hmax⟩ := hK'.exists_isGreatest (hne.image _)
        exact ⟨_, mem_ball_zero_iff.1 hq.1.2, fun p hp => hmax (mem_image_of_mem _ hp)⟩
    filter_upwards [Ioo_mem_nhdsLT hr₀] with r hr z hrz hz hmem
    exact absurd (hle (0, z) ⟨⟨rfl, mem_ball_zero_iff.2 hz⟩,
      ⟨⟨by simp, mem_ball_zero_iff.2 hz⟩, hmem⟩⟩) (not_le.2 (hr.1.trans hrz))
  obtain ⟨r, hr1, hr2⟩ :=
    ((eventually_all.2 hr).and (self_mem_nhdsWithin (s := Iio (1 : ℝ)))).exists
  exact ⟨r, hr2, hr1⟩

/-- **A point pushed along a cocore.**  If a closed set meets the `i`-th cocore only in a finite
set of positions, an isotopy which keeps all cocores and is the identity near the closed set
carries any other point of the cocore to any other. -/
theorem exists_cocoreMove (i : Fin m) {B : Set W} (hB : IsClosed B) {S : Set ℂ} (hS : S.Finite)
    (hBS : ∀ z : ℂ, ‖z‖ < 1 → H i (0, z) ∈ B → z ∈ S) {z₀ z₁ : ℂ} (hz₀ : ‖z₀‖ < 1)
    (hz₁ : ‖z₁‖ < 1) (hz₀S : z₀ ∉ S) (hz₁S : z₁ ∉ S) :
    ∃ ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun p : ℝ × W => ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) ∧
      (∀ u, H.KeepsCocores (ψ u)) ∧ (∀ u, ∀ x ∈ B, ψ u =ᶠ[𝓝 x] id) ∧
      ψ 1 (H i (0, z₀)) = H i (0, z₁) := by
  -- the family of the disc
  have hconn : IsPreconnected (ball (0 : ℂ) 1 \ S) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; norm_num))
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hS
  obtain ⟨Z, hZ, hZ1⟩ := Manifold.exists_isSupportedFamily_apply_eq
    (isOpen_ball.sdiff hS.isClosed) hconn (x := z₀) (y := z₁) ⟨mem_ball_zero_iff.2 hz₀, hz₀S⟩
    ⟨mem_ball_zero_iff.2 hz₁, hz₁S⟩
  obtain ⟨Z', hZ', hinv⟩ := hZ.exists_inverse
  obtain ⟨C, hC, hCU, hCid⟩ := hZ.2.2.2
  -- a tube about its support off the closed set
  have hO : IsOpen (handleDomain ∩ H i ⁻¹' Bᶜ) :=
    (H.contMDiffOn_apply i).continuousOn.isOpen_inter_preimage isOpen_domain hB.isOpen_compl
  obtain ⟨u, w, hu, -, h0u, hCw, huw⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℂ)))
    hC hO fun q hq => by
      obtain ⟨h0, hz⟩ := hq
      have hz1 := mem_ball_zero_iff.1 (hCU hz).1
      obtain ⟨w, z⟩ := q
      obtain rfl : w = 0 := h0
      exact ⟨⟨by simp, mem_ball_zero_iff.2 hz1⟩, fun h => (hCU hz).2 (hBS z hz1 h)⟩
  obtain ⟨χ, hχ, -, hχ1, D, hD, hDu, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near (isCompact_singleton (x := (0 : ℂ))) hu h0u
  let Θ : ℝ → ℂ × ℂ → ℂ × ℂ := fun t q => (q.1, Z (t * χ q.1) q.2)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ => (p.1 * χ p.2.1, p.2.2) :=
    (contDiff_fst.mul (hχ.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hout : ∀ t, ∀ q ∉ D ×ˢ C, Θ t q = q := fun t q hq => by
    refine Prod.ext rfl ?_
    show Z _ q.2 = q.2
    by_cases hqD : q.1 ∈ D
    · exact hCid _ _ fun h => hq ⟨hqD, h⟩
    · rw [hχ0 _ hqD, mul_zero]; exact hZ.2.1 _
  have hΘ : Manifold.IsSupportedFamily (u ×ˢ w) Θ := by
    refine ⟨(contDiff_fst.comp contDiff_snd).prodMk (hZ.1.comp hs),
      fun q => Prod.ext rfl (by show Z _ q.2 = q.2; rw [zero_mul]; exact hZ.2.1 _),
      ⟨fun t q => (q.1, Z' (t * χ q.1) q.2),
        (contDiff_fst.comp contDiff_snd).prodMk (hZ'.1.comp hs), fun t q => ?_⟩,
      D ×ˢ C, hD.prod hC, prod_mono hDu hCw, hout⟩
    exact ⟨Prod.ext rfl (hinv _ q.2).1, Prod.ext rfl (hinv _ q.2).2⟩
  have hsub : u ×ˢ w ⊆ handleDomain := huw.trans inter_subset_left
  obtain ⟨ψ, hψ, hψ0, hψb, ⟨C', hC', hC'O, -, hψout⟩, happ, -⟩ :=
    exists_isotopy_implant isOpen_domain (H.isLocalDiffeomorphAt' i) (H.injOn_apply i) hsub hΘ
  have hψfix : ∀ t, ∀ x ∉ H i '' handleDomain, ψ t x = x := fun t x hx =>
    hψout t x fun h => hx (image_mono (hC'O.trans hsub) h)
  have hmaps : ∀ t, MapsTo (Θ t) handleDomain handleDomain := fun t => (hΘ.mono hsub).mapsTo t
  refine ⟨ψ, hψ, hψ0, hψb, fun t => keepsCocores_of_chart (hψfix t) (happ t) fun y hy l => ?_,
    fun t x hx => ?_, ?_⟩
  · -- the first coordinate is kept
    have hcoc : ∀ q ∈ handleDomain, (∃ z : ℂ, ‖z‖ < 1 ∧ H i q = H l (0, z)) ↔ l = i ∧ q.1 = 0 := by
      intro q hq
      refine ⟨fun ⟨z, hz, e⟩ => ?_, fun ⟨hl, hq0⟩ => ⟨q.2, mem_ball_zero_iff.1 hq.2, ?_⟩⟩
      · obtain ⟨rfl, e'⟩ := H.injective' i l q hq (0, z) ⟨by simp, mem_ball_zero_iff.2 hz⟩ e
        exact ⟨rfl, congrArg Prod.fst e'⟩
      · subst hl
        rw [← hq0]
    rw [hcoc _ (hmaps t hy), hcoc _ hy]
  · have hcl : IsClosed (H i '' C') := (hC'.image_of_continuousOn
      ((H.contMDiffOn_apply i).continuousOn.mono (hC'O.trans hsub))).isClosed
    have hxC : x ∉ H i '' C' := fun ⟨q, hq, e⟩ => (huw (hC'O hq)).2 (e.symm ▸ hx)
    filter_upwards [hcl.isOpen_compl.mem_nhds hxC] with y hy using hψout t y hy
  · rw [happ 1 (0, z₀) ⟨by simp, mem_ball_zero_iff.2 hz₀⟩]
    show H i (0, Z (1 * χ 0) z₀) = _
    rw [hχ1.self_of_nhdsSet _ rfl, one_mul, hZ1]

end Lasagna.HandleChart

end
