/-
Diffeotopies of a surface which move graphs in bands.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.BandTranslate
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Pushing graphs

In disjoint bands on a surface the graph of a small function is pushed to that of another one by a
diffeotopy along the fibres. It rests off the middles of the bands and over the angles where the two
functions agree.

## Main results

* `exists_graphPush`: the diffeotopy.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.SmallTranslate
open scoped Manifold ContDiff Real

namespace FurtherProofs.KuperbergFramed

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*}
  [Finite n] {G : n → ℝ × ℝ → S} {K : Set S}

/-- **Pushing graphs.** For small functions `h` there is a diffeotopy which takes the graph of `g`
to that of `g + h`, point by point, and rests on an open set which contains the points off the
middles of the bands and those over the angles near which `h` vanishes. -/
theorem exists_graphPush (hG : IsBandFamily K G) :
    ∃ δ > 0, ∀ g h : ℝ → ℝ, (∀ u, |g u| ≤ 1 / 4) → ContDiff ℝ ∞ h → Periodic h (2 * π) →
      (∀ u, |h u| < δ) → ∃ F : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => F p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => (F p.1).symm p.2) ∧
        (∀ x, F 0 x = x) ∧ (∀ i u, F 1 (G i (u, g u)) = G i (u, g u + h u)) ∧
        ∃ O : Set S, IsOpen O ∧ (∀ t, ∀ x ∈ O, F t x = x) ∧
          (⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)))ᶜ ⊆ O ∧
          ∀ i u y, |y| < 1 → (∀ᶠ u' in 𝓝 u, h u' = 0) → G i (u, y) ∈ O := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχ0 : ∀ t : ℝ, 1 / 2 ≤ |t| → χ t = 0 := fun t ht =>
    χ.zero_of_le_dist (x := t) (by simpa [Real.dist_eq, χ] using ht)
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv (Ψ := fun p => χ p.2) (χ.contDiff.comp contDiff_snd)
    (fun _ _ => rfl) (r := 1 / 2) fun s t ht => hχ0 t ht.le
  refine ⟨(B + 1)⁻¹, by positivity, fun g h hg hh hp hδ => ?_⟩
  set f : ℝ → ℝ × ℝ → ℝ := fun τ p => p.2 + Real.smoothTransition τ * (χ p.2 * h p.1) with hf
  have hfd : ContDiff ℝ ∞ (uncurry f) :=
    (contDiff_snd.comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((χ.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul
        (hh.comp (contDiff_fst.comp contDiff_snd))))
  have hpush : ∀ τ, IsPush (1 / 2) (f τ) := fun τ => by
    refine ⟨by norm_num, contDiff_snd.add (contDiff_const.mul
      ((χ.contDiff.comp contDiff_snd).mul (hh.comp contDiff_fst))), fun s t => by simp [hf, hp s],
      fun s t ht => by simp [hf, hχ0 t ht], fun s t => ?_⟩
    have hχd : HasDerivAt χ (deriv χ t) t :=
      ((show ContDiff ℝ 1 χ from χ.contDiff).differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (fun u => f τ (s, u))
        (1 + Real.smoothTransition τ * (deriv χ t * h s)) t :=
      (hasDerivAt_id' t).add ((hχd.mul_const (h s)).const_mul (Real.smoothTransition τ))
    rw [hd.deriv]
    have h1 : |Real.smoothTransition τ * (deriv χ t * h s)| < 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg τ)]
      have h2 : |deriv χ t| * |h s| ≤ B * (B + 1)⁻¹ :=
        mul_le_mul (hB 0 t) (hδ s).le (abs_nonneg _) hB0
      have h3 : B * (B + 1)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        linarith
      exact (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one τ)).trans_lt
        (h2.trans_lt h3)
    linarith [(abs_lt.1 h1).1]
  obtain ⟨F, hF, hFs, hFs', -⟩ := exists_pushIsotopy hG hfd hpush
  have hFG : ∀ τ i (p : ℝ × ℝ), |p.2| < 1 → F τ (G i p) = G i (p.1, f τ p) := fun τ i p hp1 =>
    (hF τ _).trans (bandPush_apply hG (hpush τ) i hp1)
  have hfix : ∀ τ x, x ∈ (⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)))ᶜ → F τ x = x :=
    fun τ x hx => (hF τ x).trans (bandPush_eq_self hG (hpush τ) fun i p hp1 he =>
      hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, abs_le.1 hp1.le⟩, he⟩))
  refine ⟨F, hFs, hFs', fun x => ?_, fun i u => ?_,
    (⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)))ᶜ ∪
      ⋃ i, G i '' {p | |p.2| < 1 ∧ ∀ᶠ u in 𝓝 p.1, h u = 0},
    (isClosed_middles hG).isOpen_compl.union (isOpen_iUnion fun i => ?_), ?_, subset_union_left,
    fun i u y hy hu => .inr (mem_iUnion.2 ⟨i, (u, y), ⟨hy, hu⟩, rfl⟩)⟩
  · by_cases hx : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x
    · exact (hF 0 x).trans (bandPush_of_notMem hx)
    push Not at hx
    obtain ⟨i, p, hp1, rfl⟩ := hx
    rw [hFG 0 i p hp1]
    simp [hf]
  · have h1 : χ (g u) = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq, χ] using hg u)
    rw [hFG 1 i _ ((hg u).trans_lt (by norm_num))]
    simp [hf, h1]
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have h1 : {p : ℝ × ℝ | |p.2| < 1 ∧ ∀ᶠ u in 𝓝 p.1, h u = 0} ∈ 𝓝 p :=
      (continuous_snd.abs.continuousAt.eventually_lt continuousAt_const hp1).and
        (continuous_fst.continuousAt.eventually hp2.eventually_nhds)
    exact ((hG.isBand i).isLocalDiffeomorphAt p hp1).map_nhds_eq' ▸ image_mem_map h1
  · rintro t x (hx | hx)
    · exact hfix t x hx
    · obtain ⟨i, p, ⟨hp1, hp2⟩, rfl⟩ := mem_iUnion.1 hx
      rw [hFG t i p hp1]
      simp [hf, hp2.self_of_nhds]

end FurtherProofs.KuperbergFramed
