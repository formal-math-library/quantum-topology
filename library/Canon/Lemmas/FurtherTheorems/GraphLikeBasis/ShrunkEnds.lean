/-
Diffeomorphisms which shrink intervals in the boundary of a manifold.
-/
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherNotions.PointAction.ArcFlow

/-!
# Shrinking intervals in the boundary

Finitely many disjoint embedded intervals of a closed part `N` of the boundary of a manifold `W`
are shrunk to their centres by a flow of `N` (`FurtherNotions.PointAction.exists_shrinkFlow`).  Over a
collar of `N` the flow extends to `W`: at greater height it runs for a shorter time.  So a
diffeomorphism of `W` carries the intervals into given neighbourhoods of their centres.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_diffeomorph_shrink`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

/-- **Shrinking intervals in the boundary.**  Let `c` be a collar of the closed manifold `N` in the
manifold `W`.  A diffeomorphism of `W`, which preserves every orientation, carries finitely many
disjoint embedded intervals of `N` into given neighbourhoods of their centres. -/
theorem exists_diffeomorph_shrink {c : EuclideanHalfSpace 1 × N → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hci : Injective c) {k : ℕ}
    {η : Fin k → ℝ → N} (hη : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (η i) (Icc (-1) 1))
    (hηd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) J (η i) (Icc (-1) 1) t ≠ 0)
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t')
    {U : Fin k → Set W} (hU : ∀ i, U i ∈ 𝓝 (c (halfLineMk 0, η i 0))) :
    ∃ D : W ≃ₘ⟮I, I⟯ W, (∀ o : Manifold.Orientation I W, o.Preserves o D) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, D (c (halfLineMk 0, η i t)) ∈ U i := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨Diffeomorph.refl _ _ _, fun o => o.preserves_diffeomorph_refl,
      fun i t _ => hN.elim (η i t)⟩
  obtain ⟨Θ, hΘ, h0, hadd, -, harc⟩ := FurtherNotions.PointAction.exists_shrinkFlow hη hηd hηi
  -- the time after which the intervals are short
  have hlim : ∀ i, ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (-1 : ℝ) 1,
      c (halfLineMk 0, η i (Real.exp (-s) * t)) ∈ U i := by
    intro i
    have hcont : ContinuousAt (fun t => c (halfLineMk 0, η i t)) 0 :=
      hc.contMDiff.continuous.continuousAt.comp (continuousAt_const.prodMk
        ((hη i).continuousOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (hU i))
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hδ] with s hs t ht
    refine hball ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.2 ht)).trans_lt hs
  obtain ⟨T, hT, hT0⟩ := ((eventually_all.2 hlim).and (eventually_ge_atTop 0)).exists
  -- the flow is slower at greater height
  let τ : ℝ → EuclideanHalfSpace 1 × N → ℝ := fun r z =>
    r * (1 - Real.smoothTransition (halfLineCoord z.1))
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × EuclideanHalfSpace 1 × N => τ p.1 p.2 :=
    contMDiff_fst.mul (contMDiff_const.sub (Real.smoothTransition.contDiff.contMDiff.comp
      (contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd))))
  let k : ℝ → ℝ → EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N := fun ε r z =>
    (z.1, Θ (ε * τ r z) z.2)
  have hk : ∀ ε, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod J) ∞
      fun p : ℝ × EuclideanHalfSpace 1 × N => k ε p.1 p.2 := fun ε =>
    (contMDiff_fst.comp contMDiff_snd).prodMk (hΘ.comp
      ((contMDiff_const.mul hτ).prodMk (contMDiff_snd.comp contMDiff_snd)))
  have hkl : ∀ ε ε' : ℝ, ε + ε' = 0 → ∀ r z, k ε r (k ε' r z) = z := by
    intro ε ε' he r z
    change (z.1, Θ (ε * τ r z) (Θ (ε' * τ r z) z.2)) = z
    rw [← hadd, ← add_mul, he, zero_mul, h0]
  obtain ⟨Ξ, hΞ, hΞ0, hΞc, -⟩ := exists_diffeomorph_family_implant (I := I) hci hc
    (C := (halfLineMk '' Icc 0 1) ×ˢ univ)
    ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ)
    (hk 1) (hk (-1)) (hkl 1 (-1) (by norm_num)) (hkl (-1) 1 (by norm_num))
    (fun z => by simp [k, τ, h0]) fun r z hz => by
      have h2 : 1 ≤ halfLineCoord z.1 := by
        by_contra h2
        exact hz ⟨⟨_, ⟨halfLineCoord_nonneg z.1, (not_le.1 h2).le⟩, halfLineMk_coord z.1⟩,
          mem_univ _⟩
      simp [k, τ, h0, Real.smoothTransition.one_of_one_le h2]
  refine ⟨Ξ T, fun o => o.preserves_of_diffeomorph_family Ξ hΞ (Diffeomorph.ext hΞ0) T,
    fun i t ht => ?_⟩
  rw [hΞc]
  have h3 : k 1 T (halfLineMk 0, η i t) = (halfLineMk 0, η i (Real.exp (-T) * t)) := by
    simp [k, τ, harc i T hT0 t ht]
  rw [h3]
  exact hT i t ht

end FurtherTheorems.GraphLikeBasis
