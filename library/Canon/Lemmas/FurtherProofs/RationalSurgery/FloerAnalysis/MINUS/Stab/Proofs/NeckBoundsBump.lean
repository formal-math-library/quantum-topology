/-
A bump on a band of a long neck with small Dirichlet integral.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.LogBump
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckGeometry

/-!
# Bumps of the logarithm on the bands of the neck

A bump of the logarithm is one on the circle `‖ζ‖ = t ^ n`, vanishes outside the band
`t ^ (n + 1) < ‖ζ‖ < t ^ (n - 1)` and has Dirichlet integral of the order of `1 / log (1 / t)`.
Read in the coordinate of a long neck it is a function on the model supported in that band.

## Main results

* `FloerAnalysis.Stab.exists_log_bump`: the bump on the plane.
* `FloerAnalysis.Stab.exists_neck_bump`: the bump on the model.
* `FloerAnalysis.Stab.IsShrunkCoordinate.isPreconnected_neckCircle`: the circles are connected.
-/

open MeasureTheory Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

/-- **The bump on the plane.**  There is `C` such that for `0 < t < 1` and `1 ≤ n` a smooth
`g ≥ 0` is one on the circle of radius `t ^ n`, has support in the band between `t ^ (n + 1)` and
`t ^ (n - 1)` and Dirichlet integral at most `C / log (1 / t)`. -/
theorem exists_log_bump : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t < 1 → ∀ n : ℕ, 1 ≤ n →
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ ζ, 0 ≤ g ζ) ∧ (∀ ζ : ℂ, ‖ζ‖ = t ^ n → g ζ = 1) ∧
      (∃ K : Set ℂ, IsCompact K ∧ Function.support g ⊆ K ∧
        K ⊆ {ζ | t ^ (n + 1) < ‖ζ‖ ∧ ‖ζ‖ < t ^ (n - 1)}) ∧
      ∫⁻ ζ, ENNReal.ofReal (sqGrad g ζ) ≤ ENNReal.ofReal (C / -Real.log t) := by
  obtain ⟨C, hC, hann⟩ := exists_annulus_logBump
  refine ⟨2 * C, by positivity, fun t ht ht1 n hn => ?_⟩
  have h1 : t ^ (n + 1) < t ^ n := pow_lt_pow_right_of_lt_one₀ ht ht1 (Nat.lt_succ_self n)
  have h2 : t ^ n < t ^ (n - 1) := pow_lt_pow_right_of_lt_one₀ ht ht1 (by omega)
  have hpos : ∀ m : ℕ, 0 < t ^ m := fun m => pow_pos ht m
  obtain ⟨g, hgs, hg01, hg1, hgK, hgc, hgI⟩ :=
    hann 0 (t ^ (n + 1)) (t ^ n) (t ^ n) (t ^ (n - 1)) (hpos _) h1 le_rfl h2
  refine ⟨g, hgs, fun ζ => (hg01 ζ).1,
    fun ζ hζ => hg1 ζ (by rw [sub_zero, hζ]) (by rw [sub_zero, hζ]),
    ⟨tsupport g, hgc, subset_tsupport g, fun ζ hζ => ?_⟩, hgI.trans_eq ?_⟩
  · have h := hgK hζ
    simp only [mem_ofPred_eq, sub_zero] at h ⊢
    refine ⟨lt_of_lt_of_le ?_ h.1, h.2.trans_lt ?_⟩
    · rw [Real.lt_sqrt (hpos _).le, sq]
      exact mul_lt_mul_of_pos_left h1 (hpos _)
    · rw [Real.sqrt_lt' (hpos _), sq]
      exact mul_lt_mul_of_pos_right h2 (hpos _)
  · have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [Real.log_div (hpos _).ne' (hpos _).ne', Real.log_div (hpos _).ne' (hpos _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, hn', Nat.cast_add, Nat.cast_one,
      show (n : ℝ) * Real.log t - (n + 1) * Real.log t = -Real.log t by ring,
      show ((n : ℝ) - 1) * Real.log t - n * Real.log t = -Real.log t by ring]
    congr 1
    ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l : ℝ} (hc : IsShrunkCoordinate c c₀ l)

/-- The coordinate of the neck on the model is a chart of its atlas. -/
theorem oldMap_symm_trans_mem_maximalAtlas :
    (oldMap c).symm ≫ₕ c₀.coord 0 ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) :=
  trans_mem_maximalAtlas (contMDiffOn_oldMap c).2
    (by simpa using (contMDiffOn_oldMap c).1) (c₀.coord_mem 0)

/-- A band lies in the coordinate of the neck. -/
theorem neckBand_subset_chart (a b : ℝ) :
    neckBand c c₀ a b ⊆ ((oldMap c).symm ≫ₕ c₀.coord 0).source := by
  rintro _ ⟨x, ⟨hx, hx₀, -⟩, rfl⟩
  refine ⟨(oldMap c).map_source hx, ?_⟩
  show (oldMap c).symm (oldMap c x) ∈ (c₀.coord 0).source
  rwa [(oldMap c).left_inv hx]

include hc in
/-- **The circles of the neck are connected.** -/
theorem IsShrunkCoordinate.isPreconnected_neckCircle {ρ : ℝ} (hρ : l / 4 < ρ) (hρ4 : ρ < 4) :
    IsPreconnected (neckCircle c c₀ ρ) := by
  have hst : sphere (0 : ℂ) ρ ⊆ (c₀.coord 0).target := by
    rw [hc.target₀]; exact fun w hw => mem_ball_zero_iff.2 (by rwa [mem_sphere_zero_iff_norm.1 hw])
  have hsrc : ∀ w ∈ sphere (0 : ℂ) ρ, (c₀.coord 0).symm w ∈ (oldMap c).source := fun w hw =>
    hc.mem_oldMap_source fun h => by
      rw [(c₀.coord 0).right_inv (hst hw), mem_sphere_zero_iff_norm.1 hw] at h
      linarith [h.2]
  have heq : neckCircle c c₀ ρ =
      (fun w => oldMap c ((c₀.coord 0).symm w)) '' sphere (0 : ℂ) ρ := by
    ext y
    constructor
    · rintro ⟨x, ⟨-, hx₀, hxρ⟩, rfl⟩
      exact ⟨c₀.coord 0 x, hxρ, by simp only [(c₀.coord 0).left_inv hx₀]⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨_, ⟨hsrc w hw, (c₀.coord 0).map_target (hst hw), ?_⟩, rfl⟩
      rw [mem_preimage, (c₀.coord 0).right_inv (hst hw)]
      exact hw
  rw [heq]
  exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _).image _
    ((oldMap c).continuousOn.comp ((c₀.coord 0).continuousOn_symm.mono hst) hsrc)

/-- **The bump on the model.**  With `C` the constant of `exists_log_bump`, a smooth `ψ ≥ 0` is
one on the circle `‖ζ‖ = t ^ n` of the neck, is supported in the band about it and has in the
coordinate Dirichlet integral at most `C / log (1 / t)`. -/
theorem exists_neck_bump [CompactSpace X] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (c c₀ : BoundaryCoordinates X 1) (l : ℝ), IsShrunkCoordinate c c₀ l →
    ∀ t : ℝ, 0 < t → t < 1 → ∀ n : ℕ, 1 ≤ n → l / 4 < t ^ (n + 1) →
    ∃ ψ : ModelSurface c → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
      tsupport ψ ⊆ neckBand c c₀ (t ^ (n + 1)) (t ^ (n - 1)) ∧
      (∀ p ∈ neckCircle c c₀ (t ^ n), 1 ≤ ψ p) ∧
      ∫⁻ y in ((oldMap c).symm ≫ₕ c₀.coord 0) '' neckBand c c₀ (t ^ (n + 1)) (t ^ (n - 1)),
        ENNReal.ofReal (sqGrad (ψ ∘ ((oldMap c).symm ≫ₕ c₀.coord 0).symm) y) ≤
          ENNReal.ofReal (C / -Real.log t) := by
  obtain ⟨C, hC, hbump⟩ := exists_log_bump
  refine ⟨C, hC, fun c c₀ l hc t ht ht1 n hn hl => ?_⟩
  obtain ⟨g, hgs, hg0, hg1, ⟨K, hK, hgK, hKn⟩, hgI⟩ := hbump t ht ht1 n hn
  set φ := (oldMap c).symm ≫ₕ c₀.coord 0 with hφ
  set U := neckBand c c₀ (t ^ (n + 1)) (t ^ (n - 1)) with hU
  have hb4 : t ^ (n - 1) ≤ (4 : ℝ) := (pow_le_one₀ ht.le ht1.le).trans (by norm_num)
  have hsub : K ⊆ φ '' U := fun w hw => by
    obtain ⟨h1, h2⟩ := hKn hw
    have hwt : w ∈ (c₀.coord 0).target := by
      rw [hc.target₀, mem_ball_zero_iff]; linarith
    have hx : (c₀.coord 0).symm w ∈ (oldMap c).source := hc.mem_oldMap_source fun h => by
      rw [(c₀.coord 0).right_inv hwt] at h
      linarith [h.2]
    refine ⟨oldMap c ((c₀.coord 0).symm w), (oldMap_mem_neckBand_iff hx).2
      ⟨(c₀.coord 0).map_target hwt, by rw [(c₀.coord 0).right_inv hwt]; exact ⟨h1, h2⟩⟩, ?_⟩
    show c₀.coord 0 ((oldMap c).symm (oldMap c ((c₀.coord 0).symm w))) = w
    rw [(oldMap c).left_inv hx, (c₀.coord 0).right_inv hwt]
  obtain ⟨ψ, hψs, hψ0, hψU, hψv, hψI⟩ := exists_bump_of_chart
    oldMap_symm_trans_mem_maximalAtlas (isOpen_neckBand _ _) (neckBand_subset_chart _ _) hgs hg0
    (hK.of_isClosed_subset (isClosed_tsupport g) (closure_minimal hgK hK.isClosed))
    ((closure_minimal hgK hK.isClosed).trans hsub)
  refine ⟨ψ, hψs, hψ0, hψU, ?_, hψI.trans hgI⟩
  rintro _ ⟨x, ⟨hx, hx₀, hxρ⟩, rfl⟩
  have hps : oldMap c x ∈ φ.source := ⟨(oldMap c).map_source hx, by
    show (oldMap c).symm (oldMap c x) ∈ (c₀.coord 0).source
    rwa [(oldMap c).left_inv hx]⟩
  rw [hψv _ hps]
  refine (hg1 _ ?_).ge
  show ‖c₀.coord 0 ((oldMap c).symm (oldMap c x))‖ = _
  rw [(oldMap c).left_inv hx]
  exact mem_sphere_zero_iff_norm.1 hxρ

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
