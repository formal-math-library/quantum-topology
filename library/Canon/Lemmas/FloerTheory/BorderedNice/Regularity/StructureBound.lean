/-
The distance of a family of structures from the complex structure.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Directions
import Canon.Lemmas.FloerAnalysis.REG.MapChart
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Families through the complex structure

Through a structure that is multiplication by `i` everywhere the family in finitely many
directions differs from it by a multiple of the parameters, uniformly on the surface: the
comparison does not depend on the holomorphic chart, as its derivative is a multiplication.

## Main results

* `FloerTheory.BorderedNice.exists_norm_directionFamily_sub_le`: the bound.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients BorderedFloer BorderedFloer.Strips
  FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedNice

/-- A real linear map of the plane that commutes with `i` is a multiplication. -/
theorem eq_mul_of_map_I_mul {L : ℂ →L[ℝ] ℂ} (h : ∀ v, L (Complex.I * v) = Complex.I * L v)
    (v : ℂ) : L v = v * L 1 := by
  have hv : v = v.re • (1 : ℂ) + v.im • (Complex.I * 1) := by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, h, Complex.real_smul, Complex.real_smul, ← mul_assoc,
    ← add_mul, Complex.re_add_im]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- **The family differs from the complex structure by a multiple of the parameters.** -/
theorem exists_norm_directionFamily_sub_le (j : H.structuresSplitOver V) {m : ℕ}
    (Y : Fin m → DirectionOf H V)
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ),
      (show ℂ from j.1 s a v) = Complex.I * v) :
    ∃ C : ℝ, ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ (a : H.Surface) (v : ℂ),
        ‖(show ℂ from (directionFamily j Y c).1 s a v) - Complex.I * v‖ ≤ C * ‖c‖ * ‖v‖ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨hDo, hD0, hfam0, -, hsm, -⟩ := directionFamily_spec j Y
  suffices hloc : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set H.Surface), ∃ U ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ
      univ] q, ∃ C : ℝ, ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), ∀ p ∈ U, ∀ v : ℂ,
        ‖(show ℂ from (directionFamily j Y c).1 p.1 p.2 v) - Complex.I * v‖ ≤
          C * ‖c‖ * ‖v‖ by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin m)),
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set H.Surface), ∀ v : ℂ,
          ‖(show ℂ from (directionFamily j Y c).1 p.1 p.2 v) - Complex.I * v‖ ≤
            C * ‖c‖ * ‖v‖ := by
      refine (isCompact_Icc.prod isCompact_univ).induction_on (p := fun S => ∃ C : ℝ,
          ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), ∀ p ∈ S, ∀ v : ℂ,
            ‖(show ℂ from (directionFamily j Y c).1 p.1 p.2 v) - Complex.I * v‖ ≤
              C * ‖c‖ * ‖v‖)
        ⟨0, by simp⟩ (fun S T hST hT => hT.imp fun C hC => hC.mono fun c h p hp => h p (hST hp))
        (fun S T ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', ?_⟩) hloc
      filter_upwards [hC, hC'] with c h1 h2 p hp v
      rcases hp with hp | hp
      · exact (h1 p hp v).trans (by gcongr; exact le_max_left _ _)
      · exact (h2 p hp v).trans (by gcongr; exact le_max_right _ _)
    exact ⟨C, hC.mono fun c h s hs a v => h (s, a) ⟨hs, mem_univ a⟩ v⟩
  rintro ⟨s₀, x₀⟩ ⟨hs₀, -⟩
  set e := extChartAt 𝓘(ℝ, ℂ) x₀
  set Φ : EuclideanSpace ℝ (Fin m) × (ℝ × ℂ) → ℂ →L[ℝ] ℂ :=
    fun b => coefficients (directionFamily j Y b.1).1 x₀ b.2
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hDo 0 hD0
  obtain ⟨ρ, hρ, hρe⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) x₀) _
    (mem_extChartAt_target x₀)
  set D := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r ×ˢ (Icc (0 : ℝ) 1 ×ˢ
    Metric.ball (e x₀) ρ) with hD
  have hΦ : ContDiffOn ℝ ∞ Φ D :=
    (hsm x₀).mono (prod_mono hrD (prod_mono subset_rfl hρe))
  have hbase : ((0 : EuclideanSpace ℝ (Fin m)), (s₀, e x₀)) ∈ D :=
    ⟨Metric.mem_ball_self hr, hs₀, Metric.mem_ball_self hρ⟩
  obtain ⟨K, t, ht, hK⟩ := ((hΦ _ hbase).of_le (m := 1) (by exact_mod_cast le_top)
    ).exists_lipschitzOnWith ((convex_ball _ _).prod ((convex_Icc _ _).prod (convex_ball _ _)))
  rw [hD, nhdsWithin_prod_eq, mem_prod_iff] at ht
  obtain ⟨N, hN, M, hM, hNM⟩ := ht
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds _ hr)] at hN
  rw [nhdsWithin_prod_eq, mem_prod_iff] at hM
  obtain ⟨S, hS, A, hA, hSA⟩ := hM
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds _ hρ)] at hA
  refine ⟨(Icc (0 : ℝ) 1 ∩ S) ×ˢ (e.source ∩ e ⁻¹' A), ?_, K, ?_⟩
  · rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod (inter_mem self_mem_nhdsWithin hS)
      (inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds hA))
  filter_upwards [hN] with c hc p hp v
  obtain ⟨⟨hp1, hps⟩, hpe, hpA⟩ := hp
  have hcoef : ‖Φ (c, (p.1, e p.2)) - Φ (0, (p.1, e p.2))‖ ≤ K * ‖c‖ := by
    have hmem : (p.1, e p.2) ∈ M := hSA ⟨hps, hpA⟩
    refine (lipschitzOnWith_iff_norm_sub_le.1 hK (hNM (mk_mem_prod hc hmem))
      (hNM (mk_mem_prod (mem_of_mem_nhds hN) hmem))).trans ?_
    simp [Prod.norm_def]
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p.2
  have hL : ∀ w : ℂ, L (Complex.I * w) = Complex.I * L w := fun w =>
    Scaling.mfderiv_chart_smul_I (by rwa [← extChartAt_source 𝓘(ℝ, ℂ)]) w
  have h1 := MapChart.coefficients_apply_mfderiv (directionFamily j Y c).1 x₀ p.1 hpe v
  have h0 := MapChart.coefficients_apply_mfderiv j.1 x₀ p.1 hpe v
  change L ((directionFamily j Y c).1 p.1 p.2 v) = Φ (c, (p.1, e p.2)) (L v) at h1
  have h0' : L (Complex.I * v) = Φ (0, (p.1, e p.2)) (L v) := by
    rw [show Φ (0, (p.1, e p.2)) = coefficients j.1 x₀ (p.1, e p.2) by simp [Φ, hfam0]]
    rw [← hj p.1 hp1 p.2 v]
    exact h0
  have hL1 : L 1 ≠ 0 := fun h => by
    have : IsManifold 𝓘(ℝ, ℂ) 1 H.Surface := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    obtain ⟨L', hL'⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, ℂ)) hpe
    have h' : L' (1 : ℂ) = L' 0 := by
      rw [map_zero]
      exact (DFunLike.congr_fun hL' (1 : ℂ)).trans h
    exact one_ne_zero (α := ℂ) (L'.injective h')
  have key : ‖L ((show ℂ from (directionFamily j Y c).1 p.1 p.2 v) - Complex.I * v)‖ ≤
      K * ‖c‖ * ‖L v‖ := by
    rw [map_sub, h1, h0', ← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  rw [eq_mul_of_map_I_mul hL, eq_mul_of_map_I_mul hL v, norm_mul, norm_mul, ← mul_assoc] at key
  exact le_of_mul_le_mul_right key (norm_pos_iff.2 hL1)

end FloerTheory.BorderedNice
