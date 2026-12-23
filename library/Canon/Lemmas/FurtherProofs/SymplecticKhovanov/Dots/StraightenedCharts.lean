/-
Joined chart families in which a condition on the centre is affine.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Charts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.FibreChange

/-!
# Chart families in which a condition is affine

Two consecutive discs, one of which satisfies a condition on its centre with onto derivative, are
small sections of two joined chart families in which the function of the condition is affine over
the centre.

## Main results

* `SeidelSmith.PointCondition.exists_straightening_family`: the change of the fibre.
* `SeidelSmith.PointCondition.exists_joinedChart_snd`,
  `SeidelSmith.PointCondition.exists_joinedChart_fst`: the chart families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X}
  {u v : C(closedBall (0 : ℂ) 1, X)} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  (h : PointCondition d X) {c : ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At a point where its derivative is onto the function of a condition becomes affine in a chart
family after one stage of a smooth family of diffeomorphisms of the fibre. -/
theorem exists_straightening_family (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : ℝ × ℝ}
    {b : Fin d → ℂ} (hb : (q, b) ∈ V) (hc : Φ (q, b) ∈ h.fibre c)
    (hs : Function.Surjective (h.form (Φ (q, b)))) :
    ∃ (Θ Θ' : ℝ → (Fin d → ℂ) → Fin d → ℂ) (L : (Fin d → ℂ) →L[ℝ] ℂ), IsCentredFamily Θ Θ' ∧
      ∃ r > 0, ∀ w ∈ ball (0 : Fin d → ℂ) r, Φ (q, b + Θ' 1 w) ∈ h.source ∧
        h.toFun (Φ (q, b + Θ' 1 w)) = c + L w := by
  have hk : ContDiff ℝ ∞ fun w : Fin d → ℂ => (q, b + w) :=
    contDiff_const.prodMk (contDiff_const.add contDiff_id)
  set U : Set (Fin d → ℂ) := (fun w => (q, b + w)) ⁻¹' (V ∩ Φ ⁻¹' h.source)
  have hU : IsOpen U :=
    (hΦ.contMDiffOn.continuousOn.isOpen_inter_preimage hΦ.isOpen_source h.isOpen_source).preimage
      hk.continuous
  have h0 : (0 : Fin d → ℂ) ∈ U := by
    show (q, b + 0) ∈ V ∩ Φ ⁻¹' h.source
    rw [add_zero]
    exact ⟨hb, hc.1⟩
  set f : (Fin d → ℂ) → ℂ := fun w => h.toFun (Φ (q, b + w)) - c
  have hf : ContDiffOn ℝ ∞ f U := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => h.toFun (Φ (q, b + w))) U :=
      h.contMDiffOn.comp (hΦ.contMDiffOn.comp hk.contMDiff.contMDiffOn fun w hw => hw.1)
        fun w hw => hw.2
    exact (contMDiffOn_iff_contDiffOn.1 h1).sub contDiffOn_const
  have hf0 : f 0 = 0 := by simp [f, hc.2]
  have hd : HasFDerivAt f ((h.form (Φ (q, b))).comp (GLUB.fibreDeriv Φ (q, b))) 0 := by
    have h1 : HasFDerivAt (fun w : Fin d → ℂ => (q, b + w))
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) 0 :=
      ((hasFDerivAt_const q 0).prodMk ((hasFDerivAt_id 0).const_add b)).congr_fderiv
        (by ext <;> simp)
    have key : ∀ a : (ℝ × ℝ) × (Fin d → ℂ), (q, b + 0) = a → a ∈ V → Φ a ∈ h.source →
        HasFDerivAt (fun w => h.toFun (Φ (q, b + w)))
          ((h.form (Φ a)).comp (GLUB.fibreDeriv Φ a)) 0 := by
      rintro _ rfl ha ha'
      have h2 := ((hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds ha)).mdifferentiableAt
        (by simp)).hasMFDerivAt
      have h3 := ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds ha')).mdifferentiableAt
        (by simp)).hasMFDerivAt
      exact hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (0 : Fin d → ℂ) h3
        (HasMFDerivAt.comp (0 : Fin d → ℂ) h2 h1.hasMFDerivAt))
    exact (key (q, b) (by simp) hb hc.1).sub_const c
  obtain ⟨Θ, Θ', hΘ, hev⟩ := exists_linearising_family hU h0 hf hf0 hd
    (hs.comp (hΦ.isInvertible _ hb).bijective.surjective)
  have hcont : ContinuousAt (Θ' 1) 0 :=
    (hΘ.contDiff_inverse.continuous.comp (Continuous.prodMk_right 1)).continuousAt
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.eventually (by rwa [hΘ.symm.map_zero]))
  refine ⟨Θ, Θ', (h.form (Φ (q, b))).comp (GLUB.fibreDeriv Φ (q, b)), hΘ, r, hr, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hr' w hw
  rw [hΘ.right_inv] at h2
  exact ⟨h1.2, by rw [← h2]; simp [f]⟩

/-- The centre lies inside the strip. -/
theorem centre_mem_openStrip : centre ∈ openStrip :=
  ⟨⟨by norm_num [centre], by norm_num [centre]⟩, mem_univ _⟩

/-- **Joined chart families** along two consecutive discs in which the function is affine at the
centre of the second. -/
theorem exists_joinedChart_snd [T2Space X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v)
    (hc : stripForm v centre ∈ h.fibre c)
    (hs : Function.Surjective (h.form (stripForm v centre))) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R L,
      GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      h.IsStraightenedAt c Φ₂ ρ centre L ∧
      (∃ ξ : StripSections d p, IsSectionOf Φ₁ ρ ξ u ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
      ∃ ξ : StripSections d p, IsSectionOf Φ₂ ρ ξ v ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, b₁, b₂, -, -, h₂, hv₂, H⟩ :=
    exists_recentred_joinedChart p hT hJ hu hv centre_mem_openStrip
  rw [← hv₂] at hc hs
  obtain ⟨Θ, Θ', L, hΘ, r, hr, hL⟩ := h.exists_straightening_family hj.snd h₂ hc hs
  obtain ⟨Φ₁', Φ₂', Ψ₁', Ψ₂', V₁', V₂', ρ', R', hρ', hj', hΦ, hξ₁, hξ₂⟩ :=
    H _ _ _ _ .const hΘ r hr
  exact ⟨Φ₁', Φ₂', Ψ₁', Ψ₂', V₁', V₂', W₁, W₂, ρ', R', L, hj',
    fun w hw => (hΦ w).2 ▸ hL w (ball_subset_ball hρ' hw), hξ₁, hξ₂⟩

/-- **Joined chart families** along two consecutive discs in which the function is affine at the
centre of the first. -/
theorem exists_joinedChart_fst [T2Space X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v)
    (hc : stripForm u centre ∈ h.fibre c)
    (hs : Function.Surjective (h.form (stripForm u centre))) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R L,
      GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      h.IsStraightenedAt c Φ₁ ρ centre L ∧
      (∃ ξ : StripSections d p, IsSectionOf Φ₁ ρ ξ u ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
      ∃ ξ : StripSections d p, IsSectionOf Φ₂ ρ ξ v ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, b₁, b₂, h₁, hu₁, -, -, H⟩ :=
    exists_recentred_joinedChart p hT hJ hu hv centre_mem_openStrip
  rw [← hu₁] at hc hs
  obtain ⟨Θ, Θ', L, hΘ, r, hr, hL⟩ := h.exists_straightening_family hj.fst h₁ hc hs
  obtain ⟨Φ₁', Φ₂', Ψ₁', Ψ₂', V₁', V₂', ρ', R', hρ', hj', hΦ, hξ₁, hξ₂⟩ :=
    H _ _ _ _ hΘ .const r hr
  exact ⟨Φ₁', Φ₂', Ψ₁', Ψ₂', V₁', V₂', W₁, W₂, ρ', R', L, hj',
    fun w hw => (hΦ w).1 ▸ hL w (ball_subset_ball hρ' hw), hξ₁, hξ₂⟩

end SeidelSmith.PointCondition
