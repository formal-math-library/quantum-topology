/-
Representatives of classes of discs moved by an isotopy.
-/
import Canon.Lemmas.FloerApplications.Sutured.RepPushforward
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.UniformEnds
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.FurtherNotions.SignedEdges.IsotopyTangent

/-!
# Representatives moved by an isotopy

A representative of a class of discs is moved by an isotopy of the target that keeps the two
submanifolds and fixes the ends of the class.  The moved representatives vary continuously,
uniformly up to the ends, and lie over the same class.

## Main results

* `FurtherNotions.SignedEdges.isContinuousFamily_pushRep_isotopy`: they vary continuously.
* `FurtherNotions.SignedEdges.isOver_pushRep_isotopy`: they lie over the class.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation HeegaardFloer.Conjugation
open FarFloer.Sutured (pushRep isOver_pushRep classImage)

noncomputable section

namespace FurtherNotions.SignedEdges

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Ψ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X}
  (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ fun p : ℝ × X => Ψ p.1 p.2)
  {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}

/-- Composites of maps that are close are close. -/
theorem norm_comp_sub_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A A₀ P P₀ : E →L[ℝ] E} {B C η : ℝ} (hA : ‖A - A₀‖ ≤ η) (hP : ‖P - P₀‖ ≤ η) (hη : η ≤ 1)
    (hB : ‖P₀‖ ≤ B) (hC : ‖A₀‖ ≤ C) : ‖A.comp P - A₀.comp P₀‖ ≤ η * (B + C + 1) := by
  have h0 : 0 ≤ η := (norm_nonneg _).trans hA
  have h1 : ‖P‖ ≤ B + 1 := by
    linarith [norm_le_norm_add_norm_sub' P P₀]
  have h2 : A.comp P - A₀.comp P₀ = (A - A₀).comp P + A₀.comp (P - P₀) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  have h3 := (ContinuousLinearMap.opNorm_comp_le (A - A₀) P).trans
    (mul_le_mul hA h1 (norm_nonneg _) h0)
  have h4 := (ContinuousLinearMap.opNorm_comp_le A₀ (P - P₀)).trans
    (mul_le_mul hC hP (norm_nonneg _) ((norm_nonneg _).trans hC))
  linarith

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A fixed point stays in its chart. -/
theorem mem_chartMapDomain_of_fixed {F : X → X} (hz : F z = z) :
    extChartAt 𝓘(ℝ, Fin d → ℂ) z z ∈ chartMapDomain (E := Fin d → ℂ) F z z := by
  refine ⟨(extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source (mem_extChartAt_source z), ?_⟩
  show F ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)) ∈
    (chartAt (Fin d → ℂ) z).source
  rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv (mem_extChartAt_source z), hz]
  exact mem_chart_source _ _

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A map read in the chart at a fixed point fixes its coordinates. -/
theorem chartMap_of_fixed {F : X → X} (hz : F z = z) :
    chartMap (E := Fin d → ℂ) F z z (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) =
      extChartAt 𝓘(ℝ, Fin d → ℂ) z z := by
  show extChartAt 𝓘(ℝ, Fin d → ℂ) z (F ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm
    (extChartAt 𝓘(ℝ, Fin d → ℂ) z z))) = _
  rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv (mem_extChartAt_source z), hz]

include hΨ in
/-- Near a point that the isotopy fixes its maps and derivatives are uniformly close to those at the
point. -/
theorem eventually_isotopy_close (hz : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ z = z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ w in 𝓝 (extChartAt 𝓘(ℝ, Fin d → ℂ) z z), ∀ τ ∈ Icc (0 : ℝ) 1,
      w ∈ chartMapDomain (E := Fin d → ℂ) (Ψ τ) z z ∧
      ‖chartMap (E := Fin d → ℂ) (Ψ τ) z z w - extChartAt 𝓘(ℝ, Fin d → ℂ) z z‖ < η ∧
      ‖fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ) z z) w -
        fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ) z z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)‖ < η := by
  generalize hw₀ : extChartAt 𝓘(ℝ, Fin d → ℂ) z z = w₀
  suffices h : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ᶠ q : (Fin d → ℂ) × ℝ in 𝓝 (w₀, τ),
      q.1 ∈ chartMapDomain (E := Fin d → ℂ) (Ψ q.2) z z ∧
      ‖chartMap (E := Fin d → ℂ) (Ψ q.2) z z q.1 - w₀‖ < η ∧
      ‖fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ q.2) z z) q.1 -
        fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ q.2) z z) w₀‖ < η from
    IsCompact.eventually_forall_of_forall_eventually (P := fun w τ =>
      w ∈ chartMapDomain (E := Fin d → ℂ) (Ψ τ) z z ∧
      ‖chartMap (E := Fin d → ℂ) (Ψ τ) z z w - w₀‖ < η ∧
      ‖fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ) z z) w -
        fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ) z z) w₀‖ < η) isCompact_Icc h
  intro τ hτ
  have hmem : w₀ ∈ chartMapDomain (E := Fin d → ℂ) (Ψ τ) z z := by
    rw [← hw₀]
    exact mem_chartMapDomain_of_fixed (hz τ hτ)
  have hswap : Tendsto (fun q : (Fin d → ℂ) × ℝ => (q.2, q.1)) (𝓝 (w₀, τ)) (𝓝 (τ, w₀)) :=
    (continuous_snd.prodMk continuous_fst).tendsto (w₀, τ)
  have hG := (contDiffAt_chartMap_isotopy hΨ hmem).continuousAt.tendsto.comp hswap
  have hD := (contDiffAt_fderiv_isotopy hΨ hmem).continuousAt.tendsto.comp hswap
  have hconst : Tendsto (fun q : (Fin d → ℂ) × ℝ => (q.2, w₀)) (𝓝 (w₀, τ)) (𝓝 (τ, w₀)) :=
    (continuous_snd.prodMk continuous_const).tendsto (w₀, τ)
  have hD' := (contDiffAt_fderiv_isotopy hΨ hmem).continuousAt.tendsto.comp hconst
  have hGz : chartMap (E := Fin d → ℂ) (Ψ τ) z z w₀ = w₀ := by
    rw [← hw₀]
    exact chartMap_of_fixed (hz τ hτ)
  have h2 := (hG.sub_const w₀).norm
  have h3 := (hD.sub hD').norm
  simp only [hGz, sub_self, norm_zero] at h2 h3
  filter_upwards [hswap.eventually (eventually_mem_chartMapDomain hΨ hmem),
    h2.eventually (gt_mem_nhds hη), h3.eventually (gt_mem_nhds hη)] with q h h' h''
  exact ⟨h, h', h''⟩

include hΨ in
/-- A representative moved by an isotopy that fixes its end settles down uniformly there. -/
theorem hasUniformEnd_pushRep_isotopy (hr : r.IsOver φ) {σ : ℤˣ} (he : r.HasEnd z σ)
    (hu : StripRep.HasUniformEnd (fun _ => r) z σ) (hz : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ z = z) :
    StripRep.HasUniformEnd (fun τ => pushRep (Ψ τ) r) z σ := by
  obtain ⟨l, hl, -, hlim⟩ := exists_frame_end (isContinuousFamily_const hr) hu fun _ _ => he
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hl
  have hDc : ContinuousOn (fun τ : ℝ => fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ) z z)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)) (Icc 0 1) := fun τ hτ =>
    ((contDiffAt_fderiv_isotopy hΨ (mem_chartMapDomain_of_fixed (hz τ hτ))).continuousAt.comp
      (f := fun τ : ℝ => (τ, extChartAt 𝓘(ℝ, Fin d → ℂ) z z))
      (by fun_prop)).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc
  intro ε hε
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0) (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hη : 0 < min 1 (ε / (16 * (B + C + 1))) := lt_min one_pos (by positivity)
  generalize hηK : min 1 (ε / (16 * (B + C + 1))) = η at hη
  have hη1 : η ≤ 1 := hηK ▸ min_le_left _ _
  have hηε : η * (B + C + 1) < ε / 4 := by
    refine (mul_le_mul_of_nonneg_right (hηK ▸ min_le_right _ _) (by positivity)).trans_lt ?_
    field_simp
    norm_num
  obtain ⟨ρ, hρ, hclose⟩ := Metric.eventually_nhds_iff.1
    (eventually_isotopy_close hΨ hz (lt_min hη (show 0 < ε / 4 by positivity)))
  obtain ⟨R₀, hR₀⟩ := hlim (min (ρ / 2) η) (lt_min (half_pos hρ) hη)
  obtain ⟨R₁, hR₁⟩ := hu ε hε
  have hpt : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, R₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      Ψ τ (r.map p) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
      ‖extChartAt 𝓘(ℝ, Fin d → ℂ) z (Ψ τ (r.map p)) - extChartAt 𝓘(ℝ, Fin d → ℂ) z z‖ < ε / 4 ∧
      ‖(pushRep (Ψ τ) r).frameInChart z p -
        (fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ) z z)
          (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)).comp (l (0, p.1))‖ < ε / 4 := by
    intro τ hτ p hp hpR
    obtain ⟨hsrc, hmap, hfr⟩ := hR₀ 0 (left_mem_Icc.2 zero_le_one) p hp hpR
    have hw : dist (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) <
        ρ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hmap.trans (min_le_left _ _)) (half_lt_self hρ)
    obtain ⟨hwD, hG, hA⟩ := hclose hw τ hτ
    have hsrc' : Ψ τ (r.map p) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
      have h1 : Ψ τ ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))) ∈ (chartAt (Fin d → ℂ) z).source := hwD.2
      rwa [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv hsrc,
        ← extChartAt_source 𝓘(ℝ, Fin d → ℂ)] at h1
    have hGw : chartMap (E := Fin d → ℂ) (Ψ τ) z z (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) =
        extChartAt 𝓘(ℝ, Fin d → ℂ) z (Ψ τ (r.map p)) := by
      show extChartAt 𝓘(ℝ, Fin d → ℂ) z (Ψ τ ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)))) = _
      rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv hsrc]
    refine ⟨hsrc', hGw ▸ hG.trans_le (min_le_right _ _), ?_⟩
    have hF : (pushRep (Ψ τ) r).frameInChart z p =
        (fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ) z z)
          (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))).comp (r.frameInChart z p) :=
      ContinuousLinearMap.ext fun v =>
        (fderiv_chartMap_extChartAt (Ψ τ).contMDiff hsrc hsrc' _).symm
    rw [hF]
    exact (norm_comp_sub_comp_le (hA.le.trans (min_le_left _ _)) (hfr.trans (min_le_right _ _)) hη1
      (hB (0, p.1) ⟨left_mem_Icc.2 zero_le_one, hp.1⟩) (hC τ hτ)).trans_lt hηε
  refine ⟨max R₀ R₁, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hpt τ hτ (s, t) ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht)
  obtain ⟨-, h2', h3'⟩ := hpt τ hτ (s, t') ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht')
  obtain ⟨-, -, -, h4⟩ := hR₁ τ hτ s hs t t' ((le_max_right _ _).trans ht)
    ((le_max_right _ _).trans ht')
  refine ⟨h1, ?_, ?_, h4⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) _).trans_lt ?_
    rw [norm_sub_rev (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)]
    exact (add_lt_add h2 h2').trans (by linarith)
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      ((fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ) z z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)).comp
        (l (0, s))) _).trans_lt ?_
    rw [norm_sub_rev ((fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ τ) z z)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)).comp (l (0, s)))]
    exact (add_lt_add h3 h3').trans (by linarith)

include hΨ in
/-- **A representative moved by an isotopy that fixes its ends** varies continuously. -/
theorem isContinuousFamily_pushRep_isotopy (hr : r.IsOver φ)
    (hx : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ x = x) (hy : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ y = y) :
    StripRep.IsContinuousFamily (fun τ => pushRep (Ψ τ) r) x y := by
  have hc := isContinuousFamily_const hr
  exact ⟨(continuous_tangentMap_isotopy hΨ).comp_continuousOn (continuousOn_fst.prodMk hc.1),
    hc.2.1,
    hasUniformEnd_pushRep_isotopy hΨ hr hr.2.2.2.2.2.1 hc.2.2.1 hx,
    hasUniformEnd_pushRep_isotopy hΨ hr hr.2.2.2.2.2.2 hc.2.2.2 hy⟩

include hΨ in
/-- An isotopy from the identity that keeps the two submanifolds and the ends of a class keeps the
class. -/
theorem isOver_pushRep_isotopy (h0 : ∀ w, Ψ 0 w = w) (hα : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ '' Tα = Tα)
    (hβ : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ '' Tβ = Tβ) (hx : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ x = x)
    (hy : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ y = y) (hr : r.IsOver φ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (pushRep (Ψ τ) r).IsOver φ := by
  have h := isOver_pushRep (hα τ hτ) (hβ τ hτ) (hx τ hτ) (hy τ hτ) hr
  suffices he : classImage (hα τ hτ) (hβ τ hτ) (hx τ hτ) (hy τ hτ) φ = φ from he ▸ h
  induction φ using Quot.ind with
  | _ u =>
    have hmem : ∀ t : unitInterval, (t : ℝ) * τ ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨mul_nonneg t.2.1 hτ.1, mul_le_one₀ t.2.2 hτ.1 hτ.2⟩
    refine (Quot.sound ⟨⟨⟨⟨fun p => Ψ (p.1 * τ) (u.1 p.2), ?_⟩, fun z => ?_, fun z => ?_⟩,
      fun t => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩⟩⟩).symm
    · exact hΨ.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul
        continuous_const).prodMk (u.1.continuous.comp continuous_snd))
    · show Ψ (((0 : unitInterval) : ℝ) * τ) (u.1 z) = u.1 z
      rw [Icc.coe_zero, zero_mul]
      exact h0 _
    · show Ψ (((1 : unitInterval) : ℝ) * τ) (u.1 z) = Ψ τ (u.1 z)
      rw [Icc.coe_one, one_mul]
    · exact (congrArg (Ψ (t * τ)) (u.2.1 z hz)).trans (hx _ (hmem t))
    · exact (congrArg (Ψ (t * τ)) (u.2.2.1 z hz)).trans (hy _ (hmem t))
    · exact (hα _ (hmem t)).le (mem_image_of_mem _ (u.2.2.2.1 z hz hz'))
    · exact (hβ _ (hmem t)).le (mem_image_of_mem _ (u.2.2.2.2 z hz hz'))

end FurtherNotions.SignedEdges

end
