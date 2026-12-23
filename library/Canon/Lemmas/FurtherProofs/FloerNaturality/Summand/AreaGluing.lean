/-
The area of a surface glued from two closed surfaces along an annulus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.ConvexMetric

/-!
# The area of a glued surface

A closed surface covered by pieces of two fixed closed surfaces that overlap in an annulus, in
which both area forms are bounded in one coordinate, has a Hermitian metric that is a convex
combination of the two given ones, and one constant bounds the area of maps into its symmetric
products by their counts.  The constant depends only on the two surfaces and the bound.

## Main result

* `FurtherProofs.FloerNaturality.exists_hermitianMetric_hasAreaBound`: the metric.
-/

open MeasureTheory Set Metric Function FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- **The part of a glued surface that comes from one piece**: read in the charts of a partition
it has the area form of the piece. -/
theorem exists_cover_piece {f : OpenPartialHomeomorph X Y}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : Y => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg' : IsInvariantI g') {O : Set Y} (hO : IsOpen O)
    (hmet : ∀ x ∈ f.source, f x ∉ O → ∀ v w : ℂ,
      g'.inner (f x) (Stab.planeDeriv f x v) (Stab.planeDeriv f x w) = g.inner x v w)
    {m : ℕ} {c : Fin m → X} {A B : Fin m → Set X}
    (hAB : ∀ j, IsOpen (A j) ∧ IsOpen (B j) ∧ A j ⊆ (chartAt ℂ (c j)).source)
    (huniq : ∀ x, ∃! j, x ∈ A j \ B j) :
    ∃ W : Fin m → Set ℂ, (∀ j, MeasurableSet (W j) ∧ W j ⊆ chartAt ℂ (c j) '' (A j \ B j)) ∧
      (∀ j, ∀ z ∈ W j, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ (chartAt ℂ (c j)).symm) z ∧
        0 < areaJacobian g' (f ∘ (chartAt ℂ (c j)).symm) z ∧
        areaJacobian g' (f ∘ (chartAt ℂ (c j)).symm) z = chartArea g (c j) z) ∧
      ∀ y ∈ f.target, y ∉ O → ∃ j, ∃ z ∈ W j, (f ∘ (chartAt ℂ (c j)).symm) z = y := by
  set W : Fin m → Set ℂ := fun j => (chartAt ℂ (c j) '' (A j \ B j) ∩
    ((chartAt ℂ (c j)).target ∩ (chartAt ℂ (c j)).symm ⁻¹' f.source)) \
      ((chartAt ℂ (c j)).target ∩ (chartAt ℂ (c j)).symm ⁻¹' (f.source ∩ f ⁻¹' O)) with hW
  refine ⟨W, fun j => ⟨?_, sdiff_subset.trans inter_subset_left⟩, fun j z hz => ?_,
    fun y hy hyO => ?_⟩
  · exact ((measurableSet_chart_image_sdiff (hAB j).1 (hAB j).2.1 (hAB j).2.2).inter
      ((chartAt ℂ (c j)).isOpen_inter_preimage_symm f.open_source).measurableSet).diff
        ((chartAt ℂ (c j)).isOpen_inter_preimage_symm (f.isOpen_inter_preimage hO)).measurableSet
  · set e := chartAt ℂ (c j) with he
    obtain ⟨⟨-, hzt, hzs⟩, hzO⟩ := hz
    have hzO' : f (e.symm z) ∉ O := fun h => hzO ⟨hzt, hzs, h⟩
    have hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω)
        (c j))).contMDiffAt (e.open_target.mem_nhds hzt) |>.mdifferentiableAt (by simp)
    have hf' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (e.symm z) :=
      (hf.contMDiffAt (f.open_source.mem_nhds hzs)).mdifferentiableAt (by simp)
    have heq : areaJacobian g' (f ∘ e.symm) z = chartArea g (c j) z :=
      (areaJacobian_comp hg' hf' hh).trans (hmet _ hzs hzO' _ _)
    exact ⟨mdifferentiableAt_real_of_complex (hf'.comp z hh), heq ▸ chartArea_pos _ hzt, heq⟩
  · obtain ⟨j, hj, -⟩ := huniq (f.symm y)
    have hs := (hAB j).2.2 hj.1
    refine ⟨j, chartAt ℂ (c j) (f.symm y), ⟨⟨mem_image_of_mem _ hj, (chartAt ℂ (c j)).map_source hs,
      ?_⟩, fun h => hyO ?_⟩, ?_⟩
    · rw [mem_preimage, (chartAt ℂ (c j)).left_inv hs]
      exact f.map_target hy
    · have h2 := h.2.2
      rwa [mem_preimage, (chartAt ℂ (c j)).left_inv hs, f.right_inv hy] at h2
    · rw [comp_apply, (chartAt ℂ (c j)).left_inv hs, f.right_inv hy]

set_option maxHeartbeats 400000 in
/-- **The area of a glued surface.**  For two closed surfaces with Hermitian metrics and a number
`C` there is a constant `K`: a closed surface covered by pieces of the two, whose overlap is the
image of an annulus on which both metrics have density at most `C`, has a Hermitian metric that is a
convex combination of the given ones, with area bound `K`. -/
theorem exists_hermitianMetric_hasAreaBound.{u} {T : Type*} [TopologicalSpace T]
    [ChartedSpace ℂ T] [RiemannSurface T] [CompactSpace X] [CompactSpace T]
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g)
    {gT : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : T => TangentSpace 𝓘(ℝ, ℂ) p}
    (hgT : IsInvariantI gT) (C : ℝ) :
    ∃ K : ℝ≥0, ∀ (Y : Type u) [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
      [CompactSpace Y] [Nonempty Y] (f₁ : OpenPartialHomeomorph X Y)
      (f₂ : OpenPartialHomeomorph T Y) (φ : ℂ → Y),
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₁ f₁.source → ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₁.symm f₁.target →
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂ f₂.source → ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂.symm f₂.target →
      (∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → φ w ∈ f₁.target ∧ φ w ∈ f₂.target ∧
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ w ∧ derivAt φ w 1 ≠ 0 ∧
        areaJacobian g (f₁.symm ∘ φ) w ≤ C ∧ areaJacobian gT (f₂.symm ∘ φ) w ≤ C) →
      (∀ y, (y ∈ f₁.target ∧ y ∉ f₂.target) ∨ (y ∈ f₂.target ∧ y ∉ f₁.target) ∨
        ∃ w : ℂ, 1 / 2 < ‖w‖ ∧ ‖w‖ < 2 ∧ φ w = y) →
      ∃ g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : Y => TangentSpace 𝓘(ℝ, ℂ) p,
        IsInvariantI g' ∧ (∀ y, g'.inner y ∈ combinedForms f₁ f₂ g gT y) ∧ HasAreaBound g' K := by
  classical
  obtain ⟨m, cX, A, B, hAB, huniq, harea⟩ := exists_area_partition g
  obtain ⟨mT, cT, AT, BT, hABT, huniqT, hareaT⟩ := exists_area_partition gT
  set K : ℝ≥0∞ :=
    ((∑ j, ∫⁻ y in chartAt ℂ (cX j) '' (A j \ B j), ENNReal.ofReal (chartArea g (cX j) y)) +
      ∑ j, ∫⁻ y in chartAt ℂ (cT j) '' (AT j \ BT j), ENNReal.ofReal (chartArea gT (cT j) y)) +
      ENNReal.ofReal (C + C) * volume (ball (0 : ℂ) 2) with hK
  have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun j _ => (harea j).ne, ENNReal.sum_ne_top.2 fun j _ => (hareaT j).ne⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩
  refine ⟨K.toNNReal, ?_⟩
  intro Y _ _ _ _ _ f₁ f₂ φ hf₁ hf₁' hf₂ hf₂' hφ hcov
  obtain ⟨g', hg', hcomb⟩ := exists_hermitianMetric_convex (g := g) (g₂ := gT) hf₁ hf₁' hf₂ hf₂'
    (fun y => by
      rcases hcov y with h | h | ⟨w, h₁, h₂, rfl⟩
      exacts [Or.inl h.1, Or.inr h.1, Or.inl (hφ w h₁ h₂).1]) hg hgT
  obtain ⟨hold, hnew⟩ := inner_of_mem_combinedForms hcomb hf₁ hf₁' hf₂ hf₂'
  refine ⟨g', hg', hcomb, fun d Ω u hΩ hZ hlift hD h hh hneg N hN hcompact M hcount => ?_⟩
  rw [ENNReal.coe_toNNReal hKtop]
  obtain ⟨WX, hWX, hFX, hcX⟩ := exists_cover_piece hf₁ hg' f₂.open_target hold hAB huniq
  obtain ⟨WT, hWT, hFT, hcT⟩ := exists_cover_piece hf₂ hg' f₁.open_target hnew hABT huniqT
  set F : (Fin m ⊕ Fin mT) ⊕ Unit → ℂ → Y :=
    Sum.elim (Sum.elim (fun j => f₁ ∘ (chartAt ℂ (cX j)).symm)
      fun j => f₂ ∘ (chartAt ℂ (cT j)).symm) fun _ => φ
  set W : (Fin m ⊕ Fin mT) ⊕ Unit → Set ℂ :=
    Sum.elim (Sum.elim WX WT) fun _ => {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}
  have hmid : ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 →
      0 < areaJacobian g' φ w ∧ areaJacobian g' φ w ≤ C + C := by
    intro w h₁ h₂
    obtain ⟨ht₁, ht₂, hd, hne, hC₁, hC₂⟩ := hφ w h₁ h₂
    refine ⟨areaJacobian_pos hg' hd hne, ?_⟩
    have hs₁ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₁.symm (φ w) :=
      (hf₁'.contMDiffAt (f₁.open_target.mem_nhds ht₁)).mdifferentiableAt (by simp)
    have hs₂ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₂.symm (φ w) :=
      (hf₂'.contMDiffAt (f₂.open_target.mem_nhds ht₂)).mdifferentiableAt (by simp)
    have e₁ := (pullbackForm_apply g f₁.symm (φ w) _ _).trans (areaJacobian_comp hg hs₁ hd).symm
    have e₂ := (pullbackForm_apply gT f₂.symm (φ w) _ _).trans (areaJacobian_comp hgT hs₂ hd).symm
    obtain ⟨a, b, ha, hb, hab, -, -, hB⟩ := hcomb (φ w)
    have h₁ := e₁ ▸ (pullbackForm_symm_pos hf₁ hf₁' hg ht₁).1 _ hne
    have h₂ := e₂ ▸ (pullbackForm_symm_pos hf₂ hf₂' hgT ht₂).1 _ hne
    rw [areaJacobian_eq_inner_self hg' hd]
    refine (hB _ _).trans_le ?_
    rw [e₁, e₂]
    nlinarith
  have hWm : ∀ i, MeasurableSet (W i) := by
    rintro ((j | j) | _)
    · exact (hWX j).1
    · exact (hWT j).1
    · exact ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
  refine (lintegral_areaDensity_le_of_cover hg' hWm (f := F) ?_ ?_ (fun y => ?_) hΩ hZ hlift hD hh
    hneg hN hcompact hcount).trans (mul_le_mul' ?_ le_rfl)
  · rintro ((j | j) | _) z hz
    · exact (hFX j z hz).1
    · exact (hFT j z hz).1
    · exact mdifferentiableAt_real_of_complex (hφ z hz.1 hz.2).2.2.1
  · rintro ((j | j) | _) z hz
    · exact (hFX j z hz).2.1
    · exact (hFT j z hz).2.1
    · exact (hmid z hz.1 hz.2).1
  · rcases hcov y with h | h | ⟨w, h₁, h₂, rfl⟩
    · obtain ⟨j, z, hz, hy⟩ := hcX y h.1 h.2
      exact ⟨.inl (.inl j), z, hz, hy⟩
    · obtain ⟨j, z, hz, hy⟩ := hcT y h.1 h.2
      exact ⟨.inl (.inr j), z, hz, hy⟩
    · exact ⟨.inr (), w, ⟨h₁, h₂⟩, rfl⟩
  simp only [Fintype.sum_sum_type, hK]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact Finset.sum_le_sum fun j _ => le_of_eq_of_le (setLIntegral_congr_fun (hWX j).1
      fun z hz => congrArg ENNReal.ofReal (hFX j z hz).2.2) (lintegral_mono_set (hWX j).2)
  · exact Finset.sum_le_sum fun j _ => le_of_eq_of_le (setLIntegral_congr_fun (hWT j).1
      fun z hz => congrArg ENNReal.ofReal (hFT j z hz).2.2) (lintegral_mono_set (hWT j).2)
  · rw [Fintype.sum_unique]
    calc ∫⁻ z in W (.inr default), ENNReal.ofReal (areaJacobian g' (F (.inr default)) z)
        ≤ ∫⁻ _ in W (.inr default), ENNReal.ofReal (C + C) :=
          setLIntegral_mono measurable_const fun z hz =>
            ENNReal.ofReal_le_ofReal (hmid z hz.1 hz.2).2
      _ ≤ ∫⁻ _ in ball (0 : ℂ) 2, ENNReal.ofReal (C + C) :=
          lintegral_mono_set fun z hz => mem_ball_zero_iff.2 hz.2
      _ = ENNReal.ofReal (C + C) * volume (ball (0 : ℂ) 2) := setLIntegral_const _ _

end FurtherProofs.FloerNaturality
