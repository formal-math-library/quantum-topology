/-
Crossing charts carried into a surface with two curve families.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.CodeDomain
import Canon.Lemmas.FloerAnalysis.HAT.CodeCells

/-!
# Carried charts against the frames

A crossing chart with the complex orientation, carried by a holomorphic embedding to a crossing
of two curve families, differs from the frame there by no turn or by a half turn.  So its half
axes go to edges and its quarters to quarters, shifted alike.

## Main results

* `FloerTheory.BorderedUniqueness.exists_carried`: the shift.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.CodeCells BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Equal signs shift every end by the same half turn. -/
theorem endFlip_self {ε : ℤ} (h : ε = 1 ∨ ε = -1) :
    ∃ t : ZMod 4, (t = 0 ∨ t = 2) ∧
      ∀ j, endFlip ε ε j = j + t ∧ CornerChart.quarterFlip ε ε j = j + t := by
  rcases h with rfl | rfl
  exacts [⟨0, .inl rfl, by decide⟩, ⟨2, .inr rfl, by decide⟩]

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {g : ℕ} {P : Cells.CurvePair Y g}
  (e : OpenPartialHomeomorph X Y)
  (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
  (he' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target)
include he he'

/-- A holomorphic embedding carries charts to positive charts. -/
theorem isPositive_carried (q : X) : Cells.IsPositive (e.symm.trans (chartAt ℂ q)) := by
  have hcq := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  refine CodeDomain.isPositive_of_mem_maximalAtlas
    (OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_)
  · exact (contMDiffOn_of_mem_maximalAtlas hcq).comp
      ((StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_target he').mono
        fun y hy => hy.1) fun y hy => hy.2
  · exact (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_source he).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hcq).mono fun z hz => hz.1) fun z hz => hz.2

/-- **A carried chart against the frame.**  The half axes go to edges and the quarters to quarters
of the frame, all shifted by `0` or all by `2`. -/
theorem exists_carried {A B O : Set X} (hO : IsOpen O) (hOe : O ⊆ e.source)
    (hL : ∀ x ∈ O, (e x ∈ P.union false ↔ x ∈ A)) (hU : ∀ x ∈ O, (e x ∈ P.union true ↔ x ∈ B))
    {p : X} (hpO : p ∈ O) {c : OpenPartialHomeomorph (univ : Set X) ℂ}
    (hc : IsCrossingChart univ A B p c)
    (hs : Complex.localSign (fun z => chartAt ℂ p (c.symm z : X)) 0 = 1)
    (x : P.Crossing) (hx : (x : Y) = e p) :
    ∃ t : ZMod 4, (t = 0 ∨ t = 2) ∧
      (∀ j : ZMod 4, ∀ᶠ v in 𝓝 p, ∀ r ∈ Ioo (0 : ℝ) 1,
        v = (c.symm (r * Complex.I ^ j.val) : X) →
          e v ∈ P.edgePath (x, j + t) '' Ioo 0 1) ∧
      ∀ j, ∃ z ∈ sector j, (c.symm z : X) ∈ O ∧ e (c.symm z : X) ∈ P.quarter (x, j + t) := by
  obtain ⟨htgt, hc0, hax⟩ := hc
  set D : ℂ → X := fun z => (c.symm z : X) with hD
  have hDc : ContinuousOn D (ball 0 1) := by
    rw [← htgt]
    exact continuous_subtype_val.comp_continuousOn c.continuousOn_symm
  have hDi : InjOn D (ball 0 1) := htgt ▸ Subtype.val_injective.comp_injOn c.symm.injOn
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1
    ((hDc.continuousAt (ball_mem_nhds 0 one_pos)).preimage_mem_nhds
      ((hO.inter (chartAt ℂ p).open_source).mem_nhds (show D 0 ∈ _ from
        (show D 0 = p from hc0).symm ▸ ⟨hpO, mem_chart_source ℂ p⟩)))
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hin : ∀ z ∈ ball (0 : ℂ) 1, (δ : ℂ) * z ∈ ball (0 : ℂ) 1 ∧
      D ((δ : ℂ) * z) ∈ O ∧ D ((δ : ℂ) * z) ∈ (chartAt ℂ p).source := fun z hz => by
    have hlt : ‖(δ : ℂ) * z‖ < δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hz)
    exact ⟨mem_ball_zero_iff.2 (hlt.trans_le (min_le_right _ _)),
      hεO (mem_ball_zero_iff.2 (hlt.trans_le (min_le_left _ _)))⟩
  -- the small chart in the second surface
  set χ : OpenPartialHomeomorph ℂ Y :=
    ((Homeomorph.mulLeft₀ (δ : ℂ) hδC).toOpenPartialHomeomorph.trans (c.symm.trans
      ((Homeomorph.Set.univ X).toOpenPartialHomeomorph.trans e))).restrOpen (ball 0 1) isOpen_ball
  have hχs : χ.source = ball 0 1 := by
    ext z
    refine ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, ?_, mem_univ _, hOe (hin z h).2.1⟩, h⟩⟩
    exact htgt.symm ▸ (hin z h).1
  set c' := CornerChart.onUniv χ.symm
  have hc's : ∀ z, (c'.symm z : Y) = e (D ((δ : ℂ) * z)) := fun z => rfl
  have hc' : IsCrossingChart univ (P.union false) (P.union true) (x : Y) c' := by
    refine ⟨by simp [c', CornerChart.onUniv, hχs], ?_, fun z hz => ?_⟩
    · rw [hc's, mul_zero, hx]
      exact congrArg e hc0
    · obtain ⟨hb, hzO, -⟩ := hin z hz
      have h := hax _ hb
      rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, mul_eq_zero, mul_eq_zero] at h
      simp only [hδ.ne', false_or] at h
      rw [hc's, hL _ hzO, hU _ hzO]
      exact h
  obtain ⟨r, e₁, e₂, hr, hr1, h₁, h₂, hsg, hls⟩ := exists_hasSigns hc'
  -- the product of the signs is one
  have hprod : (e₁ : ℝ) * e₂ = 1 := by
    set φ := chartAt ℂ p
    set f : ℂ → Y := fun z => (c'.symm z : Y)
    have hfc : ContinuousOn f (ball 0 1) := by
      rw [← hc'.1]
      exact continuous_subtype_val.comp_continuousOn c'.continuousOn_symm
    have hfi : InjOn f (ball 0 1) := hc'.1 ▸ Subtype.val_injective.comp_injOn c'.symm.injOn
    have hf0 : f 0 = x := hc'.2.1
    have hmemF : f 0 ∈ (P.frame x).chart.source :=
      (hsg 0 (mem_ball_self hr)).1
    have hmemφ : f 0 ∈ (e.symm.trans φ).source := by
      rw [hf0, hx]
      exact ⟨e.map_source (hOe hpO), by
        show e.symm (e p) ∈ φ.source
        rw [e.left_inv (hOe hpO)]
        exact mem_chart_source ℂ p⟩
    rw [← hls]
    refine (CodeOrientation.localSign_chart_eq one_pos hfc hfi (isPositive_carried e he he' p)
      (P.frame x).isPositive hmemφ hmemF).trans ?_
    set T : ℂ → ℂ := fun z => φ (D z)
    have hsub : ball (0 : ℂ) δ ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
    have hTin : ∀ z ∈ ball (0 : ℂ) δ, D z ∈ φ.source := fun z hz =>
      (hεO (ball_subset_ball (min_le_left _ _) hz)).2
    have hTc : ContinuousOn T (ball 0 δ) := φ.continuousOn.comp (hDc.mono hsub) hTin
    have hTi : InjOn T (ball 0 δ) := fun a ha b hb hab =>
      hDi (hsub ha) (hsub hb) (φ.injOn (hTin a ha) (hTin b hb) hab)
    set S : ℂ →L[ℝ] ℂ := δ • ContinuousLinearMap.id ℝ ℂ
    have hS : ∀ z, S z = (δ : ℂ) * z := fun z => by simp [S, Complex.real_smul]
    have hSball : ∀ z ∈ ball (0 : ℂ) 1, S z ∈ ball (0 : ℂ) δ := fun z hz => by
      rw [hS, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hz)
    have hSone : Complex.localSign S 0 = 1 := by
      refine Complex.localSign_eq_one_of_hasFDerivAt S.hasFDerivAt
        (Eventually.of_forall fun y => S.continuous.continuousAt) ?_
      rw [← CodeOrientation.area_eq_det]
      simp [Cells.area, hS, mul_pos hδ hδ]
    have hcomp := Complex.localSign_comp isOpen_ball S.continuous.continuousOn
      (fun a _ b _ hab => mul_left_cancel₀ hδC (by rw [← hS, ← hS, hab]))
      isOpen_ball hTc hTi (mem_ball_self one_pos) (hSball 0 (mem_ball_self one_pos))
    rw [map_zero, hSone, mul_one, show Complex.localSign T 0 = 1 from hs] at hcomp
    refine Eq.trans (Complex.localSign_congr ?_) hcomp
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    show φ (e.symm (e (D ((δ : ℂ) * z)))) = φ (D (S z))
    rw [hS, e.left_inv (hOe (hin z hz).2.1)]
  obtain rfl : e₁ = e₂ := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      first | rfl | norm_num at hprod
  obtain ⟨t, ht, hflip⟩ := endFlip_self h₁
  refine ⟨t, ht, fun j => ?_, fun j => ?_⟩
  · have hev := eventually_mem_edge hc' hr h₁ h₂ hsg j
    rw [(hflip j).1] at hev
    have hcont : Tendsto (fun v => e v) (𝓝 p) (𝓝 (x : Y)) := hx ▸ e.continuousAt (hOe hpO)
    have hsmall : ∀ᶠ v in 𝓝 p, ∀ r ∈ Ioo (0 : ℝ) 1,
        v = D (r * Complex.I ^ j.val) → r < δ := by
      have h1 : ContinuousAt (fun v : X => c ⟨v, mem_univ v⟩) p := by
        refine ContinuousAt.comp (c.continuousAt ?_) (by fun_prop)
        rw [show (⟨p, mem_univ _⟩ : (univ : Set X)) = c.symm 0 from Subtype.ext hc0.symm]
        exact c.map_target (htgt ▸ mem_ball_self one_pos)
      have h2 : c ⟨p, mem_univ p⟩ = 0 := by
        rw [show (⟨p, mem_univ _⟩ : (univ : Set X)) = c.symm 0 from Subtype.ext hc0.symm]
        exact c.right_inv (htgt ▸ mem_ball_self one_pos)
      filter_upwards [h1.preimage_mem_nhds (ball_mem_nhds _ hδ)] with v hv r hr' he''
      have hb : (r : ℂ) * Complex.I ^ j.val ∈ c.target := by
        rw [htgt, mem_ball_zero_iff]
        simpa [abs_of_pos hr'.1] using hr'.2
      rw [mem_preimage, h2, show (⟨v, mem_univ _⟩ : (univ : Set X)) =
        c.symm (r * Complex.I ^ j.val) from Subtype.ext he'', c.right_inv hb,
        mem_ball_zero_iff] at hv
      simpa [abs_of_pos hr'.1] using hv
    filter_upwards [hcont.eventually hev, hsmall] with v hv hv' r hr' he''
    refine hv (r / δ) ⟨div_pos hr'.1 hδ, (div_lt_one hδ).2 (hv' r hr' he'')⟩ ?_
    rw [hc's, he'']
    congr 2
    push_cast
    field_simp
  · obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball j hr
    obtain ⟨hsrc, hre, him⟩ := hsg z hzr
    refine ⟨(δ : ℂ) * z, smul_mem_sector hz hδ (min_le_right _ _),
      (hin z (ball_subset_ball hr1 hzr)).2.1, ?_⟩
    rw [← (hflip j).2, show e (c.symm ((δ : ℂ) * z) : X) = (c'.symm z : Y) from rfl]
    exact ⟨_, CornerChart.mem_sector_quarterFlip h₁ h₂ hz
      (mem_ball_zero_iff.1 ((P.frame x).target_eq ▸ (P.frame x).chart.map_source hsrc))
      (hre (re_ne_zero_of_mem_sector hz)) (him (im_ne_zero_of_mem_sector hz)),
      (P.frame x).chart.left_inv hsrc⟩

end FloerTheory.BorderedUniqueness

end
