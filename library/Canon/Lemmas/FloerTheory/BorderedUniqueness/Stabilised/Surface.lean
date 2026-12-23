/-
Codes of analytic diagrams of the torus and embeddings of their surfaces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.PunctureChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Rigidity

/-!
# Codes of analytic diagrams of the torus

The circles of an analytic diagram with a pair of loops keep apart, and the point of the base
region of any of its codes is in the region of the direction of the basepoint: the corner `0` at
the puncture holds that direction.  A smooth embedding of positive Jacobian followed by a positive
chart is a positive chart.

## Main results

* `isPositive_trans_chartAt`: positive Jacobians give positive charts.
* `isCurveSystem_of_isLoopPair`: the circles keep apart.
* `baseRegion_eq_region`: the base region of a code is that of the basepoint.
* `exists_isCodeEmbedding_of_same`: two codes of one diagram agree.
-/

open Set Metric Filter Topology Function HeegaardFloer BorderedFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open BorderedFloer.CodeGluing (cornerSet_subset_diff)
open FloerTheory.BorderedUniqueness.NiceCode
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

/-- **A smooth embedding of positive Jacobian followed by a positive chart is a positive chart.** -/
theorem isPositive_trans_chartAt {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace ℂ M] [ChartedSpace ℂ M'] [RiemannSurface M'] {f : OpenPartialHomeomorph M M'}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source)
    (hpos : ∀ x ∈ f.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det) (y : M') :
    FloerAnalysis.Cells.IsPositive (f.trans (chartAt ℂ y)) := by
  intro x hx
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hx
  set κ := chartAt ℂ x
  set κ' := chartAt ℂ (f x)
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  obtain ⟨L, hL, hLpos⟩ := FloerAnalysis.CodeOrientation.isPositive_chartAt y _ hx.2
  have hD : HasFDerivAt (κ' ∘ f ∘ κ.symm) D (κ x) := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x :=
      ((hs x hx.1).contMDiffAt (f.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x f) D
        (range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) x x) := hd.hasMFDerivAt.2
    refine HasFDerivWithinAt.hasFDerivAt ?_ univ_mem
    simpa [writtenInExtChartAt, κ, κ', Function.comp_def] using h2
  have h0 : κ.symm (κ x) = x := κ.left_inv (mem_chart_source ℂ x)
  refine ⟨L.comp D, ?_, ?_⟩
  · refine (HasFDerivAt.comp (κ x) (g := chartAt ℂ y ∘ κ'.symm) (f := κ' ∘ f ∘ κ.symm) (g' := L)
      (by simpa [h0] using hL) hD).congr_of_eventuallyEq ?_
    have hc : ContinuousAt κ.symm (κ x) :=
      κ.continuousAt_symm (κ.map_source (mem_chart_source ℂ x))
    filter_upwards [(ContinuousAt.comp (g := f) (h0.symm ▸ f.continuousAt hx.1)
        hc).preimage_mem_nhds
      (κ'.open_source.mem_nhds (show (f ∘ κ.symm) (κ x) ∈ κ'.source by
        rw [Function.comp_apply, h0]; exact mem_chart_source ℂ _))] with z hz
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [κ'.left_inv (show f (κ.symm z) ∈ κ'.source from hz)]
  · rw [FloerAnalysis.Cells.area_comp, FloerAnalysis.CodeOrientation.area_eq_det D]
    exact mul_pos hLpos (hpos x hx.1)

variable {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface}
  (hγ : IsLoopPair H γ)
include hγ

/-- The loops meet at the puncture only. -/
theorem loop_one (s : Fin 2) : γ s 1 = γ 0 1 :=
  (hγ s).2.2.1.trans (hγ 0).2.2.1.symm

/-- **The circles of a diagram keep apart.** -/
theorem isCurveSystem_of_isLoopPair : IsCurveSystem H.alpha (upperCircles H) γ where
  alpha i := (H.circle_spec.2.1 i).1.isEmbedding
  beta j := (H.circle_spec.1 _).1.isEmbedding
  loop s := (hγ s).1
  alpha_disjoint := H.circle_spec.2.2.2
  beta_disjoint := fun _ _ h => H.circle_spec.2.2.1 fun e => h (Fin.cast_injective _ e)
  alpha_loop i s := by
    rw [(hγ s).2.1]
    exact ((H.arc_spec.1 s).2.2.2 i).symm
  loop_inter := by
    rw [(hγ 0).2.1, (hγ 1).2.1, (hγ 0).2.2.1]
    exact (H.arc_spec.2 _ _ zero_ne_one).subset

/-- All curves of the code are those of the diagram. -/
theorem curves_eq_of_isLoopPair :
    ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪ (⋃ j, range (upperCircles H j)) =
      H.alphaSet ∪ H.betaSet := by
  rw [hγ.union_eq, iUnion_range_upperCircles]

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w : H.Surface}

/-- **The base region of a code** is the region of the direction of the basepoint. -/
theorem baseRegion_eq_region
    (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w) :
    H.baseRegion = region univ (H.alphaSet ∪ H.betaSet) w := by
  set D := flatChart (c p₀)
  set Q := punctureChart H
  have hD : D.target = ball 0 1 := flatChart_target_eq h p₀
  have hQ : Q.target = ball 0 1 := punctureChart_target H
  have hp : D.symm 0 = H.puncture := by
    rw [flatChart_symm_zero h, h.1.2.1, (hγ 0).2.2.1]
  have hax : ∀ z ∈ ball (0 : ℂ) 1,
      (D.symm z ∈ range (γ 0) ↔ z.im = 0) ∧ (D.symm z ∈ range (γ 1) ↔ z.re = 0) := fun z hz => by
    have := (h.2.2.1 p₀).2.2 z hz
    rw [if_pos rfl, if_pos rfl] at this
    exact ⟨this.1, this.2.1⟩
  have hax' : ∀ z ∈ ball (0 : ℂ) 1,
      (Q.symm z ∈ range (H.arc 0) ↔ z.im = 0) ∧ (Q.symm z ∈ range (H.arc 1) ↔ z.re = 0) :=
    fun z hz => ⟨by simpa using mem_arc_iff H hz 0, by simpa using mem_arc_iff H hz 1⟩
  obtain ⟨ρ, hrad, hk⟩ := exists_keepsAxes (f := OpenPartialHomeomorph.refl H.Surface) hD hQ
    (mem_univ _) (hp.trans (punctureChart_symm_zero H).symm)
    (fun x _ => by rw [(hγ 0).2.1]; rfl) (fun x _ => by rw [(hγ 1).2.1]; rfl) hax hax'
  obtain ⟨e₁, e₂, h₁, h₂, hre, him⟩ := hk.exists_signs
  set T := transitionMap (OpenPartialHomeomorph.refl H.Surface) D Q
  obtain ⟨rfl, rfl⟩ := signs_eq_one hD hQ hk.pos h₁ h₂ hre him
    (η := fun s t => γ s (Circle.exp (2 * Real.pi * -t)))
    (fun s => loop_startsAlong h (hγ s).1 (loop_one hγ s)) fun s => by
      filter_upwards [(hγ s).2.2.2] with t ⟨r', hr', he'⟩
      refine ⟨r', hr', he'.trans ?_⟩
      rw [show Complex.I ^ (s.val : ZMod 4).val = FloerAnalysis.Cells.dir (s.val : ZMod 4) from rfl,
        punctureChart_symm_dir H hr'.1.le]
      fin_cases s <;> rfl
  -- so the two first quarters share a point
  obtain ⟨z, hz, hzρ⟩ := exists_mem_sector_ball (0 : ZMod 4) hk.pos
  set x := D.symm z
  have hxQ : x ∈ Q.symm '' sector (0 : ZMod 4) := by
    have := mem_sector_of_signs (Or.inl rfl) hre him hz hzρ
      (mem_ball_zero_iff.1 (hrad.transitionMap_mem hQ hzρ))
    rw [show halfTurn 1 = 0 by simp [halfTurn], add_zero] at this
    exact ⟨_, this, hrad.symm_transitionMap hzρ⟩
  have hxw : x ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w := by
    have := h.2.2.2.2.2.2.1 (mem_image_of_mem _ hz)
    rwa [curves_eq_of_isLoopPair hγ, region, ← compl_eq_univ_sdiff] at this
  have hcorner : IsPreconnected (Q.symm '' sector (0 : ZMod 4)) :=
    (Manifold3.convex_sector _).isPreconnected.image _
      (Q.continuousOn_symm.mono (hQ.symm ▸ Manifold3.sector_subset_ball _))
  have hray : H.baseRay ⊆ Q.symm '' sector (0 : ZMod 4) := by
    rintro _ ⟨s, hs, rfl⟩
    refine (mem_punctureCorner_iff H 0).2 ⟨s, hs, 0, ?_, by simp [NiceCode.polar]⟩
    push_cast
    rw [show (0 : ℝ) * (Real.pi / 2) = ((0 : ℕ) : ℝ) * (Real.pi / 2) by norm_num,
      show ((0 : ℝ) + 1) * (Real.pi / 2) = ((1 : ℕ) : ℝ) * (Real.pi / 2) by norm_num,
      angleMap_quarter H (Nat.zero_le 4), angleMap_quarter H (by norm_num : 1 ≤ 4)]
    simp only [endAngle]
    exact ⟨(H.angle_spec.2 0).2, by linarith [(H.angle_spec.2 3).1]⟩
  have hin : ∀ y ∈ Q.symm '' sector (0 : ZMod 4),
      y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w := fun y hy => by
    rw [connectedComponentIn_eq hxw]
    exact hcorner.subset_connectedComponentIn hxQ
      (fun v hv => (punctureCorner_subset H 0 hv).2) hy
  ext y
  simp only [AnalyticBorderedDiagram.baseRegion, mem_iUnion, region, ← compl_eq_univ_sdiff]
  constructor
  · rintro ⟨b, hb, hy⟩
    rwa [connectedComponentIn_eq (hin b (hray hb))]
  · intro hy
    have hb : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay := ⟨1 / 2, by norm_num, rfl⟩
    exact ⟨_, hb, by rwa [← connectedComponentIn_eq (hin _ (hray hb))]⟩

/-- **Two codes of one diagram agree.** -/
theorem exists_isCodeEmbedding_of_same
    (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)
    {m' : ℕ} {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
    {low' : Fin m' → Fin H.alphaCount ⊕ Fin 2} {up' : Fin m' → Fin (H.alphaCount + 1)}
    {P' : Finset (Fin m' × ZMod 4)} {pt' : Fin m' → H.Surface}
    {c' : Fin m' → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w' : H.Surface}
    (h' : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀' edge' low' up' P' pt' c' w') :
    ∃ ι r, IsCodeEmbedding p₀ edge low up P p₀' edge' low' up' P' ι r id id := by
  have hf : IsCurveEmbedding (OpenPartialHomeomorph.refl H.Surface) H.alpha (upperCircles H) γ
      H.alpha (upperCircles H) γ id id :=
    { subset_source := subset_univ _
      positive := fun y => by
        rw [OpenPartialHomeomorph.refl_trans]
        exact FloerAnalysis.CodeOrientation.isPositive_chartAt y
      alpha_image := fun i => by simp
      beta_image := fun j => by simp
      loop_eq := fun s u => rfl
      low_injective := injective_id
      up_injective := injective_id
      further_alpha := fun i hi => absurd ⟨i, rfl⟩ hi
      further_beta := fun j hj => absurd ⟨j, rfl⟩ hj
      alpha_meet := fun i hi => absurd ⟨i, rfl⟩ hi
      beta_meet := fun j hj => absurd ⟨j, rfl⟩ hj }
  have hsys := isCurveSystem_of_isLoopPair hγ
  have hr : region univ (H.alphaSet ∪ H.betaSet) w' = region univ (H.alphaSet ∪ H.betaSet) w :=
    (baseRegion_eq_region hγ h').symm.trans (baseRegion_eq_region hγ h)
  refine exists_isCodeEmbedding hf h h' hsys hsys (loop_one hγ 1) (fun y _ _ => ?_)
    fun y _ hy => absurd (mem_univ y) hy
  rw [curves_eq_of_isLoopPair hγ, hr]
  rfl

end FloerTheory.BorderedUniqueness.Stabilised

end
