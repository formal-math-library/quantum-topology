/-
Framed graphs whose ends are transversal to the boundary.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.MoveArc
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Normal
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Ends transversal to the boundary

The framing of a framed graph is tangent to the boundary, but an arc that ends there may do so
along the boundary.  Then it is pushed off the boundary near this end, which is an isotopy.

## Main results

* `FurtherTheory.GraphHQFT.FramedGraph.exists_isotopic_transversal`: every framed graph whose
  framing is a smooth field is isotopic to one with ends transversal to the boundary.
-/

open Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {Ω : FramedGraph W ι κ} {r : ι} {b : ℝ → W.W}

/-- Transversality to the framing can be seen in any chart. -/
theorem linearIndependent_of_chart {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) b (Icc 0 1) τ) {x₀ : W.W}
    (hx : b τ ∈ (extChartAt (𝓡∂ (2 + 1)) x₀).source) {w : TangentSpace (𝓡∂ (2 + 1)) (b τ)}
    (h : LinearIndependent ℝ ![derivWithin (fun t => extChartAt (𝓡∂ (2 + 1)) x₀ (b t)) (Icc 0 1) τ,
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (extChartAt (𝓡∂ (2 + 1)) x₀) (b τ)
        w]) : LinearIndependent ℝ ![arcDeriv b τ, w] := by
  have hφ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (extChartAt (𝓡∂ (2 + 1)) x₀) (b τ) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hx)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) τ :=
    (uniqueDiffOn_Icc zero_lt_one τ hτ).uniqueMDiffWithinAt
  have h₁ := mfderiv_comp_mfderivWithin τ hφ hb hu
  rw [mfderivWithin_eq_fderivWithin] at h₁
  let D : TangentSpace (𝓡∂ (2 + 1)) (b τ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (extChartAt (𝓡∂ (2 + 1)) x₀) (b τ)
  have h₂ : D (arcDeriv b τ) =
      derivWithin (fun t => extChartAt (𝓡∂ (2 + 1)) x₀ (b t)) (Icc 0 1) τ :=
    (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1) h₁).symm
  refine LinearIndependent.of_comp D.toLinearMap ?_
  rw [← h₂] at h
  exact (funext fun i => by fin_cases i <;> rfl : D ∘ ![arcDeriv b τ, w] = ![D (arcDeriv b τ), D w])
    ▸ h

/-- A continuous field, read in a chart, is continuous. -/
theorem continuousAt_chart {V : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x}
    (hV : Continuous fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W)) (x₀ : W.W) :
    ContinuousAt (fun x => (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (extChartAt (𝓡∂ (2 + 1)) x₀) x (V x) : EuclideanSpace ℝ (Fin (2 + 1)))) x₀ := by
  refine ((FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin (2 + 1))) _).1
    (hV.continuousAt (x := x₀))).2.congr ?_
  filter_upwards [(chartAt (EuclideanHalfSpace (2 + 1)) x₀).open_source.mem_nhds
    (mem_chart_source _ x₀)] with x hx
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx]
  have h := Bundle.Trivialization.coe_linearMapAt_of_mem (R := ℝ) (trivializationAt
    (EuclideanSpace ℝ (Fin (2 + 1))) (TangentSpace (𝓡∂ (2 + 1)) (M := W.W)) x₀) hx
  exact (congrFun h (V x)).symm

/-- Two vectors near linearly independent ones are linearly independent. -/
theorem eventually_linearIndependent {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter X} {f g : X → E} {v w : E} (hf : Tendsto f l (𝓝 v)) (hg : Tendsto g l (𝓝 w))
    (h : LinearIndependent ℝ ![v, w]) : ∀ᶠ x in l, LinearIndependent ℝ ![f x, g x] := by
  have h₁ : Tendsto (fun x => ![f x, g x]) l (𝓝 ![v, w]) :=
    tendsto_pi_nhds.2 fun i => by fin_cases i <;> assumption
  exact h₁ (isOpen_setOfPred_linearIndependent.mem_nhds h)

/-- A small smooth function on the unit interval that grows from one end and vanishes away from
it. -/
theorem exists_rise {τ₀ δ : ℝ} (hτ₀ : τ₀ = 0 ∨ τ₀ = 1) (hδ : 0 < δ) : ∃ η : ℝ → ℝ,
    ContDiff ℝ ∞ η ∧ (∀ τ ∈ Icc (0 : ℝ) 1, η τ ∈ Icc 0 δ) ∧
      (∀ τ, δ ≤ |τ - τ₀| → η τ = 0) ∧ η τ₀ = 0 ∧ deriv η τ₀ ≠ 0 := by
  let f : ContDiffBump τ₀ := ⟨δ / 2, δ, by linarith, by linarith⟩
  have hf : ∀ τ, δ ≤ |τ - τ₀| → f τ = 0 := fun τ h => f.zero_of_le_dist (by rwa [Real.dist_eq])
  have hd : HasDerivAt (fun τ => (1 - 2 * τ₀) * (τ - τ₀) * f τ) (1 - 2 * τ₀) τ₀ := by
    have h₁ : HasDerivAt (fun τ => (1 - 2 * τ₀) * (τ - τ₀)) (1 - 2 * τ₀) τ₀ := by
      simpa using ((hasDerivAt_id τ₀).sub_const τ₀).const_mul (1 - 2 * τ₀)
    have h₂ := h₁.mul (f.contDiff (n := 1)).differentiable_one.differentiableAt.hasDerivAt
    have h₃ : f τ₀ = 1 := f.one_of_mem_closedBall (by simp [f]; linarith)
    rw [h₃, sub_self, mul_zero, zero_mul, add_zero, mul_one] at h₂
    exact h₂
  refine ⟨fun τ => (1 - 2 * τ₀) * (τ - τ₀) * f τ, ?_, fun τ hτ => ?_, fun τ h => ?_, by simp, ?_⟩
  · exact (by fun_prop : ContDiff ℝ ∞ fun τ => (1 - 2 * τ₀) * (τ - τ₀)).mul f.contDiff
  · have h : (1 - 2 * τ₀) * (τ - τ₀) = |τ - τ₀| := by
      rcases hτ₀ with rfl | rfl
      · rw [sub_zero, abs_of_nonneg hτ.1]
        ring
      · rw [abs_of_nonpos (by linarith [hτ.2])]
        ring
    dsimp only
    rw [h]
    refine ⟨mul_nonneg (abs_nonneg _) f.nonneg, ?_⟩
    rcases le_total δ |τ - τ₀| with h' | h'
    · rw [hf τ h', mul_zero]
      exact hδ.le
    · exact (mul_le_of_le_one_right (abs_nonneg _) f.le_one).trans h'
  · simp [hf τ h]
  · rw [hd.deriv]
    rcases hτ₀ with rfl | rfl <;> norm_num

/-- The direction from the boundary of the half-space into it. -/
def inwardVector : EuclideanSpace ℝ (Fin (2 + 1)) :=
  EuclideanSpace.single 0 1

theorem inwardVector_zero : inwardVector 0 = 1 := by
  simp [inwardVector]

/-- If an arc starts along the boundary, it can be pushed off the boundary near this end. -/
theorem exists_push {τ₀ : ℝ} (hτ₀ : τ₀ = 0 ∨ τ₀ = 1)
    (hb : Ω.arc r τ₀ ∈ (𝓡∂ (2 + 1)).boundary W.W)
    {O : Set W.W} (hO : IsOpen O) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) (hδ₂' : δ₂ ≤ 1)
    (hOs : O ⊆ (extChartAt (𝓡∂ (2 + 1)) (Ω.arc r τ₀)).source)
    (hOr : ∀ r' ≠ r, ∀ τ ∈ Icc (0 : ℝ) 1, Ω.arc r' τ ∉ O)
    (hOc : ∀ c, ∀ q ∈ couponSquare, Ω.coupon c q ∉ O)
    (hOa : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ → Ω.arc r τ ∈ O)
    (hl : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ → ∀ x ∈ O, ∀ c : ℝ, LinearIndependent ℝ
      ![derivWithin (fun t => extChartAt (𝓡∂ (2 + 1)) (Ω.arc r τ₀) (Ω.arc r t)) (Icc 0 1) τ +
        c • inwardVector,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
          (extChartAt (𝓡∂ (2 + 1)) (Ω.arc r τ₀)) x (Ω.framing x)])
    {v : EuclideanSpace ℝ (Fin (2 + 1))} (hv : v 0 = 0)
    (hp : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ → 0 < inner ℝ v
      (derivWithin (fun t => extChartAt (𝓡∂ (2 + 1)) (Ω.arc r τ₀) (Ω.arc r t)) (Icc 0 1) τ)) :
    ∃ b : ℝ → ℝ → W.W, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × ℝ => b p.1 p.2)
        (Icc 0 1 ×ˢ Icc 0 1) ∧ EqOn (b 0) (Ω.arc r) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, Ω.FitsAs r (b u)) ∧ (∀ u, b u τ₀ = Ω.arc r τ₀) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, δ₂ ≤ |τ - τ₀| → b 1 τ = Ω.arc r τ) ∧
          chartCoords (arcDeriv (b 1) τ₀) 0 ≠ chartCoords (arcDeriv (Ω.arc r) τ₀) 0 := by
  classical
  have hI : τ₀ ∈ Icc (0 : ℝ) 1 := by rcases hτ₀ with rfl | rfl <;> simp
  set a := Ω.arc r with ha
  set x₀ := a τ₀ with hx₀
  set φ := extChartAt (𝓡∂ (2 + 1)) x₀ with hφ
  have hac : ContinuousOn a (Icc 0 1) := (Ω.contMDiffOn_arc r).continuousOn
  have hxO : x₀ ∈ O := hOa τ₀ hI (by simpa)
  -- the part of the neighbourhood that contains only the beginning of the arc
  set N : Set W.W := O ∩ (a '' (Icc 0 1 ∩ {τ | δ₂ / 2 ≤ |τ - τ₀|}))ᶜ with hN
  have hNo : IsOpen N := by
    refine hO.inter (IsCompact.isClosed ?_).isOpen_compl
    exact (isCompact_Icc.inter_right (isClosed_le continuous_const
      (by fun_prop))).image_of_continuousOn (hac.mono inter_subset_left)
  have hxN : x₀ ∈ N := by
    refine ⟨hxO, fun ⟨τ, hτ, h⟩ => ?_⟩
    have h' := (Ω.arc_injective r r τ hτ.1 τ₀ hI h).2
    have h'' : δ₂ / 2 ≤ |τ - τ₀| := hτ.2
    rw [h', sub_self, abs_zero] at h''
    linarith
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ y ∈ range (𝓡∂ (2 + 1)), dist y (φ x₀) < ε →
      y ∈ φ.target ∧ φ.symm y ∈ N := by
    have h₁ : ∀ᶠ y in 𝓝[range (𝓡∂ (2 + 1))] (φ x₀), y ∈ φ.target ∧ φ.symm y ∈ N := by
      have h₀ : ∀ᶠ y in 𝓝[range (𝓡∂ (2 + 1))] (φ x₀), y ∈ φ.target :=
        extChartAt_target_mem_nhdsWithin x₀
      refine h₀.and (((continuousAt_extChartAt_symm (I := 𝓡∂ (2 + 1)) x₀).eventually ?_).filter_mono
        nhdsWithin_le_nhds)
      rw [(extChartAt (𝓡∂ (2 + 1)) x₀).left_inv (mem_extChartAt_source x₀)]
      exact hNo.eventually_mem hxN
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h₁)
    exact ⟨ε, hε, fun y hy h' => h h' hy⟩
  have hαc : ContinuousWithinAt (fun t => φ (a t)) (Icc 0 1) τ₀ :=
    (continuousAt_extChartAt (I := 𝓡∂ (2 + 1)) x₀).comp_continuousWithinAt (hac τ₀ hI)
  obtain ⟨δ, hδ, hδ', hδε, hδα⟩ : ∃ δ > 0, δ ≤ δ₂ / 2 ∧ δ ≤ ε / 2 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ → dist (φ (a τ)) (φ x₀) < ε / 2 := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      (hαc.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
    refine ⟨min δ (min (δ₂ / 2) (ε / 2)), by positivity, ?_, ?_, fun τ hτ h' => h ?_ hτ⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [Real.dist_eq]
      exact h'.trans_le (min_le_left _ _)
  obtain ⟨η, hη, hη₁, hη₂, hη₀, hη'⟩ := exists_rise hτ₀ hδ
  have hdist : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ → ∀ u ∈ Icc (0 : ℝ) 1,
      dist (φ (a τ) + (u * η τ) • inwardVector) (φ x₀) < ε := by
    intro τ hτ h u hu
    have h₁ : dist (φ (a τ) + (u * η τ) • inwardVector) (φ (a τ)) ≤ ε / 2 := by
      rw [dist_self_add_left, norm_smul, inwardVector, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1 (hη₁ τ hτ).1)]
      exact ((mul_le_of_le_one_left (hη₁ τ hτ).1 hu.2).trans (hη₁ τ hτ).2).trans hδε
    have h₂ := dist_triangle (φ (a τ) + (u * η τ) • inwardVector) (φ (a τ)) (φ x₀)
    linarith [hδα τ hτ h]
  have hrange : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      φ (a τ) + (u * η τ) • inwardVector ∈ range (𝓡∂ (2 + 1)) := by
    intro τ hτ u hu
    rw [range_modelWithCornersEuclideanHalfSpace]
    have h₁ := Manifold.zero_le_extChartAt_apply_zero (m := 2 + 1) x₀ (a τ)
    have h₂ := mul_nonneg hu.1 (hη₁ τ hτ).1
    change 0 ≤ (φ (a τ) + (u * η τ) • inwardVector : EuclideanSpace ℝ (Fin (2 + 1))) 0
    rw [PiLp.add_apply, PiLp.smul_apply, inwardVector_zero, smul_eq_mul, mul_one]
    exact add_nonneg h₁ h₂
  -- the pushed arc
  let b : ℝ → ℝ → W.W := fun u τ => if |τ - τ₀| < δ₂ / 2 then
    φ.symm (φ (a τ) + (u * η τ) • inwardVector) else a τ
  have hba : ∀ u, ∀ τ ∈ Icc (0 : ℝ) 1, δ ≤ |τ - τ₀| → b u τ = a τ := by
    intro u τ hτ h
    unfold b
    split_ifs with h'
    · rw [hη₂ τ h, mul_zero, zero_smul, add_zero, φ.left_inv (hOs (hOa τ hτ (by linarith)))]
    · rfl
  have hbφ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ →
      φ (a τ) + (u * η τ) • inwardVector ∈ φ.target ∧
        b u τ = φ.symm (φ (a τ) + (u * η τ) • inwardVector) := by
    intro u hu τ hτ h
    rcases lt_or_ge |τ - τ₀| δ with h' | h'
    · exact ⟨(hεN _ (hrange τ hτ u hu) (hdist τ hτ h' u hu)).1, if_pos (by linarith)⟩
    · rw [hba u τ hτ h', hη₂ τ h', mul_zero, zero_smul, add_zero, φ.left_inv (hOs (hOa τ hτ h))]
      exact ⟨φ.map_source (hOs (hOa τ hτ h)), rfl⟩
  have hbφ' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ →
      φ (b u τ) = φ (a τ) + (u * η τ) • inwardVector := fun u hu τ hτ h => by
    rw [(hbφ u hu τ hτ h).2, φ.right_inv (hbφ u hu τ hτ h).1]
  have hbO : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ → b u τ ∈ O := by
    intro u hu τ hτ h
    rcases lt_or_ge |τ - τ₀| δ with h' | h'
    · rw [(hbφ u hu τ hτ h).2]
      exact (hεN _ (hrange τ hτ u hu) (hdist τ hτ h' u hu)).2.1
    · exact hba u τ hτ h' ▸ hOa τ hτ h
  have hα : ContDiffOn ℝ ∞ (fun t => φ (a t)) (Icc 0 1 ∩ Metric.ball τ₀ δ₂) := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (contMDiffOn_extChartAt (x := x₀)).comp ((Ω.contMDiffOn_arc r).mono inter_subset_left)
      fun τ hτ => ?_
    rw [← extChartAt_source (𝓡∂ (2 + 1))]
    exact hOs (hOa τ hτ.1 (by simpa [Real.dist_eq] using hτ.2))
  have hbs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × ℝ => b p.1 p.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    intro p hp
    rcases lt_or_ge |p.2 - τ₀| δ₂ with h | h
    · have h₁ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ (a p.2) + (p.1 * η p.2) • inwardVector)
          (Icc 0 1 ×ˢ (Icc 0 1 ∩ Metric.ball τ₀ δ₂)) := by
        refine (hα.comp contDiff_snd.contDiffOn fun p hp => hp.2).add ?_
        exact (contDiff_fst.mul (hη.comp contDiff_snd)).contDiffOn.smul contDiffOn_const
      have h₂ := (contMDiffOn_extChartAt_symm (I := 𝓡∂ (2 + 1)) (n := ∞) x₀).comp h₁.contMDiffOn
        fun p hp => (hbφ p.1 hp.1 p.2 hp.2.1 (by simpa [Real.dist_eq] using hp.2.2)).1
      have h₃ : Icc 0 1 ×ˢ (Icc 0 1 ∩ Metric.ball τ₀ δ₂) ∈ 𝓝[Icc 0 1 ×ˢ Icc 0 1] p := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (continuousAt_snd.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (x := p.2) h))]
          with q hq hq' using ⟨hq.1, hq.2, hq'⟩
      refine ((h₂ p ⟨hp.1, hp.2, by simpa [Real.dist_eq] using h⟩).mono_of_mem_nhdsWithin
        h₃).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [h₃] with q hq
        exact (hbφ q.1 hq.1 q.2 hq.2.1 (by simpa [Real.dist_eq] using hq.2.2)).2
      · exact (hbφ p.1 hp.1 p.2 hp.2 h).2
    · have h₁ : {q : ℝ × ℝ | δ < |q.2 - τ₀|} ∈ 𝓝 p :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds (show δ < |p.2 - τ₀| by linarith)
      refine ((Ω.contMDiffOn_arc r).comp (t := Icc 0 1) (f := fun p : ℝ × ℝ => p.2)
        contDiff_snd.contMDiff.contMDiffOn (fun q hq => hq.2) p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h₁] with q hq hq'
        exact hba q.1 q.2 hq.2 hq'.le
      · exact hba p.1 p.2 hp.2 (by linarith)
  have hbs' : ∀ u ∈ Icc (0 : ℝ) 1, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (b u) (Icc 0 1) := fun u hu =>
    hbs.comp (f := fun τ => (u, τ))
      (by fun_prop : ContDiff ℝ ∞ fun τ : ℝ => (u, τ)).contMDiff.contMDiffOn fun τ hτ => ⟨hu, hτ⟩
  have hb₀ : ∀ u, b u τ₀ = x₀ := fun u => by
    unfold b
    rw [sub_self, abs_zero, if_pos (by linarith), hη₀, mul_zero, zero_smul, add_zero]
    exact extChartAt_to_inv x₀
  have had : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ → HasDerivWithinAt (fun t => φ (a t))
      (derivWithin (fun t => φ (a t)) (Icc 0 1) τ) (Icc 0 1) τ := fun τ hτ h =>
    ((hα.differentiableOn (by simp) τ ⟨hτ, h⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds h))).hasDerivWithinAt
  have hbd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ →
      derivWithin (fun t => φ (b u t)) (Icc 0 1) τ =
        derivWithin (fun t => φ (a t)) (Icc 0 1) τ + (u * deriv η τ) • inwardVector := by
    intro u hu τ hτ h
    have h₀ : Icc 0 1 ∩ Metric.ball τ₀ δ₂ ∈ 𝓝[Icc 0 1] τ :=
      inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds h)
    have h₂ : HasDerivWithinAt (fun t => (u * η t) • inwardVector)
        ((u * deriv η τ) • inwardVector) (Icc 0 1) τ :=
      (((hη.differentiable (by simp) τ).hasDerivAt.const_mul u).smul_const _).hasDerivWithinAt
    rw [Filter.EventuallyEq.derivWithin_eq (f := fun t => φ (a t) + (u * η t) • inwardVector)
      (by filter_upwards [h₀] with t ht using hbφ' u hu t ht.1 ht.2) (hbφ' u hu τ hτ h)]
    exact ((had τ hτ h).add h₂).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  have hA : ∀ τ, |τ - τ₀| ≤ δ₂ / 2 → |τ - τ₀| < δ₂ := fun τ h => by linarith
  have hA' : ∀ τ, τ = 0 ∨ τ = 1 → |τ - τ₀| < δ₂ → τ = τ₀ := by
    intro τ h h'
    rcases hτ₀ with rfl | rfl <;> rcases h with rfl | rfl <;> simp at h' ⊢ <;> linarith
  have hbi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ →
      b u τ ∈ (𝓡∂ (2 + 1)).boundary W.W → τ = τ₀ := by
    intro u hu τ hτ h h'
    have h₁ := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (hOs (hbO u hu τ hτ h))).1 h'
    change φ (b u τ) 0 = 0 at h₁
    rw [hbφ' u hu τ hτ h, PiLp.add_apply, PiLp.smul_apply, inwardVector_zero, smul_eq_mul, mul_one]
      at h₁
    have h₂ := Manifold.zero_le_extChartAt_apply_zero (m := 2 + 1) x₀ (a τ)
    have h₃ := mul_nonneg hu.1 (hη₁ τ hτ).1
    have h₄ : a τ ∈ (𝓡∂ (2 + 1)).boundary W.W :=
      (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (hOs (hOa τ hτ h))).2 (by linarith)
    exact hA' τ ((Ω.arc_mem_boundary_iff r τ hτ).1 h₄).1 h
  refine ⟨b, hbs, fun τ hτ => ?_, fun u hu =>
    FitsAs.of_local (A := {τ | |τ - τ₀| ≤ δ₂ / 2}) (N := N) (isClosed_le (by fun_prop)
      continuous_const) ?_ (fun τ hτ h => ?_) (fun τ hτ => ?_) (fun τ hτ h => ?_)
      (fun r' hr' τ hτ h => hOr r' hr' τ hτ h.1) ?_ (fun τ hτ c q hq h => ?_) (fun τ hτ => ?_)
      (fun τ hτ h => ?_) (fun τ hτ => ?_) (fun τ hτ h => ?_), hb₀, fun τ hτ h => ?_, ?_⟩
  · rcases lt_or_ge |τ - τ₀| δ₂ with h | h
    · rw [(hbφ 0 (by simp) τ hτ h).2, zero_mul, zero_smul, add_zero, φ.left_inv (hOs (hOa τ hτ h))]
    · exact hba 0 τ hτ (by linarith)
  · exact hbs' u hu
  · exact hba u τ hτ (hδ'.trans (not_le.1 h).le)
  · rcases lt_or_ge |τ - τ₀| δ with h | h
    · rw [(hbφ u hu τ hτ (by linarith)).2]
      exact .inr (hεN _ (hrange τ hτ u hu) (hdist τ hτ h u hu)).2
    · exact .inl (hba u τ hτ h)
  · by_contra h'
    exact h.2 ⟨τ, ⟨hτ, show δ₂ / 2 ≤ |τ - τ₀| from (lt_of_not_ge h').le⟩, rfl⟩
  · have hm : StrictMonoOn (fun t => inner ℝ v (φ (a t))) (Icc 0 1 ∩ Metric.ball τ₀ δ₂) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos
        (f' := fun τ => inner ℝ v (derivWithin (fun t => φ (a t)) (Icc 0 1) τ))
        ((convex_Icc 0 1).inter (convex_ball _ _)) (continuousOn_const.inner hα.continuousOn)
        (fun τ hτ => ?_) fun τ hτ => ?_
      · exact ((innerSL ℝ v).hasFDerivAt.comp_hasDerivWithinAt τ (had τ (interior_subset hτ).1
          (interior_subset hτ).2)).mono (interior_subset.trans inter_subset_left)
      · exact hp τ (interior_subset hτ).1 (interior_subset hτ).2
    have h₁ : ∀ τ ∈ {τ | |τ - τ₀| ≤ δ₂ / 2} ∩ Icc (0 : ℝ) 1,
        inner ℝ v (φ (b u τ)) = inner ℝ v (φ (a τ)) := by
      intro τ hτ
      rw [hbφ' u hu τ hτ.2 (hA τ hτ.1), inner_add_right, inner_smul_right, inwardVector,
        EuclideanSpace.inner_single_right]
      simp [hv]
    exact fun τ hτ τ' hτ' he => hm.injOn ⟨hτ.2, hA τ hτ.1⟩ ⟨hτ'.2, hA τ' hτ'.1⟩
      ((h₁ τ hτ).symm.trans ((congrArg (fun x => inner ℝ v (φ x)) he).trans (h₁ τ' hτ')))
  · exact (hOc c q hq (h ▸ hbO u hu τ hτ.2 (hA τ hτ.1))).elim
  · refine ⟨fun h => ⟨hbi u hu τ hτ.2 (hA τ hτ.1) h ▸ hτ₀, fun c ⟨q, hq, h'⟩ =>
      hOc c q hq (h' ▸ hbO u hu τ hτ.2 (hA τ hτ.1))⟩, fun h => ?_⟩
    have h₁ : τ = τ₀ := hA' τ h.1 (hA τ hτ.1)
    rw [h₁, hb₀]
    exact hb
  · have h₁ : b u τ ∈ (𝓡∂ (2 + 1)).boundary W.W := W.range_union ▸
      h.imp (fun h => image_subset_range _ _ h) fun h => image_subset_range _ _ h
    rw [hbi u hu τ hτ.2 (hA τ hτ.1) h₁, hb₀] at h
    exact Ω.arc_notMem_boundaryPoints r τ₀ hI h
  · refine linearIndependent_of_chart hτ.2 ?_ (hOs (hbO u hu τ hτ.2 (hA τ hτ.1))) ?_
    · exact (hbs' u hu τ hτ.2).mdifferentiableWithinAt (by simp)
    · rw [hbd u hu τ hτ.2 (hA τ hτ.1)]
      exact hl τ hτ.2 (hA τ hτ.1) _ (hbO u hu τ hτ.2 (hA τ hτ.1)) _
  · have h₁ : ∀ x, x = x₀ → chartCoords (Ω.framing x) 0 = 0 := by
      rintro _ rfl
      exact Ω.framing_tangent r τ₀ hI hb
    exact h₁ _ ((hbi u hu τ hτ.2 (hA τ hτ.1) h) ▸ hb₀ u)
  · exact hba 1 τ hτ (by linarith)
  · have h₁ : chartCoords (arcDeriv (b 1) τ₀) = derivWithin (fun t => φ (b 1 t)) (Icc 0 1) τ₀ := by
      refine (Manifold.mfderivWithin_path_apply_one
        ((hbs' 1 (by simp) τ₀ hI).mdifferentiableWithinAt (by simp))).trans ?_
      rw [hb₀ 1]
      rfl
    have h₂ : chartCoords (arcDeriv a τ₀) = derivWithin (fun t => φ (a t)) (Icc 0 1) τ₀ :=
      Manifold.mfderivWithin_path_apply_one
        ((Ω.contMDiffOn_arc r τ₀ hI).mdifferentiableWithinAt (by simp))
    rw [h₁, h₂, hbd 1 (by simp) τ₀ hI (by simpa), PiLp.add_apply, PiLp.smul_apply,
      inwardVector_zero]
    simpa using hη'

/-- An arc can be moved near an end on the boundary so that the end becomes transversal to it. -/
theorem exists_isotopic_transversalEnd [Finite ι] [Finite κ] (hΩ : IsTangentField Ω.framing) (r : ι)
    {τ₀ : ℝ} (hτ₀ : τ₀ = 0 ∨ τ₀ = 1) (hb : Ω.arc r τ₀ ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    ∃ Ω' : FramedGraph W ι κ, Ω.Isotopic Ω' ∧ Ω'.framing = Ω.framing ∧ Ω'.coupon = Ω.coupon ∧
      (∀ r' ≠ r, Ω'.arc r' = Ω.arc r') ∧ Ω'.arc r τ₀ = Ω.arc r τ₀ ∧
        (∀ᶠ τ in 𝓝 (1 - τ₀), τ ∈ Icc (0 : ℝ) 1 → Ω'.arc r τ = Ω.arc r τ) ∧
          chartCoords (arcDeriv (Ω'.arc r) τ₀) 0 ≠ 0 := by
  classical
  have hI : τ₀ ∈ Icc (0 : ℝ) 1 := by rcases hτ₀ with rfl | rfl <;> simp
  by_cases hv : chartCoords (arcDeriv (Ω.arc r) τ₀) 0 ≠ 0
  · exact ⟨Ω, .refl, rfl, rfl, fun _ _ => rfl, rfl, .of_forall fun _ _ => rfl, hv⟩
  rw [not_not] at hv
  set a := Ω.arc r with ha
  set x₀ := a τ₀ with hx₀
  have hV : Continuous fun x => (⟨x, Ω.framing x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W) :=
    hΩ.contMDiff.continuous
  set φ := extChartAt (𝓡∂ (2 + 1)) x₀ with hφ
  -- the point is on no other stratum
  set K : Set W.W := (⋃ r' ∈ {r' | r' ≠ r}, Ω.arc r' '' Icc 0 1) ∪ ⋃ c, Ω.coupon c '' couponSquare
    with hK
  have hKc : IsClosed K := by
    refine IsClosed.union ((toFinite _).isClosed_biUnion fun r' _ => ?_)
      (isClosed_iUnion_of_finite fun c => ?_)
    · exact (isCompact_Icc.image_of_continuousOn (Ω.contMDiffOn_arc r').continuousOn).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (Ω.contMDiffOn_coupon c).continuousOn).isClosed
  have hxK : x₀ ∉ K := by
    rintro (h | h)
    · simp only [mem_iUnion, mem_image] at h
      obtain ⟨r', hr', τ, hτ, h⟩ := h
      exact hr' (Ω.arc_injective r' r τ hτ τ₀ hI h).1
    · exact (mem_iUnion.1 h).elim ((Ω.arc_mem_boundary_iff r τ₀ hI).1 hb).2
  -- the arc in the chart
  have hac : ContinuousOn a (Icc 0 1) := (Ω.contMDiffOn_arc r).continuousOn
  obtain ⟨δ₀, hδ₀, hS⟩ : ∃ δ₀ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₀ → a τ ∈ φ.source := by
    have h := (hac τ₀ hI).eventually (extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) x₀)
    obtain ⟨δ₀, hδ₀, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
    exact ⟨δ₀, hδ₀, fun τ hτ h' => h (by rwa [Real.dist_eq]) hτ⟩
  set S : Set ℝ := Icc 0 1 ∩ Metric.ball τ₀ δ₀ with hSd
  have hSs : ∀ τ ∈ S, a τ ∈ φ.source := fun τ hτ =>
    hS τ hτ.1 (by simpa [Real.dist_eq] using hτ.2)
  have hα : ContDiffOn ℝ ∞ (fun t => φ (a t)) S := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_extChartAt (x := x₀)).comp ((Ω.contMDiffOn_arc r).mono inter_subset_left)
      fun τ hτ => by simpa [hφ] using hSs τ hτ
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).inter Metric.isOpen_ball
  have hτS : τ₀ ∈ S := ⟨hI, Metric.mem_ball_self hδ₀⟩
  have hα' : ContinuousWithinAt (derivWithin (fun t => φ (a t)) (Icc 0 1)) (Icc 0 1) τ₀ := by
    have h := hα.continuousOn_derivWithin hSu (by simp) τ₀ hτS
    have h' : ContinuousWithinAt (derivWithin (fun t => φ (a t)) S) (Icc 0 1) τ₀ :=
      h.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hδ₀))
    refine h'.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hδ₀)] with τ hτ
      exact (derivWithin_inter (Metric.isOpen_ball.mem_nhds hτ)).symm
    · exact (derivWithin_inter (Metric.ball_mem_nhds τ₀ hδ₀)).symm
  -- directions along the boundary
  set v : EuclideanSpace ℝ (Fin (2 + 1)) := chartCoords (arcDeriv a τ₀) with hvd
  set w : EuclideanSpace ℝ (Fin (2 + 1)) := chartCoords (Ω.framing x₀) with hwd
  have hdv : derivWithin (fun t => φ (a t)) (Icc 0 1) τ₀ = v :=
    (Manifold.mfderivWithin_path_apply_one
      ((Ω.contMDiffOn_arc r τ₀ hI).mdifferentiableWithinAt (by simp))).symm
  have hw : w 0 = 0 := hΩ.apply_zero x₀ hb
  have hvw : LinearIndependent ℝ ![v, w] := Ω.linearIndependent_arc r τ₀ hI
  let T : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    .id ℝ _ - (EuclideanSpace.proj (0 : Fin (2 + 1))).smulRight inwardVector
  have hT : ∀ y : EuclideanSpace ℝ (Fin (2 + 1)), T y = y - y 0 • inwardVector := fun y => rfl
  have hTe : ∀ (y : EuclideanSpace ℝ (Fin (2 + 1))) (c : ℝ), T (y + c • inwardVector) = T y := by
    intro y c
    simp [hT, inwardVector_zero]
    module
  have hLI : ∀ᶠ p in 𝓝[Icc 0 1] τ₀ ×ˢ 𝓝 x₀, LinearIndependent ℝ
      ![T (derivWithin (fun t => φ (a t)) (Icc 0 1) p.1),
        T (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) φ p.2 (Ω.framing p.2))] := by
    have h₃ : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) φ x₀ (Ω.framing x₀) = w :=
      congrArg (fun L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L w)
        (mfderiv_extChartAt_self (I := 𝓡∂ (2 + 1)) (x := x₀))
    have h₁ := (T.continuous.continuousAt.comp_continuousWithinAt hα').tendsto.comp
      (tendsto_fst (g := 𝓝 x₀))
    have h₂ := (T.continuous.continuousAt.comp (continuousAt_chart hV x₀)).tendsto.comp
      (tendsto_snd (f := 𝓝[Icc 0 1] τ₀))
    refine eventually_linearIndependent h₁ h₂ ?_
    have h₄ : T (derivWithin (fun t => φ (a t)) (Icc 0 1) τ₀) = v := by
      rw [hdv, hT, hv, zero_smul, sub_zero]
    have h₅ : T w = w := by rw [hT, hw, zero_smul, sub_zero]
    rw [← h₄, ← h₅, ← h₃] at hvw
    exact hvw
  have hpos : ∀ᶠ τ in 𝓝[Icc 0 1] τ₀,
      0 < inner ℝ v (derivWithin (fun t => φ (a t)) (Icc 0 1) τ) := by
    have h₁ : ContinuousWithinAt
        (fun τ => inner ℝ v (derivWithin (fun t => φ (a t)) (Icc 0 1) τ)) (Icc 0 1) τ₀ :=
      continuousWithinAt_const.inner hα'
    refine h₁.eventually (lt_mem_nhds ?_)
    dsimp only
    rw [hdv, real_inner_self_eq_norm_sq]
    have h₂ : v ≠ 0 := hvw.ne_zero 0
    positivity
  -- a neighbourhood in which the arc may be moved
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hLI
  obtain ⟨O, hOQ, hO, hxO⟩ : ∃ O ⊆ {x | Q x ∧ x ∉ K ∧ x ∈ φ.source}, IsOpen O ∧ x₀ ∈ O :=
    mem_nhds_iff.1 (hQ.and ((hKc.isOpen_compl.eventually_mem hxK).and
      (extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) x₀)))
  obtain ⟨δ₂, hδ₂, hδ₂', hPO⟩ : ∃ δ₂ > 0, δ₂ ≤ 1 / 2 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ →
      (P τ ∧ a τ ∈ O) ∧ 0 < inner ℝ v (derivWithin (fun t => φ (a t)) (Icc 0 1) τ) := by
    have h := (hP.and ((hac τ₀ hI).eventually (hO.mem_nhds hxO))).and hpos
    obtain ⟨δ₂, hδ₂, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
    refine ⟨min δ₂ (1 / 2), by positivity, min_le_right _ _, fun τ hτ h' => h ?_ hτ⟩
    exact (Real.dist_eq τ τ₀).trans_lt (h'.trans_le (min_le_left _ _))
  have hl : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₂ → ∀ x ∈ O, ∀ c : ℝ, LinearIndependent ℝ
      ![derivWithin (fun t => φ (a t)) (Icc 0 1) τ + c • inwardVector,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) φ x (Ω.framing x)] := by
    intro τ hτ h x hx c
    have h₁ := hPQ (hPO τ hτ h).1.1 (hOQ hx).1
    rw [← hTe _ c] at h₁
    refine LinearIndependent.of_comp T.toLinearMap ?_
    convert h₁ using 1
    ext i : 1
    fin_cases i <;> rfl
  obtain ⟨b, hbs, hb₀, hbf, hbτ, hba, hbv⟩ := exists_push hτ₀ hb hO hδ₂ (by linarith)
    (fun x hx => (hOQ hx).2.2)
    (fun r' hr' τ hτ h => (hOQ h).2.1 (.inl (mem_biUnion hr' (mem_image_of_mem _ hτ))))
    (fun c q hq h => (hOQ h).2.1 (.inr (mem_iUnion_of_mem c (mem_image_of_mem _ hq))))
    (fun τ hτ h => (hPO τ hτ h).1.2) hl hv fun τ hτ h => (hPO τ hτ h).2
  refine ⟨replaceArc hV (hbf 1 (by simp)), isotopic_replaceArc hV hbs hb₀ hbf, rfl, rfl,
    fun r' h => replaceArc_arc_of_ne _ _ h, ?_, ?_, ?_⟩
  · rw [replaceArc_arc_self, hbτ]
  · rw [replaceArc_arc_self]
    filter_upwards [Metric.ball_mem_nhds (1 - τ₀) (half_pos one_pos)] with τ hτ hτ'
    refine hba τ hτ' (hδ₂'.trans ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    rcases hτ₀ with rfl | rfl
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  · rw [replaceArc_arc_self]
    exact hv ▸ hbv

/-- **All ends on the boundary can be made transversal to it.** -/
theorem exists_isotopic_transversal [Finite ι] [Finite κ] (hΩ : IsTangentField Ω.framing) :
    ∃ Ω' : FramedGraph W ι κ, Ω.Isotopic Ω' ∧ Ω'.framing = Ω.framing ∧ Ω'.coupon = Ω.coupon ∧
      (∀ r e, Ω'.arc r (1 - level e) = Ω.arc r (1 - level e)) ∧
      (∀ r e, Ω.arc r (1 - level e) ∉ (𝓡∂ (2 + 1)).boundary W.W →
        ∀ᶠ τ in 𝓝 (1 - level e), τ ∈ Icc (0 : ℝ) 1 → Ω'.arc r τ = Ω.arc r τ) ∧
      ∀ r e, Ω.arc r (1 - level e) ∈ (𝓡∂ (2 + 1)).boundary W.W →
        chartCoords (arcDeriv (Ω'.arc r) (1 - level e)) 0 ≠ 0 := by
  classical
  have hI : ∀ e : Bool, (1 - level e = 0 ∨ 1 - level e = 1) ∧ 1 - level e ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _) <;> simp [level]
  have key : ∀ s : Finset (ι × Bool),
      (∀ p ∈ s, Ω.arc p.1 (1 - level p.2) ∈ (𝓡∂ (2 + 1)).boundary W.W) →
      ∃ Ω' : FramedGraph W ι κ, Ω.Isotopic Ω' ∧ Ω'.framing = Ω.framing ∧ Ω'.coupon = Ω.coupon ∧
        (∀ r e, Ω'.arc r (1 - level e) = Ω.arc r (1 - level e)) ∧
        (∀ r e, (r, e) ∉ s →
          ∀ᶠ τ in 𝓝 (1 - level e), τ ∈ Icc (0 : ℝ) 1 → Ω'.arc r τ = Ω.arc r τ) ∧
        ∀ r e, (r, e) ∈ s → chartCoords (arcDeriv (Ω'.arc r) (1 - level e)) 0 ≠ 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨Ω, .refl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => .of_forall fun _ _ => rfl,
        by simp⟩
    | insert p s hp ih =>
      obtain ⟨Ω₁, h₁, hf₁, hc₁, he₁, hn₁, ht₁⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
      obtain ⟨r, e⟩ := p
      have hΩ₁ : IsTangentField Ω₁.framing := by rwa [hf₁]
      have hb : Ω₁.arc r (1 - level e) ∈ (𝓡∂ (2 + 1)).boundary W.W := by
        rw [he₁]
        exact hs (r, e) (Finset.mem_insert_self _ _)
      obtain ⟨Ω₂, h₂, hf₂, hc₂, ha₂, he₂, hn₂, ht₂⟩ :=
        exists_isotopic_transversalEnd hΩ₁ r (hI e).1 hb
      have h : ∀ r' e', (r', e') ≠ (r, e) →
          ∀ᶠ τ in 𝓝 (1 - level e'), τ ∈ Icc (0 : ℝ) 1 → Ω₂.arc r' τ = Ω₁.arc r' τ := by
        intro r' e' h
        rcases eq_or_ne r' r with rfl | hr
        · have h' : 1 - level e' = 1 - (1 - level e) := by
            cases e <;> cases e' <;> simp [level] at h ⊢
          exact h' ▸ hn₂
        · exact .of_forall fun τ _ => congrFun (ha₂ r' hr) τ
      refine ⟨Ω₂, h₁.trans h₂, hf₂.trans hf₁, hc₂.trans hc₁, fun r' e' => ?_, fun r' e' hp' => ?_,
        fun r' e' hp' => ?_⟩
      · rcases eq_or_ne (r', e') (r, e) with h' | h'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          exact he₂.trans (he₁ _ _)
        · exact ((h r' e' h').self_of_nhds (hI e').2).trans (he₁ _ _)
      · rw [Finset.mem_insert, not_or] at hp'
        filter_upwards [h r' e' hp'.1, hn₁ r' e' hp'.2] with τ hτ hτ' hτI
        exact (hτ hτI).trans (hτ' hτI)
      · rcases eq_or_ne (r', e') (r, e) with h' | h'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          exact ht₂
        · rw [arcDeriv_congr (eventually_nhdsWithin_iff.2 (h r' e' h')) (hI e').2]
          exact ht₁ r' e' ((Finset.mem_insert.1 hp').resolve_left h')
  have := Fintype.ofFinite ι
  obtain ⟨Ω', h, hf, hc, he, hn, ht⟩ := key {p | Ω.arc p.1 (1 - level p.2) ∈
    (𝓡∂ (2 + 1)).boundary W.W} fun p hp => (Finset.mem_filter.1 hp).2
  exact ⟨Ω', h, hf, hc, he, fun r e hb => hn r e (by simpa using hb),
    fun r e hb => ht r e (by simpa using hb)⟩

end FurtherTheory.GraphHQFT.FramedGraph
