/-
Families of solutions of quadratic equations of Dirac type on framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Family

/-!
# Families of solutions on framed four-manifolds

On an open subset `O` of a framed four-manifold consider the solutions of an equation
`∑ i, γ i (e i w) = c₀ + c₁ w + c₂ (w, w)` with a symbol `γ` of Dirac type and smooth coefficients.
If a family of solutions is of class `C^n` as a function of a parameter with values in `L²`, and
continuous with values in `L⁴`, then it is of class `C^n` in the parameter and the point.

## Main definitions

* `FurtherProofs.PropertyP.IsQuadraticEquation I O c₀ c₁ c₂`: smooth coefficients on `O`.
* `FurtherProofs.PropertyP.IsFrameSolution γ e O c₀ c₁ c₂ w`: smooth solutions on `O`.

## Main results

* `FurtherProofs.PropertyP.IsFrameSolution.exists_norm_le`: solutions close to a given one in `L⁴`
  are bounded on compact sets.
* `FurtherProofs.PropertyP.contMDiffOn_family`: the regularity of families.
-/

open MeasureTheory Module Filter Topology Metric Set Manifold DiracSystem
open FurtherProofs.PropertyP.Interior
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {O : Set M} {c₀ : M → W} {c₁ : M → V →L[ℝ] W} {c₂ : M → V →L[ℝ] V →L[ℝ] W}

variable (I O c₀ c₁ c₂) in
/-- Smooth coefficients on the open set `O` of a quadratic equation. -/
structure IsQuadraticEquation : Prop where
  isOpen : IsOpen O
  contMDiffOn_zero : ContMDiffOn I 𝓘(ℝ, W) ∞ c₀ O
  contMDiffOn_one : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) ∞ c₁ O
  contMDiffOn_two : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ c₂ O

variable (γ e O c₀ c₁ c₂) in
/-- Smooth solutions on `O` of the equation `∑ i, γ i (e i w) = c₀ + c₁ w + c₂ (w, w)`. -/
structure IsFrameSolution (w : M → V) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, V) ∞ w O
  eq : ∀ x ∈ O, ∑ i, γ i (frameDeriv e i w x) = c₀ x + c₁ x (w x) + c₂ x (w x) (w x)

section Coordinates

variable {U : Set (EuclideanSpace ℝ (Fin 4))}
  {X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  {ψ : EuclideanSpace ℝ (Fin 4) → M}

/-- The equation in coordinates. -/
theorem IsQuadraticEquation.comp (hc : IsQuadraticEquation I O c₀ c₁ c₂) (hγ : IsDiracSymbol γ)
    (hψ : IsCoordinates e U X ψ) (hU : MapsTo ψ U O) :
    IsQuadraticSystem (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fieldCoeff γ X)
      (fun i k x => ∑ j, X j x i * X j x k) U
      (fun y => ContinuousLinearMap.adjoint (γ 0) (c₀ (ψ y)))
      (fun y => ContinuousLinearMap.adjoint (γ 0) ∘L c₁ (ψ y))
      fun y => ContinuousLinearMap.compL ℝ V W V (ContinuousLinearMap.adjoint (γ 0)) ∘L
        c₂ (ψ y) where
  toIsDiracSystemOn := hψ.isFieldFrame.isDiracSystemOn hγ
  contDiffOn_zero := (ContinuousLinearMap.adjoint (γ 0)).contDiff.comp_contDiffOn
    (hc.contMDiffOn_zero.comp hψ.contMDiffOn hU).contDiffOn
  contDiffOn_one := contDiffOn_const.clm_comp
    (hc.contMDiffOn_one.comp hψ.contMDiffOn hU).contDiffOn
  contDiffOn_two := contDiffOn_const.clm_comp
    (hc.contMDiffOn_two.comp hψ.contMDiffOn hU).contDiffOn

/-- The solutions in coordinates. -/
theorem IsFrameSolution.comp {w : M → V} (hw : IsFrameSolution γ e O c₀ c₁ c₂ w) (hO : IsOpen O)
    (hψ : IsCoordinates e U X ψ) (hU : MapsTo ψ U O) :
    IsQuadraticSolution (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fieldCoeff γ X) U
      (fun y => ContinuousLinearMap.adjoint (γ 0) (c₀ (ψ y)))
      (fun y => ContinuousLinearMap.adjoint (γ 0) ∘L c₁ (ψ y))
      (fun y => ContinuousLinearMap.compL ℝ V W V (ContinuousLinearMap.adjoint (γ 0)) ∘L
        c₂ (ψ y)) (w ∘ ψ) where
  contDiffOn := (hw.contMDiffOn.comp hψ.contMDiffOn hU).contDiffOn
  eq y hy := by
    have h1 : fieldOperator γ X (w ∘ ψ) y = ∑ i, γ i (frameDeriv e i w (ψ y)) :=
      Finset.sum_congr rfl fun j _ => congrArg (γ j) (hψ.fderiv_comp hy
        ((hw.contMDiffOn.contMDiffAt (hO.mem_nhds (hU hy))).mdifferentiableAt (by simp)) j)
    rw [applySystem_fieldCoeff, h1, hw.eq _ (hU hy), map_add, map_add]
    rfl

end Coordinates

namespace IsFrameSolution

variable {w w₀ : M → V}

/-- **Solutions close to a given one in `L⁴`** are bounded on compact sets. -/
theorem exists_norm_le [BoundarylessManifold I M] [T2Space M] (hγ : IsDiracSymbol γ)
    (he : IsLocalFrameOn I E ∞ e univ) (hc : IsQuadraticEquation I O c₀ c₁ c₂)
    (h₀ : IsFrameSolution γ e O c₀ c₁ c₂ w₀) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (ε : ℝ≥0) (C : ℝ), 0 < ε ∧ ∀ w : M → V, IsFrameSolution γ e O c₀ c₁ c₂ w →
      eLpNorm (w - w₀) 4 ((frameVolume e).restrict O) ≤ ε → ∀ x ∈ K, ‖w x‖ ≤ C := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hc.isOpen hKO
  obtain ⟨B₀, hB₀⟩ := hL.exists_bound_of_continuousOn (h₀.contMDiffOn.continuousOn.mono hLO)
  obtain ⟨B₁, hB₁⟩ := hL.exists_bound_of_continuousOn (hc.contMDiffOn_one.continuousOn.mono hLO)
  obtain ⟨B₂, hB₂⟩ := hL.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] W)
    (hc.contMDiffOn_two.continuousOn.mono hLO)
  set B : ℝ := |B₁| + |B₂| * (2 * |B₀| + 1)
  have hB : 0 ≤ B := by positivity
  obtain ⟨ε, hε, h⟩ := hγ.exists_norm_le_of_eLpNorm_le he hK isOpen_interior hKL hB one_pos
  refine ⟨ε, 1 + B₀, hε, fun w hw hwε x hx => ?_⟩
  have hiO : interior L ⊆ O := interior_subset.trans hLO
  have h1 := h (fun y => w y - w₀ y)
    (((hw.contMDiffOn.sub h₀.contMDiffOn).mono hiO).of_le (by simp))
    (fun y hy => ?_) ((eLpNorm_mono_measure _ (Measure.restrict_mono hiO le_rfl)).trans hwε) x hx
  · calc ‖w x‖ = ‖(w x - w₀ x) + w₀ x‖ := by rw [sub_add_cancel]
      _ ≤ 1 + B₀ := (norm_add_le _ _).trans (add_le_add h1 (hB₀ x (interior_subset (hKL hx))))
  · have hyO := hiO hy
    have hyL := interior_subset hy
    have hd : ∀ {v : M → V}, ContMDiffOn I 𝓘(ℝ, V) ∞ v O → MDifferentiableAt I 𝓘(ℝ, V) v y :=
      fun hv => (hv.contMDiffAt (hc.isOpen.mem_nhds hyO)).mdifferentiableAt (by simp)
    have h2 : ∀ i, frameDeriv e i (fun y => w y - w₀ y) y =
        frameDeriv e i w y - frameDeriv e i w₀ y := fun i =>
      congrArg (fun L : TangentSpace I y →L[ℝ] V => L (e i y))
        ((hd hw.contMDiffOn).hasMFDerivAt.sub (hd h₀.contMDiffOn).hasMFDerivAt).mfderiv
    simp only [h2, map_sub, Finset.sum_sub_distrib, hw.eq y hyO, h₀.eq y hyO]
    set d := w y - w₀ y
    have h3 : c₀ y + c₁ y (w y) + c₂ y (w y) (w y) - (c₀ y + c₁ y (w₀ y) + c₂ y (w₀ y) (w₀ y)) =
        c₁ y d + (c₂ y d (w₀ y) + c₂ y (w₀ y) d + c₂ y d d) := by
      simp only [d, map_sub, _root_.sub_apply]
      abel
    rw [h3]
    have n0 := (hB₀ y hyL).trans (le_abs_self B₀)
    have n1 := (hB₁ y hyL).trans (le_abs_self B₁)
    have n2 := (hB₂ y hyL).trans (le_abs_self B₂)
    have h4 : ∀ a b : V, ‖c₂ y a b‖ ≤ |B₂| * (‖a‖ * ‖b‖) := fun a b =>
      ((c₂ y).le_opNorm₂ a b).trans (by rw [mul_assoc]; gcongr)
    have h5 : ‖c₁ y d‖ ≤ |B₁| * ‖d‖ := ((c₁ y).le_opNorm d).trans (by gcongr)
    have h6 : ‖c₁ y d + (c₂ y d (w₀ y) + c₂ y (w₀ y) d + c₂ y d d)‖ ≤ |B₁| * ‖d‖ +
        (|B₂| * (‖d‖ * |B₀|) + |B₂| * (|B₀| * ‖d‖) + |B₂| * (‖d‖ * ‖d‖)) :=
      norm_add_le_of_le h5 (norm_add_le_of_le (norm_add_le_of_le ((h4 _ _).trans (by gcongr))
        ((h4 _ _).trans (by gcongr))) (h4 _ _))
    refine (h6.trans ?_).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_add_of_nonneg_left zero_le_one) le_rfl) hB)
    simp only [B]
    nlinarith [norm_nonneg d, abs_nonneg B₀, abs_nonneg B₁, abs_nonneg B₂,
      mul_nonneg (abs_nonneg B₂) (norm_nonneg d), mul_nonneg (abs_nonneg B₁) (sq_nonneg ‖d‖),
      mul_nonneg (mul_nonneg (abs_nonneg B₂) (abs_nonneg B₀)) (sq_nonneg ‖d‖)]

end IsFrameSolution

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **The regularity of families of solutions** on framed four-manifolds. -/
theorem contMDiffOn_family [BoundarylessManifold I M] [T2Space M] (hγ : IsDiracSymbol γ)
    (he : IsLocalFrameOn I E ∞ e univ) (hc : IsQuadraticEquation I O c₀ c₁ c₂) {Ω : Set Z}
    (hΩ : IsOpen Ω) {n : ℕ} {f : Z → Lp V 2 (frameVolume e)} (hf : ContDiffOn ℝ n f Ω)
    {w : Z → M → V} (hw : ∀ z ∈ Ω, IsFrameSolution γ e O c₀ c₁ c₂ (w z))
    (hfw : ∀ z ∈ Ω, f z =ᵐ[(frameVolume e).restrict O] w z)
    (h4 : ∀ z ∈ Ω, Tendsto (fun y => eLpNorm (w y - w z) 4 ((frameVolume e).restrict O)) (𝓝[Ω] z)
      (𝓝 0)) :
    ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, V) n (fun y => w y.1 y.2) (Ω ×ˢ O) := by
  rintro ⟨z, p⟩ ⟨hz, hp⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨θ, R, X, ψ, hR, hψ, hU, hθ, hψθ⟩ := exists_isCoordinates he hc.isOpen hp
  set U := ball (θ p) R
  obtain ⟨C, hC⟩ := hψ.exists_map_le
  have hψm : AEMeasurable ψ (volume.restrict U) :=
    hψ.contMDiffOn.continuousOn.aemeasurable measurableSet_ball
  obtain ⟨T, hT⟩ := exists_compLp hψm hC V (p := 2)
  have hfam : IsSolutionFamily volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fieldCoeff γ X) U
      (fun y => ContinuousLinearMap.adjoint (γ 0) (c₀ (ψ y)))
      (fun y => ContinuousLinearMap.adjoint (γ 0) ∘L c₁ (ψ y))
      (fun y => ContinuousLinearMap.compL ℝ V W V (ContinuousLinearMap.adjoint (γ 0)) ∘L c₂ (ψ y))
      Ω (fun z => T (f z)) fun z => w z ∘ ψ := by
    refine ⟨fun z hz => (hw z hz).comp hc.isOpen hψ hU, fun z hz => ?_,
      fun y hy z hz hyz K hK hKU => ?_⟩
    · filter_upwards [hT (f z), ae_comp_of_map_le hψm hC
        ((ae_restrict_iff' hc.isOpen.measurableSet).1 (hfw z hz)),
        ae_restrict_mem measurableSet_ball] with y h1 h2 h3
      rw [h1, h2 (hU h3), Function.comp_apply]
    · obtain ⟨ε, B, hε, hB⟩ := (hw z hz).exists_norm_le hγ he hc
        (hK.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono hKU))
        ((image_mono hKU).trans hU.image_subset)
      refine ⟨B, ?_⟩
      filter_upwards [((h4 z hz).comp (tendsto_nhdsWithin_iff.2
        ⟨hyz, Eventually.of_forall hy⟩)).eventually (Iic_mem_nhds (ENNReal.coe_pos.2 hε))]
        with n hn x hx
      exact hB _ (hw _ (hy n)) hn _ (mem_image_of_mem ψ hx)
  have h1 := hfam.contDiffOn_iteratedFDeriv n (hc.comp hγ hψ hU) (by simp) (convex_ball _ _) hΩ
    (T.contDiff.comp_contDiffOn hf) 0
  have h2 : ContDiffAt ℝ n (fun q : Z × EuclideanSpace ℝ (Fin 4) => w q.1 (ψ q.2)) (z, θ p) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4)) V
      0).contDiff.comp_contDiffOn h1).contDiffAt
        ((hΩ.prod isOpen_ball).mem_nhds ⟨hz, mem_ball_self hR⟩)
  have h3 : ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, Z × EuclideanSpace ℝ (Fin 4)) n
      (fun y : Z × M => (y.1, θ y.2)) (z, p) :=
    contMDiffAt_fst.prodMk_space ((hθ.of_le (mod_cast le_top)).comp (z, p) contMDiffAt_snd)
  refine (ContMDiffAt.comp (z, p) h2.contMDiffAt h3).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually hψθ] with y hy
  simp [hy]

end FurtherProofs.PropertyP
