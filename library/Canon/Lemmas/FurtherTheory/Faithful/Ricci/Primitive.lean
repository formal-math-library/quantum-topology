/-
Primitives of a smooth family of exact one-forms.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Geometry.Manifold.ChainIntegralFamily
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Primitives of a smooth family of exact one-forms

Let `β v` be a family of one-forms on a connected manifold without boundary which is smooth in the
parameter `v` and the point together.  If each `β v` is the differential of a function, then these
functions can be chosen smooth in the parameter and the point together: normalise them at one point;
in a chart the difference of their values at two points is an integral over a segment.

## Main results

* `FurtherTheory.Faithful.exists_smooth_primitive`
-/

open Set Manifold Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The difference of the values of a function at two points, as the integral of its differential
over the segment between them. -/
theorem sub_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    {D : E → E →L[ℝ] ℝ} {B : Set E} (hB : Convex ℝ B) (hF : ∀ z ∈ B, HasFDerivAt F (D z) z)
    (hD : ContinuousOn D B) {z z₁ : E} (hz : z ∈ B) (hz₁ : z₁ ∈ B) :
    F z - F z₁ = ∫ s in (0 : ℝ)..1, D (z₁ + s • (z - z₁)) (z - z₁) := by
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, z₁ + s • (z - z₁) ∈ B := fun s hs =>
    hB.add_smul_sub_mem hz₁ hz hs
  have hc : ContinuousOn (fun s : ℝ => D (z₁ + s • (z - z₁)) (z - z₁)) (Icc 0 1) :=
    (hD.comp (by fun_prop) hseg).clm_apply continuousOn_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s => F (z₁ + s • (z - z₁))) (fun s hs => ?_)
    (hc.intervalIntegrable_of_Icc zero_le_one)
  · rw [h]
    simp
  · rw [uIcc_of_le zero_le_one] at hs
    have h4 : HasDerivAt (fun s : ℝ => z₁ + s • (z - z₁)) (z - z₁) s := by
      simpa using ((hasDerivAt_id s).smul_const (z - z₁)).const_add z₁
    exact (hF _ (hseg s hs)).comp_hasDerivAt s h4

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function whose differential is a one-form, read in a chart. -/
theorem hasFDerivAt_comp_extChartAt_symm {f : M → ℝ}
    {β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hfβ : ∀ x w, mfderiv I 𝓘(ℝ, ℝ) f x w = β x ![w]) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    HasFDerivAt (f ∘ (extChartAt I x₀).symm)
      ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm
        (formInChartB I x₀ β z)) z := by
  set x := (extChartAt I x₀).symm z
  have hx : x ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I x₀]
    exact (extChartAt I x₀).map_target hz
  have h1 := (mdifferentiableWithinAt_extChartAt_symm (I := I) hz)
  rw [I.range_eq_univ, mdifferentiableWithinAt_univ] at h1
  have h2 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hx
  rw [(extChartAt I x₀).right_inv hz, I.range_eq_univ, mfderivWithin_univ] at h2
  have h3 := ((hf x).hasMFDerivAt.comp z h1.hasMFDerivAt).hasFDerivAt
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  rw [h2]
  refine (hfβ x _).trans (congrArg (β x) (funext fun i => ?_))
  fin_cases i
  rfl

/-- The differences of the values of the primitives of a smooth family of one-forms at two points
near each other are smooth in the parameter and one of the points. -/
theorem exists_contDiffOn_sub {β : V → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : IsSmoothFormFamily I β) {f : V → M → ℝ} (hf : ∀ v, MDifferentiable I 𝓘(ℝ, ℝ) (f v))
    (hfβ : ∀ v x w, mfderiv I 𝓘(ℝ, ℝ) (f v) x w = β v x ![w]) (x₀ : M) :
    ∃ B ∈ 𝓝 (extChartAt I x₀ x₀), IsOpen B ∧ B ⊆ (extChartAt I x₀).target ∧ ∀ z₁ ∈ B,
      ContDiffOn ℝ ∞ (fun p : V × E =>
        f p.1 ((extChartAt I x₀).symm p.2) - f p.1 ((extChartAt I x₀).symm z₁)) (univ ×ˢ B) := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target x₀) _
    (mem_extChartAt_target (I := I) x₀)
  refine ⟨_, ball_mem_nhds _ hr, isOpen_ball, hB, fun z₁ hz₁ => ?_⟩
  have hBc : Convex ℝ (ball (extChartAt I x₀ x₀) r) := convex_ball _ _
  have hBo : IsOpen (ball (extChartAt I x₀ x₀) r) := isOpen_ball
  generalize ball (extChartAt I x₀ x₀) r = B at *
  obtain ⟨D, hD⟩ : ∃ D : V × E → E →L[ℝ] ℝ, D = fun p =>
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (formInChartB I x₀ (β p.1) p.2) :=
    ⟨_, rfl⟩
  have hDs : ContDiffOn ℝ ∞ D (univ ×ˢ B) := by
    rw [hD]
    exact (LinearIsometryEquiv.contDiff _).comp_contDiffOn ((hβ x₀).mono (prod_mono_right hB))
  have hsub (p : V × E) (hp : p ∈ univ ×ˢ B) :
      f p.1 ((extChartAt I x₀).symm p.2) - f p.1 ((extChartAt I x₀).symm z₁) =
        ∫ s in (0 : ℝ)..1, D (p.1, z₁ + s • (p.2 - z₁)) (p.2 - z₁) :=
    sub_eq_intervalIntegral (F := f p.1 ∘ (extChartAt I x₀).symm) (D := fun z => D (p.1, z)) hBc
      (fun z hz => by
        rw [hD]
        exact hasFDerivAt_comp_extChartAt_symm (hf p.1) (hfβ p.1) x₀ (hB hz))
      (hDs.continuousOn.comp (by fun_prop) fun z hz => ⟨mem_univ _, hz⟩) hp.2 hz₁
  refine ContDiffOn.congr ?_ hsub
  refine contDiffOn_intervalIntegral_of_convex (convex_univ.prod hBc)
    (isOpen_univ.prod hBo).uniqueDiffOn ?_
  have hg : ContDiff ℝ ∞ fun q : (V × E) × ℝ => (q.1.1, z₁ + q.2 • (q.1.2 - z₁)) := by fun_prop
  have hg' : ContDiff ℝ ∞ fun q : (V × E) × ℝ => q.1.2 - z₁ := by fun_prop
  exact (hDs.comp hg.contDiffOn fun q hq =>
    ⟨mem_univ _, hBc.add_smul_sub_mem hz₁ hq.1.2 hq.2⟩).clm_apply hg'.contDiffOn

/-- **Primitives of a smooth family of exact one-forms.**  On a connected manifold the primitives of
the forms of a smooth family can be chosen smooth in the parameter and the point together. -/
theorem exists_smooth_primitive [PreconnectedSpace M]
    {β : V → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hβ : IsSmoothFormFamily I β)
    (hex : ∀ v, ∃ f : M → ℝ, MDifferentiable I 𝓘(ℝ, ℝ) f ∧
      ∀ x w, mfderiv I 𝓘(ℝ, ℝ) f x w = β v x ![w]) :
    ∃ Φ : V → M → ℝ, ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : V × M => Φ p.1 p.2) ∧
      ∀ v x w, mfderiv I 𝓘(ℝ, ℝ) (Φ v) x w = β v x ![w] := by
  choose f hf hfβ using hex
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₁⟩⟩
  · exact ⟨fun _ => hM.elim, fun p => hM.elim p.2, fun _ => hM.elim⟩
  have hlocal (x₀ : M) := exists_contDiffOn_sub hβ hf hfβ x₀
  -- the points at which the normalised primitives are smooth in the parameter
  set S : Set M := {x | ContDiff ℝ ∞ fun v => f v x - f v x₁}
  have hN (x₀ : M) : ∃ N ∈ 𝓝 x₀, ∀ x ∈ N, ∀ y ∈ N, x ∈ S → y ∈ S := by
    obtain ⟨B, hB, -, -, hs⟩ := hlocal x₀
    refine ⟨(extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' B, Filter.inter_mem
      (extChartAt_source_mem_nhds x₀) (continuousAt_extChartAt x₀ hB), fun x hx y hy hxS => ?_⟩
    have h1 : ContDiff ℝ ∞ fun v => f v y - f v x := contDiffOn_univ.1 <| by
      have h2 := (hs _ hx.2).comp (contDiff_prodMk_left (extChartAt I x₀ y)).contDiffOn
        (s := univ) fun v _ => ⟨mem_univ v, hy.2⟩
      refine h2.congr fun v _ => ?_
      simp only [Function.comp_apply, (extChartAt I x₀).left_inv hx.1,
        (extChartAt I x₀).left_inv hy.1]
    have h3 : ContDiff ℝ ∞ fun v => f v x - f v x₁ := hxS
    simpa [S] using h1.add h3
  have hS : IsClopen S := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x₀ hx₀ => ?_⟩, isOpen_iff_mem_nhds.2 fun x₀ hx₀ => ?_⟩
    · obtain ⟨N, hN, h⟩ := hN x₀
      exact Filter.mem_of_superset hN fun y hy hyS => hx₀ (h y hy x₀ (mem_of_mem_nhds hN) hyS)
    · obtain ⟨N, hN, h⟩ := hN x₀
      exact Filter.mem_of_superset hN fun y hy => h x₀ (mem_of_mem_nhds hN) y hy hx₀
  have hSu : S = univ := hS.eq_univ ⟨x₁, by simpa [S] using contDiff_const⟩
  refine ⟨fun v x => f v x - f v x₁, fun p => ?_, fun v x w => ?_⟩
  · obtain ⟨B, hB, hBo, -, hs⟩ := hlocal p.2
    have h1 : ContDiff ℝ ∞ fun v => f v p.2 - f v x₁ := hSu.ge (mem_univ p.2)
    have h2 := (hs _ (mem_of_mem_nhds hB)).add (h1.comp contDiff_fst).contDiffOn
    have h3 := (h2.contDiffAt ((isOpen_univ.prod hBo).mem_nhds
      (x := (p.1, extChartAt I p.2 p.2)) ⟨mem_univ _, mem_of_mem_nhds hB⟩)).contMDiffAt
    have h4 : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, V × E) ∞
        (fun q : V × M => (q.1, extChartAt I p.2 q.2)) p :=
      contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp p contMDiffAt_snd)
    refine (h3.comp p h4).congr_of_eventuallyEq ?_
    have h5 : ∀ᶠ q : V × M in 𝓝 p, q.2 ∈ (extChartAt I p.2).source :=
      continuousAt_snd.eventually (extChartAt_source_mem_nhds p.2)
    filter_upwards [h5] with q hq
    simp only [Function.comp_apply, (extChartAt I p.2).left_inv hq,
      (extChartAt I p.2).left_inv (mem_extChartAt_source p.2), sub_add_sub_cancel]
  · rw [← hfβ]
    have h := ((hf v x).hasMFDerivAt.sub (hasMFDerivAt_const (f v x₁) x)).mfderiv
    exact (DFunLike.congr_fun h w).trans (sub_zero _)

end FurtherTheory.Faithful
