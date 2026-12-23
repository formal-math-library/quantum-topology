/-
General position of a single closed curve in manifolds of dimension above two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.GeneralPosition

/-!
# General position of one closed curve

A single curve of a family needs one dimension less than the family: velocity fails on the image
of a line and double points fail on the image of a torus, so both steps work from dimension three
on.

## Main results

* `HandleCalculus.Wall.exists_regular_step_at`: velocity on a closed arc of the curve at one
  parameter.
* `HandleCalculus.Wall.exists_separated_step_at`: two disjoint arcs of the curve at one parameter
  are separated.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : ℝ × Circle → M}

/-- **Velocity of one curve.**  A family is moved to give the curve at `t` velocity on a short
closed set of times. -/
theorem exists_regular_step_at (hdim : 1 < finrank ℝ E)
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F) {z : M} {t : ℝ} {K : Set ℝ} (hK : IsCompact K)
    {s : ℝ} (hcos : ∀ w ∈ K, Real.cos (w - s) ≠ 0)
    (hKz : MapsTo (fun w => F (t, Circle.exp w)) K (extChartAt I z).source)
    {C : (ℝ × Circle → M) → Prop} (hC : IsStable I C) (hCF : C F) :
    ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin univ F G ∧ C G ∧
      ∀ w ∈ K, IsRegularAt I (fun θ => G (t, θ)) w := by
  set φ := extChartAt I z with hφ
  have hsrc : IsOpen φ.source := isOpen_extChartAt_source z
  obtain ⟨χ, hχ, hχc, hχW, hχ1⟩ := exists_cutoff
    (hK.image (by fun_prop : Continuous fun w : ℝ => (t, Circle.exp w)))
    (hF.continuous.isOpen_preimage _ hsrc) (by rintro _ ⟨w, hw, rfl⟩; exact hKz hw)
  have hρ : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞
      fun y : ℝ × Circle => ((y.2 : ℂ) * (Circle.exp (-s) : ℂ)).im :=
    Complex.imCLM.contMDiff.comp
      (((ContinuousLinearMap.mul ℝ ℂ).flip (Circle.exp (-s) : ℂ)).contMDiff.comp
        (contMDiff_coe_sphere.comp contMDiff_snd))
  have hsin : ∀ w, ((Circle.exp w : ℂ) * (Circle.exp (-s) : ℂ)).im = Real.sin (w - s) := fun w => by
    rw [← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      sub_eq_add_neg]
  set c : ℝ → M := fun w => F (t, Circle.exp w) with hc
  have hcs : ContMDiff 𝓘(ℝ) I ∞ c :=
    contMDiff_comp_circleExp (hF.comp (contMDiff_const.prodMk contMDiff_id))
  set W : Set ℝ := c ⁻¹' φ.source ∩ {w | Real.cos (w - s) ≠ 0} with hW
  have hWo : IsOpen W := (hcs.continuous.isOpen_preimage _ hsrc).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)
  have hsmooth : ContDiffOn ℝ ∞ (fun w => φ (c w)) W :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp hcs.contMDiffOn
      fun w hw => by simpa [hφ, extChartAt_source] using hw.1)
  have hbad : Dense ((fun w => (Real.cos (w - s))⁻¹ • -deriv (fun w => φ (c w)) w) '' W)ᶜ := by
    refine Manifold.dense_compl_image_of_contMDiffOn (I := 𝓘(ℝ)) hWo
      (contMDiffOn_iff_contDiffOn.2 (ContDiffOn.smul
        ((by fun_prop : ContDiff ℝ 1 fun w : ℝ => Real.cos (w - s)).contDiffOn.inv
          fun w hw => hw.2)
        (hsmooth.deriv_of_isOpen hWo (m := 1) (by norm_cast)).neg)) ?_
    rw [finrank_self]
    omega
  obtain ⟨v, hv, G, hG, hmove, hCG, hform⟩ := exists_push hF (hχ.mul hρ)
    (hχc.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_left ..))
    (T := univ) (fun _ _ => ⟨trivial, trivial⟩)
    (z := z) (fun y hy => hχW ((tsupport_mul_subset_left ..) hy)) hC hCF hbad
  refine ⟨G, hG, hmove, hCG, fun w hw => ?_⟩
  have hwW : w ∈ W := ⟨hKz hw, hcos w hw⟩
  have hd : HasDerivAt (fun u => φ (G (t, Circle.exp u)))
      (deriv (fun u => φ (c u)) w + Real.cos (w - s) • v) w := by
    have h1 : HasDerivAt (fun u => φ (c u)) (deriv (fun u => φ (c u)) w) w :=
      ((hsmooth.differentiableOn (by simp) w hwW).differentiableAt (hWo.mem_nhds hwW)).hasDerivAt
    have h3 : HasDerivAt (fun u => φ (c u) + Real.sin (u - s) • v)
        (deriv (fun u => φ (c u)) w + Real.cos (w - s) • v) w :=
      h1.add (((Real.hasDerivAt_sin _).comp_sub_const w s).smul_const v)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(by fun_prop : Continuous fun u => ((t, Circle.exp u) : ℝ × Circle))
      |>.continuousAt.preimage_mem_nhds (hχ1 _ ⟨w, hw, rfl⟩),
      hcs.continuous.continuousAt.preimage_mem_nhds (hsrc.mem_nhds hwW.1)] with u hu1 hu2
    rw [(hform _ hu2).2]
    show φ (c u) + (χ (t, Circle.exp u) *
      ((Circle.exp u : ℂ) * (Circle.exp (-s) : ℂ)).im) • v = φ (c u) + Real.sin (u - s) • v
    rw [show χ (t, Circle.exp u) = 1 from hu1, one_mul, hsin]
  have hGc : ContMDiff (𝓡 1) I ∞ fun θ => G (t, θ) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  rw [IsRegularAt, injective_mfderiv_iff_deriv_ne_zero
    ((contMDiff_comp_circleExp hGc).mdifferentiableAt (by simp)) (hform _ hwW.1).1, hd.deriv]
  intro h0
  exact hv ⟨w, hwW, by
    show (Real.cos (w - s))⁻¹ • -deriv (fun u => φ (c u)) w = v
    rw [neg_eq_of_add_eq_zero_right h0, inv_smul_smul₀ (hcos w hw)]⟩

/-- **Double points of one curve.**  A family is moved to separate two disjoint closed sets of
points of the curve at `t`. -/
theorem exists_separated_step_at (hdim : 2 < finrank ℝ E)
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F) {z : M} {t : ℝ}
    {A A' : Set Circle} (hA : IsCompact A) (hA' : IsClosed A') (hAA' : Disjoint A A')
    (hAz : MapsTo (fun θ => F (t, θ)) A (extChartAt I z).source)
    (hAz' : MapsTo (fun θ => F (t, θ)) A' (extChartAt I z).source)
    {C : (ℝ × Circle → M) → Prop} (hC : IsStable I C) (hCF : C F) :
    ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin univ F G ∧ C G ∧
      ∀ a ∈ A, ∀ a' ∈ A', G (t, a) ≠ G (t, a') := by
  set φ := extChartAt I z with hφ
  have hsrc : IsOpen φ.source := isOpen_extChartAt_source z
  obtain ⟨χ, hχ, hχc, hχW, hχ1⟩ := exists_cutoff ((isCompact_singleton (x := t)).prod hA)
    ((isOpen_univ.prod hA'.isOpen_compl).inter (hF.continuous.isOpen_preimage _ hsrc))
    (by rintro ⟨_, a⟩ ⟨rfl, ha⟩; exact ⟨⟨trivial, disjoint_left.1 hAA' ha⟩, hAz ha⟩)
  have hFt : ContMDiff (𝓡 1) I ∞ fun θ => F (t, θ) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  set W : Set (Circle × Circle) := {x | F (t, x.1) ∈ φ.source ∧ F (t, x.2) ∈ φ.source} with hW
  have hWo : IsOpen W := (hsrc.preimage (hFt.continuous.comp continuous_fst)).inter
    (hsrc.preimage (hFt.continuous.comp continuous_snd))
  have hbad : Dense ((fun x : Circle × Circle => φ (F (t, x.2)) - φ (F (t, x.1))) '' W)ᶜ := by
    have hchart : ∀ {y : M}, y ∈ φ.source → y ∈ (chartAt H z).source := fun {y} hy => by
      simpa [hφ, extChartAt_source] using hy
    refine Manifold.dense_compl_image_of_contMDiffOn (I := (𝓡 1).prod (𝓡 1)) hWo
      (((contMDiffOn_extChartAt.comp (hFt.comp contMDiff_snd).contMDiffOn
          fun x hx => hchart hx.2).sub
        (contMDiffOn_extChartAt.comp (hFt.comp contMDiff_fst).contMDiffOn
          fun x hx => hchart hx.1)).of_le (by simp)) ?_
    rw [finrank_prod, finrank_euclideanSpace_fin]
    omega
  obtain ⟨v, hv, G, hG, hmove, hCG, hform⟩ := exists_push hF hχ hχc
    (T := univ) (fun _ _ => ⟨trivial, trivial⟩) (z := z) (fun y hy => (hχW hy).2) hC hCF hbad
  refine ⟨G, hG, hmove, hCG, fun a ha a' ha' h => ?_⟩
  have h0 : χ (t, a') = 0 := image_eq_zero_of_notMem_tsupport fun h' => (hχW h').1.2 ha'
  have h1 : χ (t, a) = 1 := (hχ1 _ ⟨mem_singleton t, ha⟩).self_of_nhds
  have h2 := congrArg φ h
  rw [(hform _ (hAz ha)).2, (hform _ (hAz' ha')).2, h0, h1, one_smul, zero_smul, add_zero] at h2
  exact hv ⟨(a, a'), ⟨hAz ha, hAz' ha'⟩, by
    show extChartAt I z (F (t, a')) - extChartAt I z (F (t, a)) = v
    rw [← h2]; exact add_sub_cancel_left _ _⟩

end HandleCalculus.Wall
