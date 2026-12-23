/-
Residues of discs near the exceptional set of a blow-down, as means over one circle.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleRemoval
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.OverCircle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ResidueMeans

/-!
# Residues as means over one circle

The poles of holomorphic discs near the exceptional set of a blow-down lie where the two coordinates
are not both zero.  The residues of all discs with one pole in a fixed circle are a mean over this
circle of the slope, also if the function whose zeros are the poles is not defined everywhere in the
circle.

## Main results

* `SeidelSmith.BlowDown.exists_poleMean`: the mean.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov

noncomputable section

namespace SeidelSmith.BlowDown

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O U : Set X}
  {f g : X → ℂ} {e : X} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {B : BlowDown J O f e F} {Θ : OpenPartialHomeomorph X F} {c : ℂ} {R : ℝ}

/-- The second of the coordinates with the slope is the slope. -/
theorem IsChart.snd_apply (hΘ : B.IsChart Θ) {x : X} (hx : x ∈ Θ.source) :
    B.snd (Θ x) = B.slope x := by
  rw [hΘ.apply_eq x hx, map_add, map_smul, B.snd_vector, smul_eq_mul, mul_one, add_sub_cancel]

/-- The product of the slope and a function without zeros is a submersion off the exceptional
set. -/
theorem IsChart.surjective_derivAt_mul_slope (hΘ : B.IsChart Θ) (hg : IsNumerator J O f U g)
    {x : X} (hx : x ∈ Θ.source) (hU : x ∈ U) (hgx : g x ≠ 0) (h0 : B.fst (B.toFun x) ≠ 0) :
    Function.Surjective (derivAt (E := Fin d → ℂ) (fun x => g x * B.slope x) x) := by
  have hs : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ B.slope x :=
    B.contMDiffOn_slope.contMDiffAt (B.isOpen_finite.mem_nhds (hΘ.subset hx))
  by_cases hsx : B.slope x = 0
  · have hp : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) g x :=
      (hg.contMDiffOn.contMDiffAt (hg.isOpen.mem_nhds hU)).mdifferentiableAt (by simp)
    have hps := hs.mdifferentiableAt (by simp)
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Θ.target, Θ.symm y = x := ⟨Θ x, Θ.map_source hx, Θ.left_inv hx⟩
    have hΘs : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, Fin d → ℂ) Θ.symm y :=
      (hΘ.contMDiffOn_symm.contMDiffAt (Θ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have heq : ∀ y ∈ Θ.target, B.slope (Θ.symm y) = B.snd y := fun y hy => by
      rw [← hΘ.snd_apply (Θ.map_target hy), Θ.right_inv hy]
    have h1 := (hp.comp y hΘs).differentiableAt.hasFDerivAt.mul
      (B.snd.restrictScalars ℝ).hasFDerivAt
    have h2 := mfderiv_comp y (hp.mul hps) hΘs
    intro t
    refine ⟨mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Fin d → ℂ) Θ.symm y ((t / g (Θ.symm y)) • B.vector), ?_⟩
    refine (DFunLike.congr_fun h2 _).symm.trans ?_
    rw [mfderiv_eq_fderiv, (h1.congr_of_eventuallyEq (by
      filter_upwards [Θ.open_target.mem_nhds hy] with y' hy'
      simp [heq y' hy'])).fderiv]
    change g (Θ.symm y) * B.snd ((t / g (Θ.symm y)) • B.vector) + B.snd y * _ = t
    rw [← heq y hy, hsx, zero_mul, add_zero, map_smul, B.snd_vector, smul_eq_mul, mul_one,
      mul_div_cancel₀ t hgx]
  · have hfst : ContinuousAt (fun y => B.fst (B.toFun y)) x := B.fst.continuous.continuousAt.comp
      (B.contMDiffOn_toFun.continuousOn.continuousAt
        (B.isOpen_source.mem_nhds (B.finite_subset (hΘ.subset hx))))
    have heq : ∀ y ∈ Θ.source, B.fst (B.toFun y) ≠ 0 → B.slope y ≠ 0 →
        y ∈ O ∧ f y ≠ 0 ∧ g y * B.slope y = g y / f y := fun y hy hy1 hy2 => by
      have h1 := B.snd_eq y (hΘ.subset hy)
      have hyO := B.mem_of_snd_ne_zero y (B.finite_subset (hΘ.subset hy)) (by
        rw [h1]; exact mul_ne_zero hy1 hy2)
      have h2 := B.mul_snd y ⟨B.finite_subset (hΘ.subset hy), hyO⟩
      rw [h1] at h2
      have h3 : f y * B.slope y = 1 := mul_left_cancel₀ hy1 (by linear_combination h2)
      have h4 := left_ne_zero_of_mul_eq_one h3
      exact ⟨hyO, h4, (eq_div_iff h4).2 (by linear_combination g y * h3)⟩
    have h1 : (fun y => g y * B.slope y) =ᶠ[𝓝 x] fun y => g y / f y := by
      filter_upwards [Θ.open_source.mem_nhds hx, hfst.eventually_ne h0,
        hs.continuousAt.eventually_ne hsx] with y hy hy1 hy2 using (heq y hy hy1 hy2).2.2
    obtain ⟨hO, hf, -⟩ := heq x hx h0 hsx
    rw [derivAt, h1.mfderiv_eq]
    exact hg.surjective_div x ⟨hO, hU⟩ hf

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Residues as means over one circle.**  For all discs with one pole, which lies in a fixed
circle, the forms in the residue of `g / f` are a mean over this circle of the product of `g` and
the slope: `f` need not be defined at all points in the circle. -/
theorem exists_poleMean (hΘ : B.IsChart Θ) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hg : IsNumerator J O f U g) (hg0 : ∀ x ∈ U, g x ≠ 0) (hR : 0 < R)
    (hre : ∀ z ∈ closedBall c R, z.re ∈ Ioo (0 : ℝ) 1) (ht : ∀ z ∈ closedBall c R, z.re ∈ B.times)
    (L : ℂ →L[ℝ] (Fin k → ℝ)) :
    ∃ h : MeanCondition d X k, h.card = 2 ∧ h.support = Complex.equivRealProdCLM '' sphere c R ∧
      (∀ u, h.IsDefinedAt u ↔ ∀ z ∈ sphere c R, u (Complex.equivRealProdCLM z) ∈ Θ.source ∩ U ∧
        B.fst (B.toFun (u (Complex.equivRealProdCLM z))) ≠ 0) ∧
      ∀ u : C(closedBall (0 : ℂ) 1, X), IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
        h.IsDefinedAt (stripForm u) →
        (∀ z ∈ closedBall c R, stripForm u (Complex.equivRealProdCLM z) ∈ B.source ∩ U ∧
          (B.fst (B.toFun (stripForm u (Complex.equivRealProdCLM z))) ≠ 0 ∨
            B.snd (B.toFun (stripForm u (Complex.equivRealProdCLM z))) ≠ 0)) →
        ∀ a ∈ ball c R, ∀ s, HasResidue O f (stripForm u) a s →
          h.value (stripForm u) = L (s * g (stripForm u (Complex.equivRealProdCLM a))) := by
  have hfst : ContinuousOn (fun x => B.fst (B.toFun x)) (Θ.source ∩ U) :=
    B.fst.continuous.comp_continuousOn (B.contMDiffOn_toFun.continuousOn.mono
      (inter_subset_left.trans (hΘ.subset.trans B.finite_subset)))
  obtain ⟨h, h1, h2, h3, h4⟩ := MeanCondition.exists_overCircle (f := fun x => g x * B.slope x)
    (hfst.isOpen_inter_preimage (Θ.open_source.inter hg.isOpen) isOpen_compl_singleton)
    ((contDiff_mul (𝕜 := ℝ)).contMDiff.comp_contMDiffOn
      ((hg.contMDiffOn.mono fun x hx => hx.1.2).prodMk_space
        (B.contMDiffOn_slope.mono fun x hx => hΘ.subset hx.1.1)))
    (fun x hx => hΘ.surjective_derivAt_mul_slope hg hx.1.1 hx.1.2 (hg0 x hx.1.2) hx.2) hR
    (fun z hz => hre z (sphere_subset_closedBall hz)) (L.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  refine ⟨h, h1, h2, h3, fun u hu hd hmem a ha s hs => ?_⟩
  have hd' := (h3 _).1 hd
  have hhol : ∀ K : F →L[ℂ] ℂ, ∀ z ∈ closedBall c R,
      DifferentiableAt ℂ (fun z => K (planeForm B.toFun (stripForm u) z)) z := fun K z hz =>
    K.differentiableAt.comp z (B.differentiableAt_planeForm hJ hu (hre z hz) (ht z hz)
      (hmem z hz).1.1)
  have hgd : ∀ z ∈ closedBall c R, DifferentiableAt ℂ (planeForm g (stripForm u)) z := fun z hz =>
    hg.toIsHolomorphicFunction.differentiableAt_planeForm hJ hu (hre z hz) (hmem z hz).1.2
  have hcl : ∀ {G : ℂ → ℂ}, (∀ z ∈ closedBall c R, DifferentiableAt ℂ G z) →
      DiffContOnCl ℂ G (ball c R) := fun hG => DifferentiableOn.diffContOnCl (by
    rw [closure_ball c hR.ne']
    exact fun z hz => (hG z hz).differentiableWithinAt)
  set v := stripForm u with hv
  set α : ℂ → ℂ := fun z => B.fst (planeForm B.toFun v z) with hα
  set β : ℂ → ℂ := fun z => B.snd (planeForm B.toFun v z) with hβ
  have haR := ball_subset_closedBall ha
  have hpole := (hs.eq_zero_iff a (Ioo_subset_Icc_self (hre a haR))).2 rfl
  have hzero : ∀ z ∈ closedBall c R, α z = 0 ↔ z = a := fun z hz => by
    refine ⟨fun h0 => ?_, ?_⟩
    · have h5 := (hmem z hz).2.resolve_left (not_not_intro h0)
      have hO := B.mem_of_snd_ne_zero _ (hmem z hz).1.1 h5
      exact (hs.eq_zero_iff z (Ioo_subset_Icc_self (hre z hz))).1 ⟨hO, (mul_eq_zero.1
        ((B.mul_snd _ ⟨(hmem z hz).1.1, hO⟩).trans h0)).resolve_right h5⟩
    · rintro rfl
      refine (B.mul_snd _ ⟨(hmem z hz).1.1, hpole.1⟩).symm.trans ?_
      exact mul_eq_zero_of_left hpole.2 _
  have hβa : β a ≠ 0 := (hmem a haR).2.resolve_left (not_not_intro ((hzero a haR).2 rfl))
  have hder : HasDerivAt α (s⁻¹ * β a) a := by
    have h5 := hs.hasDerivAt.mul (hhol B.snd a haR).hasDerivAt
    rw [hpole.2, zero_mul, add_zero] at h5
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds_of_mem ha,
      (hhol B.snd a haR).continuousAt.eventually_ne hβa] with z hz hz0
    exact (B.mul_snd _ ⟨(hmem z hz).1.1, B.mem_of_snd_ne_zero _ (hmem z hz).1.1 hz0⟩).symm
  have hint := circleIntegral_div_eq (hcl (hhol B.fst))
    (hcl fun z hz => (hgd z hz).mul (hhol B.snd z hz)) ha hzero (by
      rw [hder.deriv]
      exact mul_ne_zero (inv_ne_zero hs.ne_zero) hβa)
  rw [h4 u hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
  congr 1
  rw [circleIntegral.integral_congr hR.le (g := fun z => (planeForm g v * β) z / α z)
    fun z hz => ?_, hint]
  · rw [hder.deriv, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
    refine (mul_div_mul_right _ _ hβa).trans ?_
    rw [div_inv_eq_mul, mul_comm]
    rfl
  · refine (eq_div_iff (hd' z hz).2).2 ?_
    have h5 := B.snd_eq _ (hΘ.subset (hd' z hz).1.1)
    simp only [planeForm, Function.comp_apply, Pi.mul_apply, hβ]
    rw [h5]
    ring

end SeidelSmith.BlowDown
