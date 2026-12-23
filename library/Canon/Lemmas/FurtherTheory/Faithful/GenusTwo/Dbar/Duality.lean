/-
Functionals that vanish on `∂̄` of all averages come from holomorphic forms of the dual factor.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Average

/-!
# Duality for `∂̄` on a compact quotient

A continuous functional on forms that vanishes on `∂̄` of the averages of test functions is given by
a holomorphic form with values in the dual bundle.  If there is no such form but zero, then the
functional vanishes on all averages.

## Main results

* `FurtherTheory.Faithful.integral_average_eq_zero`
-/

open Complex Set Filter Topology MeasureTheory LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {j : Γ → ℂ → A} {z : ℂ} {L M : Set ℂ} {l : ℂ → A →L[ℂ] ℂ} {g : ℂ → A}

/-- A function continuous on the half-plane that vanishes off a compact part is integrable. -/
theorem integrableOn_halfPlane {V : Type*} [NormedAddCommGroup V] {F : ℂ → V}
    (hF : ContinuousOn F upperHalfPlaneSet) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, z ∉ L → F z = 0) : IntegrableOn F upperHalfPlaneSet := by
  rw [← union_sdiff_cancel hLU]
  refine ((hF.mono hLU).integrableOn_compact hL).union ?_
  exact integrableOn_zero.congr_fun (fun z hz => (h0 z hz.1 hz.2).symm)
    (isOpen_upperHalfPlaneSet.measurableSet.diff hL.measurableSet)

/-- The derivative of the inverse transformation. -/
theorem deriv_moebius_inv_mul (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    deriv (moebius a⁻¹) (moebius a z) * deriv (moebius a) z = 1 := by
  have h1 : moebius (a⁻¹ * a) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    rw [inv_mul_cancel, moebius_one hw, id]
  rw [← deriv_moebius_mul _ _ hz, h1.deriv_eq, deriv_id]

/-- The average over the group of a family of functionals, in the invariant way. -/
def dualAverage (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (l : ℂ → A →L[ℂ] ℂ) (z : ℂ) : A →L[ℂ] ℂ :=
  ∑ᶠ γ, (deriv (moebius (ι γ)) z * conj (deriv (moebius (ι γ)) z)) •
    (l (moebius (ι γ) z)).comp (ContinuousLinearMap.mul ℂ A (j γ⁻¹ (moebius (ι γ) z)))

/-- The average is a finite sum. -/
theorem dualAverage_eq_sum {S : Finset Γ} (hS : ∀ γ, moebius (ι γ) z ∈ L → γ ∈ S)
    (hl : Function.support l ⊆ L) : dualAverage ι j l z =
      ∑ γ ∈ S, (deriv (moebius (ι γ)) z * conj (deriv (moebius (ι γ)) z)) •
        (l (moebius (ι γ) z)).comp (ContinuousLinearMap.mul ℂ A (j γ⁻¹ (moebius (ι γ) z))) :=
  finsum_eq_sum_of_support_subset _ fun γ hγ => hS γ (hl fun h0 => hγ (by
    beta_reduce
    rw [h0, ContinuousLinearMap.zero_comp]
    exact smul_zero (M := ℂ) (A := A →L[ℂ] ℂ) _))

/-- The average at a vector is a finite sum. -/
theorem dualAverage_apply_eq_sum {S : Finset Γ} (hS : ∀ γ, moebius (ι γ) z ∈ L → γ ∈ S)
    (hl : Function.support l ⊆ L) (a : A) : dualAverage ι j l z a =
      ∑ γ ∈ S, deriv (moebius (ι γ)) z * conj (deriv (moebius (ι γ)) z) *
        l (moebius (ι γ) z) (j γ⁻¹ (moebius (ι γ) z) * a) := by
  rw [dualAverage_eq_sum hS hl]
  simp

/-- The terms of the average for the factor of the coefficients of `dz̄`. -/
theorem dualAverage_term (γ : Γ) (hz : z ∈ upperHalfPlaneSet) (a : A) :
    deriv (moebius (ι γ)) z * conj (deriv (moebius (ι γ)) z) *
        l (moebius (ι γ) z) (barFactor ι j γ⁻¹ (moebius (ι γ) z) * a) =
      deriv (moebius (ι γ)) z * l (moebius (ι γ) z) (j γ⁻¹ (moebius (ι γ) z) * a) := by
  have h1 := congrArg conj (deriv_moebius_inv_mul (ι γ) hz)
  rw [map_mul, map_one] at h1
  rw [barFactor, smul_mul_assoc, map_smul, smul_eq_mul, map_inv]
  linear_combination (deriv (moebius (ι γ)) z *
    l (moebius (ι γ) z) (j γ⁻¹ (moebius (ι γ) z) * a)) * h1

/-- The average is compatible with the dual factor. -/
theorem dualAverage_moebius (hj : IsFactor ι j) (h : IsProperCocompact ι) (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) (hl : Function.support l ⊆ L) (δ : Γ)
    (hz : z ∈ upperHalfPlaneSet) (a : A) :
    deriv (moebius (ι δ)) z * dualAverage ι (barFactor ι j) l (moebius (ι δ) z) a =
      dualAverage ι (barFactor ι j) l z (j δ z * a) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU (moebius_mem (ι δ) hz)
  have hS' : ∀ γ, moebius (ι γ) z ∈ L → γ ∈ S.image (· * δ) := fun γ hγ =>
    Finset.mem_image.2 ⟨γ * δ⁻¹, hS.self_of_nhds _ (by
      rwa [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right]), inv_mul_cancel_right _ _⟩
  rw [dualAverage_apply_eq_sum hS.self_of_nhds hl, dualAverage_apply_eq_sum hS' hl,
    Finset.sum_image fun _ _ _ _ => mul_right_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hz' := moebius_mem (ι δ) hz
  rw [dualAverage_term γ hz', dualAverage_term (γ * δ) hz, map_mul ι γ δ, deriv_moebius_mul _ _ hz,
    moebius_mul _ _ hz, ← mul_assoc (j _ _)]
  have h1 := hj.mul_eq δ (γ * δ)⁻¹ _ (moebius_mem (ι γ) hz')
  have h2 : moebius (ι (γ * δ)⁻¹) (moebius (ι γ) (moebius (ι δ) z)) = z := by
    rw [← moebius_mul _ _ hz, ← map_mul, map_inv, moebius_inv_moebius _ hz]
  rw [h2, mul_inv_rev, mul_inv_cancel_left] at h1
  rw [mul_inv_rev, ← h1]
  ring

/-- The derivative of a transformation is continuous on the half-plane. -/
theorem continuousOn_deriv_moebius (a : SL(2, ℝ)) :
    ContinuousOn (deriv (moebius a)) upperHalfPlaneSet :=
  ((differentiableOn_halfPlane_moebius a).deriv isOpen_upperHalfPlaneSet).continuousOn

/-- **Unfolding.**  A functional of an average is the averaged functional. -/
theorem setIntegral_average (h : IsProperCocompact ι) (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) (hl : Function.support l ⊆ L) (hM : IsCompact M)
    (hMU : M ⊆ upperHalfPlaneSet) (hg : Function.support g ⊆ M)
    (hj : ∀ γ, ContinuousOn (j γ) upperHalfPlaneSet) (hlc : Continuous l) (hgc : Continuous g) :
    ∫ z in upperHalfPlaneSet, l z (average ι j g z) =
      ∫ z in upperHalfPlaneSet, dualAverage ι j l z (g z) := by
  classical
  obtain ⟨S, hS⟩ := h.exists_finset hL hLU hM hMU
  have hU := isOpen_upperHalfPlaneSet.measurableSet
  let F : Γ → ℂ → ℂ := fun γ z => l z (j γ z * g (moebius (ι γ) z))
  let G : Γ → ℂ → ℂ := fun γ z => deriv (moebius (ι γ⁻¹)) z * conj (deriv (moebius (ι γ⁻¹)) z) *
    l (moebius (ι γ⁻¹) z) (j γ (moebius (ι γ⁻¹) z) * g z)
  have hm : ∀ γ, ContinuousOn (moebius (ι γ)) upperHalfPlaneSet := fun γ =>
    (differentiableOn_halfPlane_moebius _).continuousOn
  have hmm : ∀ γ, MapsTo (moebius (ι γ)) upperHalfPlaneSet upperHalfPlaneSet := fun γ z =>
    moebius_mem _
  have hF : ∀ γ, IntegrableOn (F γ) upperHalfPlaneSet := fun γ => by
    refine integrableOn_halfPlane (L := L) ?_ hL hLU fun z _ hz => ?_
    · exact hlc.continuousOn.clm_apply ((hj γ).mul (hgc.comp_continuousOn (hm γ)))
    · simp only [F, show l z = 0 from by_contra fun h0 => hz (hl h0), zero_apply]
  have hG : ∀ γ, IntegrableOn (G γ) upperHalfPlaneSet := fun γ => by
    refine integrableOn_halfPlane (L := M) ?_ hM hMU fun z _ hz => ?_
    · refine ((continuousOn_deriv_moebius _).mul (continuous_conj.comp_continuousOn
        (continuousOn_deriv_moebius _))).mul ?_
      exact (hlc.comp_continuousOn (hm _)).clm_apply (((hj γ).comp (hm _) (hmm _)).mul
        hgc.continuousOn)
    · simp only [G, show g z = 0 from by_contra fun h0 => hz (hg h0), mul_zero, map_zero]
  have h1 : ∀ z ∈ upperHalfPlaneSet, l z (average ι j g z) = ∑ γ ∈ S, F γ z := fun z _ => by
    by_cases hz : z ∈ L
    · rw [average_eq_sum (hS z hz) hg, map_sum]
    · simp [F, show l z = 0 from by_contra fun h0 => hz (hl h0)]
  have h2 : ∀ z ∈ upperHalfPlaneSet, dualAverage ι j l z (g z) = ∑ γ ∈ S, G γ z := fun z hzU => by
    by_cases hz : z ∈ M
    · rw [dualAverage_apply_eq_sum (S := S.image (·⁻¹)) (fun γ hγ => Finset.mem_image.2 ⟨γ⁻¹,
        hS _ hγ _ (by rwa [map_inv, moebius_inv_moebius _ hzU]), inv_inv γ⟩) hl,
        Finset.sum_image fun _ _ _ _ hxy => inv_injective hxy]
      simp only [G, inv_inv]
    · simp [G, show g z = 0 from by_contra fun h0 => hz (hg h0)]
  rw [setIntegral_congr_fun hU h1, setIntegral_congr_fun hU h2,
    integral_finsetSum _ fun γ _ => hF γ, integral_finsetSum _ fun γ _ => hG γ]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← setIntegral_comp_moebius (ι γ⁻¹) (F γ)]
  refine setIntegral_congr_fun hU fun z hz => ?_
  simp only [F, G]
  rw [map_inv, moebius_moebius_inv _ hz, real_smul, mul_conj, normSq_eq_norm_sq]

/-- The averaged functional is continuous. -/
theorem continuousOn_dualAverage (h : IsProperCocompact ι) (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) (hl : Function.support l ⊆ L)
    (hj : ∀ γ, ContinuousOn (j γ) upperHalfPlaneSet) (hlc : Continuous l) (a : A) :
    ContinuousOn (fun z => dualAverage ι j l z a) upperHalfPlaneSet := fun z hz => by
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hz
  have hm : ∀ γ, ContinuousOn (moebius (ι γ)) upperHalfPlaneSet := fun γ =>
    (differentiableOn_halfPlane_moebius _).continuousOn
  have h1 : ContinuousOn (fun z => ∑ γ ∈ S, deriv (moebius (ι γ)) z *
      conj (deriv (moebius (ι γ)) z) * l (moebius (ι γ) z) (j γ⁻¹ (moebius (ι γ) z) * a))
      upperHalfPlaneSet := by
    refine continuousOn_finsetSum _ fun γ _ => ((continuousOn_deriv_moebius _).mul
      (continuous_conj.comp_continuousOn (continuousOn_deriv_moebius _))).mul ?_
    exact (hlc.comp_continuousOn (hm γ)).clm_apply (((hj _).comp (hm γ)
      fun z => moebius_mem _).mul continuousOn_const)
  refine ((h1.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).congr ?_).continuousWithinAt
  exact hS.mono fun w hw => (dualAverage_apply_eq_sum hw hl a).symm

/-- A smooth function with compact support in the half-plane. -/
structure IsTestFunction (v : ℂ → A) : Prop where
  contDiff : ContDiff ℝ ∞ v
  hasCompactSupport : HasCompactSupport v
  tsupport_subset : tsupport v ⊆ upperHalfPlaneSet

/-- A holomorphic form with values in the dual of the bundle of a factor of automorphy. -/
structure IsDualForm (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (φ : ℂ → A →L[ℂ] ℂ) : Prop where
  differentiableOn : ∀ a, DifferentiableOn ℂ (fun z => φ z a) upperHalfPlaneSet
  deriv_mul : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ a,
    deriv (moebius (ι γ)) z * φ (moebius (ι γ) z) a = φ z (j γ z * a)

/-- **Duality.**  If a holomorphic form of the dual factor is zero as soon as its integrals against
the functions `ε k` are, then a functional that vanishes on the averages of the `ε k` and on `∂̄` of
the averages of test functions vanishes on all averages. -/
theorem integral_average_eq_zero {κ : Type*} {ε : κ → ℂ → A} (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (hdual : ∀ φ, IsDualForm ι j φ → (∀ k, ∫ z in upperHalfPlaneSet, φ z (ε k z) = 0) →
      ∀ z ∈ upperHalfPlaneSet, φ z = 0)
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) (hl : Function.support l ⊆ L)
    (hlc : Continuous l)
    (h0 : ∀ v, IsTestFunction v →
      ∫ z in upperHalfPlaneSet, l z (average ι (barFactor ι j) (dzbar v) z) = 0)
    (hε : ∀ k, IsTestFunction (ε k))
    (h1 : ∀ k, ∫ z in upperHalfPlaneSet, l z (average ι (barFactor ι j) (ε k) z) = 0)
    (hM : IsCompact M) (hMU : M ⊆ upperHalfPlaneSet) (hg : Function.support g ⊆ M)
    (hgc : Continuous g) :
    ∫ z in upperHalfPlaneSet, l z (average ι (barFactor ι j) g z) = 0 := by
  have hjc : ∀ γ, ContinuousOn (barFactor ι j γ) upperHalfPlaneSet := fun γ =>
    (continuous_conj.comp_continuousOn (continuousOn_deriv_moebius _)).smul (hjh γ).continuousOn
  set φ := dualAverage ι (barFactor ι j) l with hφ
  have hφc := continuousOn_dualAverage h hL hLU hl hjc hlc
  have hφ0 := hdual φ ⟨fun a => ?_, fun γ z hz a => dualAverage_moebius hj h hL hLU hl γ hz a⟩
    fun k => ?_
  · rw [setIntegral_average h hL hLU hl hM hMU hg hjc hlc hgc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by rw [← hφ, hφ0 z hz, zero_apply]
  · have hw : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ upperHalfPlaneSet →
        ∫ z, φ z a * wirtingerBar f z = 0 := fun f hf hfc hfs => by
      have hv : ContDiff ℝ ∞ fun z => f z • a := hf.smul contDiff_const
      have hvs : tsupport (fun z => f z • a) ⊆ tsupport f := tsupport_smul_subset_left f fun _ => a
      have h1 := h0 _ ⟨hv, hfc.smul_right, hvs.trans hfs⟩
      have hd : dzbar (fun z => f z • a) = fun z => wirtingerBar f z • a := funext fun z =>
        (dz_smul_vec a ((hf.differentiable (by simp)) z)).2
      have hsub : Function.support (dzbar fun z => f z • a) ⊆ tsupport f := fun w hw =>
        hvs (by_contra fun hn => hw (dz_of_notMem_tsupport hn).2)
      rw [setIntegral_average h hL hLU hl hfc hfs hsub hjc hlc ?_] at h1
      · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet), ← h1]
        · refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z _ => ?_
          simp only [hd, map_smul, smul_eq_mul, mul_comm]
          rfl
        · intro z hz
          rw [← dzbar_eq_wirtingerBar, (dz_of_notMem_tsupport fun hm => hz (hfs hm)).2, mul_zero]
      · rw [hd]
        exact (contDiff_wirtinger hf).2.continuous.smul continuous_const
    obtain ⟨k, hk, hke⟩ := exists_differentiableOn_ae_eq isOpen_upperHalfPlaneSet
      ((hφc a).locallyIntegrableOn isOpen_upperHalfPlaneSet.measurableSet) hw
    refine hk.congr fun z hz => ?_
    exact Measure.eqOn_open_of_ae_eq hke isOpen_upperHalfPlaneSet (hφc a) hk.continuousOn hz
  · rw [← h1 k, setIntegral_average h hL hLU hl (hε k).hasCompactSupport (hε k).tsupport_subset
      (subset_tsupport _) hjc hlc (hε k).contDiff.continuous]

end FurtherTheory.Faithful

end
