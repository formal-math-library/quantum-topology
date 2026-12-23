/-
Solutions of class L²_1 of equations of Cauchy-Riemann type on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.SquareBound
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SmoothSolutions

/-!
# Regularity on a punctured surface

A function of class `L²_1` on a punctured surface whose image under `f ↦ df(X) + i df(iX) + T f` is
smooth is smooth itself, because it is a weak solution of a system of Dirac type.  On an end it is
bounded by its square integral and the image.  So solutions of class `L²_1` are among the functions
on which the operators act if their right-hand sides are.

## Main results

* `FarFloer.Taubes.exists_isJet_of_surfaceMap_ae_eq`: smoothness.
* `FarFloer.Taubes.exists_norm_le_halfCylinder`: the size at an end.
* `FarFloer.Taubes.IsSurfacePotential.exists_mem_surfaceFields`: solutions of class `L²_1`.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology ENNReal InnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {f g : v.Domain → ℂ}
  {p : v.Domain} [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

/-- The square integral over an end of a function on a half-cylinder. -/
theorem exists_lintegral_loop_le (hp : p ∈ v.punctures) : ∃ R₀, ∀ R ≥ R₀, ∀ (f : v.Domain → ℂ)
    {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u),
      (∀ x > R, ∀ t, u x t = f (halfCylinder v p (σ p) x t)) → ∫⁻ x in Ioi R, ‖hu.loop x‖ₑ ^ 2 ≤
        ∫⁻ z : surface v, ‖f z‖ₑ ^ 2 ∂(surfaceMetric hX).volume := by
  obtain ⟨R₀, hR₀⟩ := exists_setLIntegral_endStrip hX hp
  refine ⟨R₀, fun R hR f u hu h => ?_⟩
  refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral
    {z : surface v | (z : v.Domain) ∈ endMap v p (σ p) '' endStrip (σ p) R} _)
  rw [hR₀ R hR fun z => ‖f z‖ₑ ^ 2]
  have h1 {ζ : ℂ} (hζ : ζ ∈ endStrip (σ p) R) :
      f (endMap v p (σ p) ζ) = u (σ p * ζ.re) (σ p * ζ.im) := by
    have h2 : ((σ p : ℤ) : ℂ) * ((σ p * ζ.re : ℝ) + (σ p * ζ.im : ℝ) * I) = ζ := by
      rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h, Complex.ext_iff]
    rw [h _ hζ.1, halfCylinder, h2]
  rw [setLIntegral_congr_fun (measurableSet_endStrip R) fun ζ hζ => congrArg (‖·‖ₑ ^ 2) (h1 hζ)]
  rcases Int.units_eq_one_or (σ p) with h2 | h2
  · have h3 := hu.setLIntegral_enorm_sq (measurableSet_Ioi (a := R))
    rw [h2]
    simpa [endStrip] using h3.symm
  · have hw : IsPeriodicField fun x t => u (-x) (-t) :=
      ⟨hu.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd.neg), fun x t => by
        rw [neg_add]
        exact (hu.periodic (-x)).sub_eq (-t)⟩
    have h3 := hw.setLIntegral_enorm_sq (measurableSet_Iio (a := -R))
    have h4 (x : ℝ) : ‖hw.loop x‖ₑ = ‖hu.loop (-x)‖ₑ := by
      have h5 : ‖hw.loop x‖ ^ 2 = ‖hu.loop (-x)‖ ^ 2 := by
        have h6 : Function.Periodic (fun t => ‖u (-x) t‖ ^ 2) 1 := fun t => by
          dsimp only
          rw [hu.periodic (-x) t]
        rw [hw.norm_loop_sq, hu.norm_loop_sq,
          intervalIntegral.integral_comp_neg fun t => ‖u (-x) t‖ ^ 2]
        simpa using h6.intervalIntegral_add_eq (-1) 0
      rw [← ofReal_norm, ← ofReal_norm, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h5]
    have h5 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (measurableSet_Ioi (a := R)) (f := fun x => ‖hu.loop x‖ₑ ^ 2)
      (hu.continuous_loop.enorm.measurable.pow_const 2)
    have h6 : endStrip (-1) R = {ζ | ζ.re ∈ Iio (-R) ∧ ζ.im ∈ Ico 0 1} := by
      ext ζ
      simp [endStrip, lt_neg]
    simp only [h4] at h3
    rw [h2, h6]
    simpa using h5.symm.trans (by simpa using h3.symm)

/-- **The size of a square integrable function at an end**, by its image under the operator. -/
theorem exists_norm_le_halfCylinder (hp : p ∈ v.punctures) {C : ℝ} (hT : ∀ z, ‖T z‖ ≤ C)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior)
    (hf2 : MemLp (fun z : surface v => f z) 2 (surfaceMetric hX).volume) : ∃ K ≥ 0, ∃ R, ∀ x > R,
      ∀ M, (∀ y, |y - x| ≤ 2 → ∀ t,
        ‖surfaceOperator v X T f (halfCylinder v p (σ p) y t)‖ ≤ M) →
          ∀ t, ‖f (halfCylinder v p (σ p) x t)‖ ≤ K * (1 + M) := by
  obtain ⟨R₁, hR₁⟩ := exists_cylinderOperator hX hp
  obtain ⟨hw1, hw2⟩ := hR₁ f hf
  obtain ⟨R₂, hR₂⟩ := exists_lintegral_loop_le hX hp
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT p)
  obtain ⟨K, hK⟩ := exists_norm_le_of_integral hC
  set w : ℝ → ℝ → ℂ := fun x t => f (halfCylinder v p (σ p) x t)
  set χ : ℝ → ℝ := fun x => Real.smoothTransition (x - (R₁ + 1))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχ0 (x : ℝ) (hx : x ≤ R₁ + 1) : χ x = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)
  have hχ1 (x : ℝ) (hx : R₁ + 2 < x) : χ x = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hu := isPeriodicField_cutoff (f := w) (lt_add_one R₁) hw1
    (fun x _ t => congrArg f (halfCylinder_add_one x t)) hχ hχ0
  have huw (x : ℝ) (hx : R₁ + 2 < x) (t : ℝ) : χ x • w x t = w x t := by rw [hχ1 x hx, one_smul]
  set E := ∫⁻ z : surface v, ‖f z‖ₑ ^ 2 ∂(surfaceMetric hX).volume
  have hE : E ≠ ⊤ := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (f := fun z : surface v => f z)
      (μ := (surfaceMetric hX).volume) (p := 2) two_ne_zero
    have h2 : E = eLpNorm (fun z : surface v => f z) 2 (surfaceMetric hX).volume ^ 2 := by
      simpa [E] using h1.symm
    rw [h2]
    exact ENNReal.pow_ne_top hf2.2.ne
  refine ⟨|K| * (1 + √E.toReal), by positivity, max R₁ R₂ + 4, fun x hx M hM t => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (by simp) 0)
  have hx1 : R₁ + 4 < x := (add_le_add_left (le_max_left _ _) 4).trans_lt hx
  have hx2 : R₂ + 4 < x := (add_le_add_left (le_max_right _ _) 4).trans_lt hx
  have h1 := hK hu (σ := x) (M := √E.toReal + M) (by positivity) (fun y hy t => ?_) ?_ t
  · rw [huw x (by linarith)] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self K) ?_ (by positivity) (abs_nonneg K)
    nlinarith [Real.sqrt_nonneg E.toReal]
  · have hy1 : R₁ + 2 < y := by linarith [(abs_le.1 hy).1]
    have h2 := hw2 T y (by linarith) t
    have h3 : dbarField (fun x t => χ x • w x t) y t = deriv (fun x => w x t) y +
        I * deriv (w y) t := by
      have h4 : (fun x => χ x • w x t) =ᶠ[𝓝 y] fun x => w x t := by
        filter_upwards [Ioi_mem_nhds hy1] with x hx
        exact huw x hx t
      have h5 : (fun t => χ y • w y t) = w y := funext (huw y hy1)
      change deriv (fun x => χ x • w x t) y + I * deriv (fun t => χ y • w y t) t = _
      rw [h4.deriv_eq, h5]
    have h4 : ‖endPotential v l T p (σ p) y t‖ ≤ C := by
      rw [endPotential, norm_smul, norm_smul, norm_endTurn]
      have h5 : ‖((σ p : ℤ) : ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h]
      rw [h5, one_mul, one_mul]
      exact hT _
    rw [cylinderOperator] at h2
    rw [h3, huw y hy1, eq_sub_of_add_eq h2]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))))
    have h5 : ‖((σ p : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h]
    rw [norm_mul, norm_mul, norm_endTurn, h5, one_mul, one_mul]
    linarith [hM y hy t, Real.sqrt_nonneg E.toReal]
  · have h2 := hR₂ (max (R₁ + 2) R₂) (le_max_right _ _) f hu fun x hx t =>
      huw x ((le_max_left _ _).trans_lt hx) t
    have h3 : ENNReal.ofReal (∫ y in Icc (x - 2) (x + 2), ‖hu.loop y‖ ^ 2) ≤ E := by
      have h4 : IntegrableOn (fun y => ‖hu.loop y‖ ^ 2) (Icc (x - 2) (x + 2)) :=
        (hu.continuous_loop.norm.pow 2).integrableOn_Icc
      rw [ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun y => sq_nonneg _)]
      have h5 : Icc (x - 2) (x + 2) ⊆ Ioi (max (R₁ + 2) R₂) := fun y hy => by
        have h6 : x - 2 ≤ y := hy.1
        show max (R₁ + 2) R₂ < y
        exact max_lt (by linarith) (by linarith)
      refine (le_of_eq (lintegral_congr fun y => ?_)).trans ((lintegral_mono_set h5).trans h2)
      exact (ENNReal.ofReal_pow (norm_nonneg _) 2).trans (congrArg (· ^ 2) (ofReal_norm _))
    refine ((ENNReal.ofReal_le_iff_le_toReal hE).1 h3).trans ?_
    nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := E)), Real.sqrt_nonneg E.toReal]

/-- **Square integrable solutions** grow at most as fast as their right-hand sides. -/
theorem isBigO_exp_abs_of_memLp (hp : p ∈ v.punctures) {C : ℝ} (hT : ∀ z, ‖T z‖ ≤ C)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior)
    (hf2 : MemLp (fun z : surface v => f z) 2 (surfaceMetric hX).volume) {b : ℝ} (hb : 0 ≤ b)
    (hg : surfaceOperator v X T f =O[𝓝[≠] p]
      fun z => Real.exp (b * |(endCoordinate v p (σ p) z).re|)) :
    f =O[𝓝[≠] p] fun z => Real.exp (b * |(endCoordinate v p (σ p) z).re|) := by
  have h0 := eventuallyEq_exp_abs_re p (σ p) (-b)
  rw [neg_neg] at h0
  refine IsBigO.congr' ?_ .rfl h0
  replace hg := hg.congr' .rfl h0.symm
  rw [isBigO_exp_iff] at hg ⊢
  have h1 : -(((σ p : ℤ) : ℝ) * (σ p * -b)) = b := by
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul, neg_neg]
  rw [h1] at hg ⊢
  obtain ⟨B, R, h⟩ := hg
  obtain ⟨K, hK, R', h'⟩ := exists_norm_le_halfCylinder hX hp hT hf hf2
  refine ⟨K * (1 + |B| * Real.exp (b * 2)), max (R + 2) (max R' 0), fun x hx t => ?_⟩
  have hx1 : R + 2 < x := (le_max_left _ _).trans_lt hx
  have hx2 : R' < x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
  have hx3 : 0 < x := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx
  refine (h' x hx2 (|B| * Real.exp (b * (x + 2))) (fun y hy t => ?_) t).trans ?_
  · have hy1 := abs_le.1 hy
    refine (h y (by linarith) t).trans (mul_le_mul (le_abs_self B) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by linarith) hb)) (Real.exp_pos _).le (abs_nonneg B))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have h2 : 1 ≤ Real.exp (b * x) := Real.one_le_exp (by positivity)
    rw [mul_add, Real.exp_add, add_mul, one_mul]
    linarith

variable [CompactSpace v.Domain]

/-- **Regularity.**  A function of class `L²_1` with a smooth image is smooth. -/
theorem exists_isJet_of_surfaceMap_ae_eq
    (hT : MemLp (fun z : surface v => T z) ∞ (surfaceMetric hX).volume)
    (hTs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ T v.interior) {g : surface v → ℂ}
    (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g) {K : SobolevField hX}
    (hK : surfaceMap hX hT K =ᵐ[(surfaceMetric hX).volume] g) :
    ∃ u : surface v → ℂ, (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet K.1 u := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  set F' := halfBundle hX
  set γ : Fin 2 → ℂ →L[ℝ] ℂ := ![.id ℝ ℂ, mulI]
  obtain ⟨k⟩ : Nonempty (surfaceMetric hX).Index := ⟨()⟩
  set c : Fin 2 → surface v → ℝ := fun i z => (surfaceMetric hX).connection k i z 1 0
  have hc (i : Fin 2) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (c i) := fun z => by
    refine ((surfaceMetric hX).contMDiffAt_leviCivita (k := k) (mem_univ z) i 1 0)
      |>.congr_of_eventuallyEq (.of_forall fun z => ?_)
    rw [← (surfaceMetric hX).sum_turn_mul_connection]
    change _ = ∑ b, (1 : Matrix (Fin 2) (Fin 2) ℝ) i b * c b z
    simp [Matrix.one_apply]
  -- the part of order zero
  set Y : surface v → ℂ →L[ℝ] ℂ := fun z => T z + (c 1 z • .id ℝ ℂ - c 0 z • mulI)
  have hY : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ Y := by
    refine ContMDiff.add (fun z => contMDiffAt_subtype_iff.2
      (hTs.contMDiffAt (isOpen_punctured.mem_nhds z.2))) ?_
    exact ((hc 1).smul contMDiff_const).sub ((hc 0).smul contMDiff_const)
  obtain ⟨w, hw, hKw⟩ := exists_contMDiff_ae_eq_of_weakSolution (isLocalFrameOn_surfaceFrame hX)
    isDiracSymbol_surface.adjoint hY (Lp.memLp (F.jetValue K)) hg fun φ hφ hφc => by
      have hψ : F'.IsSmooth φ := fun _ => hφ.contMDiffOn
      obtain ⟨J, hJ⟩ := hψ.exists_isJet hφc
      have h1 := (isParallelSymbol_surface hX).inner_diracOperator (B := 0) K J
      have h2 : surfaceMap hX hT K = _ := F.diracOperator_eq_add K
      rw [← sub_eq_iff_eq_add] at h2
      rw [← h2, inner_sub_left, sub_eq_iff_eq_add] at h1
      rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
        (L2.integrable_inner _ _)] at h1
      refine Eq.trans (integral_congr_ae ?_) (h1.symm.trans (integral_congr_ae ?_))
      · have h5 : F'.formalAdjoint γ 0 J = F'.diracOperator
            (fun i => -ContinuousLinearMap.adjoint (γ i)) 0 J := by
          rw [MetricBundle.formalAdjoint, map_zero]
        rw [h5]
        filter_upwards [hJ.coeFn_diracOperator fun i => -ContinuousLinearMap.adjoint (γ i),
          hJ.fst_ae_eq, coeFn_fieldMulL hT (F.jetValue K)] with z h3 h4 h6
        have h7 (i : Fin 2) : F'.deriv i φ z =
            frameDeriv (surfaceFrame X) i φ z - c i z • (I * φ z) := by
          have h8 : F'.deriv i φ z = frameDeriv (surfaceFrame X) i φ z +
            -c i z • (I * φ z) := rfl
          rw [h8, neg_smul, sub_eq_add_neg]
        have h8 : F'.jetValue J z = φ z := h4
        rw [h3, h8, h6]
        set a := F.jetValue K z
        have h9 : Y z a = T z a + (c 1 z • a - c 0 z • (I * a)) := rfl
        have h11 (i : Fin 2) (p : ℂ) : ⟪a, (-ContinuousLinearMap.adjoint (γ i)) p⟫_ℝ =
            -⟪γ i a, p⟫_ℝ := by
          rw [neg_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
        have h12 : γ 0 a = a := rfl
        have h13 : γ 1 a = I * a := rfl
        have h14 : (![.id ℝ ℂ, mulI] : Fin 2 → ℂ →L[ℝ] ℂ) = γ := rfl
        simp only [h14, Fin.sum_univ_two, h7, h9, inner_add_right, h11, h12, h13]
        simp [Complex.inner]
        ring
      · filter_upwards [hK, hJ.fst_ae_eq] with z h3 h4
        rw [h3]
        exact congrArg _ h4
  have h1 : F.IsSmooth w := MetricBundle.isSmooth_trivial.2 hw
  exact ⟨_, h1, hKw, ((MetricBundle.isLocalJet_jet K).congr hKw (ae_eq_refl _)).ae_eq
    h1.isLocalJet⟩

variable (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
include hA

/-- **Solutions of class `L²_1` are official solutions.** -/
theorem IsSurfacePotential.exists_mem_surfaceFields (hg : g ∈ surfaceFields v σ)
    {K : SobolevField hX} (hK : surfaceMap hX (hT.memLp hX) K =ᵐ[(surfaceMetric hX).volume]
      fun z => g z) : ∃ f ∈ surfaceFields v σ, surfaceOperator v X T f = g ∧
        (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K =ᵐ[(surfaceMetric hX).volume]
          fun z => f z := by
  obtain ⟨u, hu⟩ := exists_isJet_of_surfaceMap_ae_eq hX (hT.memLp hX) hT.contMDiffOn
    (fun z => contMDiffAt_subtype_iff.2 (hg.2.1.contMDiffAt (isOpen_punctured.mem_nhds z.2))) hK
  obtain ⟨f, hfu, hf0⟩ : ∃ f : v.Domain → ℂ, (∀ z : surface v, f z = u z) ∧
      ∀ z ∈ v.punctures, f z = 0 :=
    ⟨Function.extend Subtype.val u 0, fun z => Subtype.val_injective.extend_apply _ _ _,
      fun z hz => Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => w.2 (hw ▸ hz)⟩
  rw [← funext hfu] at hu
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior := fun z hz =>
    (contMDiffAt_subtype_iff (x := (⟨z, hz⟩ : surface v)).1
      (MetricBundle.isSmooth_trivial.1 hu.isSmooth _)).contMDiffWithinAt
  have h0 : (fun z : surface v => surfaceOperator v X T f z) = fun z : surface v => g z := by
    refine (Continuous.ae_eq_iff_eq (surfaceMetric hX).volume ?_ ?_).1
      ((surfaceMap_ae_eq hX (hT.memLp hX) hu).symm.trans hK)
    · exact (contMDiffOn_surfaceOperator (fun _ => exists_isCoordinate hX) hT.contMDiffOn
        hf).continuousOn.domRestrict
    · exact hg.2.1.continuousOn.domRestrict
  have h1 : surfaceOperator v X T f = g := funext fun z => by
    by_cases hz : z ∈ v.interior
    · exact congrFun h0 ⟨z, hz⟩
    · rw [surfaceOperator_eq_zero fun h => absurd h hz, hg.1 z (not_not.1 hz)]
  obtain ⟨C, hC⟩ := hT.exists_norm_le
  have h2 (p : v.Domain) (hp : p ∈ v.punctures) (ε : ℝ) (hε : ε > 0) :
      f =O[𝓝[≠] p] fun z => Real.exp (ε * |(endCoordinate v p (σ p) z).re|) :=
    isBigO_exp_abs_of_memLp hX hp hC hf ((memLp_congr_ae hu.fst_ae_eq).1 (Lp.memLp _)) hε.le
      (h1 ▸ isBigO_exp_abs_of_mem_surfaceFields hg hp hε)
  refine ⟨f, ⟨hf0, hf, fun p hp => ⟨fun h => ?_, fun h ε hε => ?_⟩⟩, h1, hu.fst_ae_eq⟩
  · obtain ⟨δ, hδ, h3⟩ := hT.exists_isBigO hX hp (hA p hp) hf (h2 p hp) (by
      obtain ⟨δ, hδ, h3⟩ := (hg.2.2 p hp).1 h
      refine ⟨δ, hδ, h1 ▸ h3.congr' .rfl ?_⟩
      simpa [h] using eventuallyEq_exp_abs_re p (σ p) δ)
    exact ⟨δ, hδ, h3.congr' .rfl (by simpa [h] using (eventuallyEq_exp_abs_re p (σ p) δ).symm)⟩
  · exact (h2 p hp ε hε).congr' .rfl (by
      simpa [h] using (eventuallyEq_exp_abs_re p (σ p) (-ε)).symm)

end FarFloer.Taubes
