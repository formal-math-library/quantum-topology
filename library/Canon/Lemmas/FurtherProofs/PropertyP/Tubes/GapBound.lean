/-
The linearised equation at a flat connection on a cylinder with a short gap and a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CriticalForm
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceInterior
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapPath
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.SliceBound

/-!
# The linearised equation on a cylinder with a short gap

On the product of the line with a closed three-manifold the perturbation is a term of the
connections on the slices, which is switched off in a short interval of times.  At a connection
which is flat off a hole of the term, the linearised equation bounds the derivative of the term, up
to the integral of the product of the covariant exterior derivative with itself.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.exists_gaugeTransform_zero`: the temporal gauge.
* `FurtherProofs.PropertyP.SliceTerm.gap_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function which moves slowly and is bounded off a short interval is small on the interval in
the mean. -/
private theorem setIntegral_le_of_gap {κ g : ℝ → ℝ} {a C M T : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hκ : Integrable κ) (hg : Integrable g) (hg0 : ∀ t, 0 ≤ g t)
    (hT : 0 ≤ T) (h : ∀ s t, κ t ≤ 2 * κ s + 2 * (|t - s| * (M * T)))
    (h' : ∀ s, a ≤ |s| → κ s ≤ C * g s) :
    (∫ t in Icc (-a) a, κ t ≤ 2 * a * (2 * C * (∫ t, g t) + 6 * M * T)) ∧
      ∫ t, κ t ≤ (∫ t in Icc (-a) a, κ t) + C * ∫ t, g t := by
  have h1 : ∀ t ∈ Icc (-a) a, κ t ≤ 2 * C * (∫ t, g t) + 6 * M * T := fun t ht => by
    have h2 : ∫ s in Icc a (a + 1), κ t ≤ ∫ s in Icc a (a + 1), (2 * C * g s + 6 * M * T) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        ((hg.const_mul _).integrableOn.add (integrableOn_const (by simp))) measurableSet_Icc
          fun s hs => (h s t).trans (add_le_add ?_ ?_)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h' s (hs.1.trans (le_abs_self s))) zero_le_two
      · have h3 : |t - s| ≤ 3 := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
        nlinarith [mul_nonneg hM hT]
    have h3 : ∫ s in Icc a (a + 1), g s ≤ ∫ s, g s := setIntegral_le_integral hg (.of_forall hg0)
    rw [integral_add (hg.const_mul _).integrableOn (integrableOn_const (by simp)),
      integral_const_mul, setIntegral_const, setIntegral_const, Measure.real, Real.volume_Icc,
      add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul, one_smul] at h2
    exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) le_rfl)
  constructor
  · refine (setIntegral_mono_on hκ.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
      h1).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  · rw [← integral_add_compl measurableSet_Icc hκ]
    refine add_le_add le_rfl ?_
    rw [← integral_const_mul]
    refine (setIntegral_mono_on hκ.integrableOn (hg.const_mul C).integrableOn
      measurableSet_Icc.compl fun t ht => h' t ?_).trans (setIntegral_le_integral (hg.const_mul C)
        (.of_forall fun t => mul_nonneg hC (hg0 t)))
    exact le_of_not_gt fun h => ht (abs_le.1 h.le)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The support of the covariant exterior derivative. -/
theorem covExtDeriv_eq_zero_of_notMem (he : IsLocalFrameOn I E ∞ e univ) (A : ι → M → ℍ[ℝ])
    {a : ι → M → ℍ[ℝ]} {K : Set M} (hK : IsClosed K) (ha : ∀ i, ∀ x ∉ K, a i x = 0) {x : M}
    (hx : x ∉ K) (i j : ι) : covExtDeriv he A a i j x = 0 := by
  have h1 : ∀ k l, frameDeriv e k (a l) x = 0 := fun k l =>
    frameDeriv_eq_zero_of_notMem_tsupport e k fun h => hx
      (closure_minimal (fun y (hy : a l y ≠ 0) => by_contra fun h => hy (ha l y h)) hK h)
  simp [covExtDeriv, extDeriv, h1, ha _ x hx, Ring.lie_def]

end

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {B v : Fin 4 → ℝ × N → ℍ[ℝ]}

/-- **The temporal gauge** on the cylinder. -/
theorem IsConnectionOver.exists_gaugeTransform_zero (hB : IsConnectionOver (𝓡 3) q univ B)
    (ht : IsTwist f.toFun q) : ∃ u : ℝ × N → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧
      (∀ t, (fun y => u (t, y)) ∈ gaugeGroup (𝓡 3) q) ∧
      IsConnectionOver (𝓡 3) q univ (gaugeTransform (cylinderFrame f.toFun) u B) ∧
      (∀ p, gaugeTransform (cylinderFrame f.toFun) u B 0 p = 0) ∧
      (∀ t, timeSlice (gaugeTransform (cylinderFrame f.toFun) u B) t =
        gaugeTransform f.toFun (fun y => u (t, y)) (timeSlice B t)) ∧
      ∀ v, IsConnectionOver (𝓡 3) q univ v →
        IsConnectionOver (𝓡 3) q univ fun i p => (u p)⁻¹ * v i p * u p := by
  have hp := hB.isConnectionPath contDiff_id fun _ => mem_univ _
  obtain ⟨u, hus, hu, hud, hs, -⟩ := PropertyP.exists_temporalGauge (e := f) (q := q)
    (B := timeSlice B) (γ := fun t y => B 0 (t, y)) ht.norm_eq_one hp.contMDiff
    (fun p => hB.contMDiffAt 0 p (mem_univ _)) (fun t y => hB.re_eq_zero 0 (t, y) (mem_univ _))
    fun t g y => hB.smul 0 g t y (mem_univ _)
  have hud' : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × N => u p.1 p.2) p := fun p => (hus p).mdifferentiableAt (by simp)
  have h0 (p) : gaugeTransform (cylinderFrame f.toFun) (fun p => u p.1 p.2) B 0 p = 0 := by
    have h1 : u p.1 p.2 ≠ 0 := ne_zero_of_mem_gaugeGroup (hu p.1) p.2
    rw [gaugeTransform, frameDeriv_cylinderFrame_zero (hud' p), (hud p.1 p.2).deriv]
    simp only [neg_mul, mul_neg, mul_assoc, Prod.mk.eta, add_neg_cancel]
  have h1 : ∀ t, timeSlice (gaugeTransform (cylinderFrame f.toFun) (fun p => u p.1 p.2) B) t =
      gaugeTransform f.toFun (u t) (timeSlice B t) := fun t => funext₂ fun i y => by
    rw [timeSlice, gaugeTransform, frameDeriv_cylinderFrame_succ (hud' _)]
    rfl
  have h2 : ∀ v, IsConnectionOver (𝓡 3) q univ v →
      IsConnectionOver (𝓡 3) q univ fun i p => (u p.1 p.2)⁻¹ * v i p * u p.1 p.2 := fun v hv => by
    have h3 : ∀ (i : Fin 4) t, IsConnection (𝓡 3) q fun (_ : Fin 3) y =>
        (u t y)⁻¹ * v i (t, y) * u t y := fun i t =>
      IsConnection.conj (A := fun (_ : Fin 3) y => v i (t, y)) (fun _ => ⟨fun y =>
        (hv.contMDiffAt i (t, y) (mem_univ t)).comp y
          (contMDiff_const.prodMk contMDiff_id).contMDiffAt,
        fun y => hv.re_eq_zero i (t, y) (mem_univ t), fun g y => hv.smul i g t y (mem_univ t)⟩)
          ht f.isFrame (hu t)
    have h4 : ∀ p : ℝ × N, (u p.1 p.2)⁻¹ = star (u p.1 p.2) := fun p =>
      InstantonFloer.Closed.inv_eq_star_of_mem_gaugeGroup (g := u p.1) ⟨(hu _).1, (hu _).2.1⟩ p.2
    refine ⟨fun i p _ => ?_, fun i p _ => (h3 i p.1 0).2.1 p.2, fun i g t y _ => (h3 i t 0).2.2 g y⟩
    simp only [h4]
    exact isSmoothFamily_mul (isSmoothFamily_mul (isSmoothFamily_star hus)
      (G := fun t y => v i (t, y)) fun p => hv.contMDiffAt i p (mem_univ _)) hus p
  refine ⟨fun p => u p.1 p.2, hus, hu, ⟨fun i p _ => ?_, fun i p _ => ?_, fun i g t y _ => ?_⟩, h0,
    h1, h2⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [show gaugeTransform (cylinderFrame f.toFun) (fun p => u p.1 p.2) B 0 = fun _ => 0 from
        funext h0]
      exact contMDiffAt_const
    · exact (hs i p).congr_of_eventuallyEq (.of_forall fun p => congrFun₂ (h1 p.1) i p.2)
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [h0]
      rfl
    · exact (congrArg (fun a : ℍ[ℝ] => a.re) (congrFun₂ (h1 p.1) i p.2)).trans
        (((hp.isConnection p.1).gaugeTransform ht f.isFrame (hu p.1) i).2.1 p.2)
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [h0, h0, mul_zero, zero_mul]
    · have h3 := congrFun₂ (h1 t) i
      simp only [timeSlice] at h3
      rw [h3, h3]
      exact ((hp.isConnection t).gaugeTransform ht f.isFrame (hu t) i).2.2 g y

variable [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N] [Fintype G]
  {S : SliceTerm f.isFrame q} {O : Set (ℝ × N)} (hO : S.IsHole O)
  (hB : IsConnectionOver (𝓡 3) q univ B)
  (hF : ∀ p ∉ O, ∀ i : Fin 3, curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ p = 0)
  (ht : IsTwist f.toFun q) (hv : IsConnectionOver (𝓡 3) q univ v) {a r C : ℝ}
  (hS0 : S.toFun (timeSlice B a) = 0) (hcr : ∀ t, a ≤ |t| → S.IsCritical (timeSlice B t))
  (hOa : ∀ p ∈ O, |p.1| < a) (hvr : ∀ p : ℝ × N, r < |p.1| → ∀ i, v i p = 0) (hC : 0 ≤ C)
  (hCB : ∀ A w, S.IsCritical A → IsConnection (𝓡 3) q w →
    l2Inner f (S.deriv A w) (S.deriv A w) ≤ C * ∫ y, ∑ i,
      ‖covExtDeriv f.isFrame A w (i + 1) (i + 2) y + S.deriv A w i y‖ ^ 2 ∂frameVolume f.toFun)
  {ρ : ℝ → ℝ} (hρ : IsGap a ρ) (hρc : Continuous ρ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
  (haC : 32 * a * (2 * C + 3 * ((4 * S.majorant.bound) ^ 2 + 1)) ≤ 1)
  {E Z k : Fin 3 → ℝ × N → ℍ[ℝ]}
  (hE : ∀ i, E i = covExtDeriv (isLocalFrameOn_cylinderFrame f.isFrame) B v 0 i.succ)
  (hZ : ∀ i, Z i = covExtDeriv (isLocalFrameOn_cylinderFrame f.isFrame) B v (i + 1).succ
    (i + 2).succ)
  (hk : ∀ i p, k i p = S.deriv (timeSlice B p.1) (timeSlice v p.1) i p.2)
include hO hB hF ht hv hS0 hcr hOa hvr hC hCB hρ hρc ha ha1 haC hE hZ hk

open SliceTerm in
/-- The linearised equation in the temporal gauge. -/
private theorem gap_le_of_temporal (hB0 : ∀ p, B 0 p = 0) :
    ∫ p in Oᶜ, ∑ i, ‖ρ p.1 • k i p‖ ^ 2 ∂volume.prod (frameVolume f.toFun) ≤
      4 * (1 + 2 * C) * (6 * (∫ p in Oᶜ, ∑ i, ‖E i p + Z i p + ρ p.1 • k i p‖ ^ 2
        ∂volume.prod (frameVolume f.toFun)) -
          2 * ∫ p in Oᶜ, ∑ i, ⟪E i p, Z i p⟫ ∂volume.prod (frameVolume f.toFun)) := by
  set δ : Fin 3 → ℝ × N → ℍ[ℝ] := fun i p => E i p + Z i p + ρ p.1 • k i p
  have hδ : ∀ i p, δ i p = E i p + Z i p + ρ p.1 • k i p := fun _ _ => rfl
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (frameVolume f.toFun) := CompactSpace.isFiniteMeasure
  replace hS0 : ∀ t, S.toFun (timeSlice B t) = 0 := fun t =>
    (toFun_timeSlice_eq hO hB hB0 hF a t).trans hS0
  set μ := frameVolume f.toFun
  set ν : Measure (ℝ × N) := volume.prod μ
  have hBp : IsConnectionPath (𝓡 3) q (timeSlice B) :=
    hB.isConnectionPath contDiff_id fun _ => mem_univ _
  have hvp : IsConnectionPath (𝓡 3) q (timeSlice v) :=
    hv.isConnectionPath contDiff_id fun _ => mem_univ _
  have hkp := S.isConnectionPath_deriv hBp hvp
  have hBc : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (B i) := fun i p =>
    hB.contMDiffAt i p (mem_univ _)
  have hvc : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (v i) := fun i p =>
    hv.contMDiffAt i p (mem_univ _)
  -- the four forms are continuous and have compact support
  set K : Set (ℝ × N) := {p | |p.1| ≤ r}
  have hKc : IsClosed K := isClosed_le (continuous_fst.abs) continuous_const
  have hK : IsCompact K := by
    have h1 : K = Icc (-r) r ×ˢ univ := by
      ext p
      simp [K, abs_le]
    rw [h1]
    exact isCompact_Icc.prod isCompact_univ
  have hEc : ∀ i, Continuous (E i) := fun i => by
    rw [hE]
    exact (contMDiff_covExtDeriv _ hBc hvc _ _).continuous
  have hZc : ∀ i, Continuous (Z i) := fun i => by
    rw [hZ]
    exact (contMDiff_covExtDeriv _ hBc hvc _ _).continuous
  have hkc : ∀ i, Continuous (k i) := fun i => by
    rw [funext (hk i)]
    exact (hkp.contMDiff i).continuous
  have hδc : ∀ i, Continuous (δ i) := fun i => by
    rw [funext (hδ i)]
    exact ((hEc i).add (hZc i)).add ((hρc.comp continuous_fst).smul (hkc i))
  have hvK : ∀ i, ∀ p ∉ K, v i p = 0 := fun i p hp => hvr p (not_le.1 hp) i
  have hEK : ∀ i, ∀ p ∉ K, E i p = 0 := fun i p hp => by
    rw [hE]
    exact covExtDeriv_eq_zero_of_notMem _ _ hKc hvK hp _ _
  have hZK : ∀ i, ∀ p ∉ K, Z i p = 0 := fun i p hp => by
    rw [hZ]
    exact covExtDeriv_eq_zero_of_notMem _ _ hKc hvK hp _ _
  have hkK : ∀ i, ∀ p ∉ K, k i p = 0 := fun i p hp => by
    have h1 : timeSlice v p.1 = 0 := funext₂ fun j y => hvK _ (p.1, y) hp
    have h2 := S.deriv_smul 0 (hBp.isConnection p.1) (hvp.isConnection p.1)
    rw [zero_smul, zero_smul] at h2
    rw [hk, h1, h2]
    rfl
  have hδK : ∀ i, ∀ p ∉ K, δ i p = 0 := fun i p hp => by
    rw [hδ, hEK i p hp, hZK i p hp, hkK i p hp, smul_zero, add_zero, add_zero]
  have hi : ∀ {F : ℝ × N → ℝ}, Continuous F → (∀ p ∉ K, F p = 0) → Integrable F ν := fun hF h =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun p hp => h p hp)
  set M : ℝ := (4 * S.majorant.bound) ^ 2 + 1
  set T := ∫ p in Oᶜ, ∑ i, ‖E i p‖ ^ 2 ∂ν
  set D := ∫ p in Oᶜ, ∑ i, ‖δ i p‖ ^ 2 ∂ν
  have hsum : ∀ {F : Fin 3 → ℝ × N → ℍ[ℝ]}, (∀ i, Continuous (F i)) → (∀ i, ∀ p ∉ K, F i p = 0) →
      Integrable (fun p => ∑ i, ‖F i p‖ ^ 2) ν := fun hF h =>
    hi (continuous_finsetSum _ fun i _ => (hF i).norm.pow 2) fun p hp =>
      Finset.sum_eq_zero fun i _ => by rw [h i p hp, norm_zero, zero_pow two_ne_zero]
  have hE2 := hsum hEc hEK
  have hδ2 := hsum hδc hδK
  have hk2 := hsum hkc hkK
  have hT : 0 ≤ T := integral_nonneg fun p => by positivity
  have hD : 0 ≤ D := integral_nonneg fun p => by positivity
  -- integrals off the hole
  have hOm : MeasurableSet Oᶜ := hO.measurableSet.compl
  have hO' : ∀ t, MeasurableSet {y | (t, y) ∈ Oᶜ} := fun t => hOm.preimage measurable_prodMk_left
  have hs0 : ∀ (F : ℝ × N → ℝ) t, ∫ y, Oᶜ.indicator F (t, y) ∂μ =
      ∫ y in {y | (t, y) ∈ Oᶜ}, F (t, y) ∂μ := fun F t => by
    rw [← integral_indicator (hO' t)]
    rfl
  have hs1 : ∀ {F : ℝ × N → ℝ}, Integrable F ν →
      Integrable fun t => ∫ y in {y | (t, y) ∈ Oᶜ}, F (t, y) ∂μ := fun hF =>
    (hF.indicator hOm).integral_prod_left.congr (.of_forall (hs0 _))
  have hs2 : ∀ {F : ℝ × N → ℝ}, Integrable F ν →
      ∫ p in Oᶜ, F p ∂ν = ∫ t, ∫ y in {y | (t, y) ∈ Oᶜ}, F (t, y) ∂μ := fun {F} hF => by
    rw [← integral_indicator hOm, integral_prod _ (hF.indicator hOm)]
    simp only [hs0]
  -- the velocity of the derivative of the term
  have hvel : ∀ t, l2Inner f (formVelocity (fun s => S.deriv (timeSlice B s) (timeSlice v s)) t)
      (formVelocity (fun s => S.deriv (timeSlice B s) (timeSlice v s)) t) ≤
        M * ∫ y in {y | (t, y) ∈ Oᶜ}, ∑ i, ‖E i (t, y)‖ ^ 2 ∂μ := fun t => by
    have h1 : formVelocity (fun s => S.deriv (timeSlice B s) (timeSlice v s)) t =
        S.deriv (timeSlice B t) fun i y => E i (t, y) := funext₂ fun i y => by
      simp only [hE]
      exact deriv_velocity hO hB hB0 hF ht hv hS0 t i y
    have h2 : IsConnection (𝓡 3) q fun i y => E i (t, y) := by
      simp only [hE]
      exact isConnection_mixed hB hB0 ht hv hS0 t
    rw [h1]
    exact l2Inner_deriv_le_setIntegral ht (hBp.isConnection t) h2 (hO' t) fun a ha i y hy =>
      hO.deriv_eq_zero (hBp.isConnection t) ha (p := (t, y)) (not_not.1 hy) i
  set κ : ℝ → ℝ := fun t => ∫ y, ∑ i, ‖k i (t, y)‖ ^ 2 ∂μ
  have hκ : Integrable κ := hk2.integral_prod_left
  have hkt : ∀ t i, Continuous fun y => k i (t, y) := fun t i =>
    (hkc i).comp (Continuous.prodMk_right t)
  have hin : ∀ {F : N → ℝ}, Continuous F → Integrable F μ := fun hF =>
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hslow0 : ∀ s t, s ≤ t →
      ∫ y, ∑ i, ‖k i (t, y) - k i (s, y)‖ ^ 2 ∂μ ≤ (t - s) * (M * T) := fun s t hst => by
    have h1 := integral_norm_sub_sq_le (e := f)
      (A := fun s => S.deriv (timeSlice B s) (timeSlice v s)) hkp.contMDiff hst
    simp only [hk]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hst))
    have h2 := (hs1 hE2).const_mul M
    have h3 : ∀ t, 0 ≤ M * ∫ y in {y | (t, y) ∈ Oᶜ}, ∑ i, ‖E i (t, y)‖ ^ 2 ∂μ := fun t =>
      mul_nonneg (by positivity) (integral_nonneg fun y => by positivity)
    rw [show T = _ from hs2 hE2, ← integral_const_mul]
    exact (integral_mono_of_nonneg (.of_forall fun τ => l2Inner_self_nonneg _) h2.integrableOn
      (.of_forall hvel)).trans (setIntegral_le_integral h2 (.of_forall h3))
  have hslow : ∀ s t, κ t ≤ 2 * κ s + 2 * (|t - s| * (M * T)) := fun s t => by
    have h1 : ∫ y, ∑ i, ‖k i (t, y) - k i (s, y)‖ ^ 2 ∂μ ≤ |t - s| * (M * T) := by
      rcases le_total s t with h | h
      · rw [abs_of_nonneg (sub_nonneg.2 h)]
        exact hslow0 s t h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
        simp only [norm_sub_rev (k _ (t, _))]
        exact hslow0 t s h
    have h2 : ∀ s, Integrable (fun y => ∑ i, ‖k i (s, y)‖ ^ 2) μ := fun s =>
      hin (continuous_finsetSum _ fun i _ => (hkt s i).norm.pow 2)
    have h3 : Integrable (fun y => ∑ i, ‖k i (t, y) - k i (s, y)‖ ^ 2) μ :=
      hin (continuous_finsetSum _ fun i _ => ((hkt t i).sub (hkt s i)).norm.pow 2)
    have h4 : κ t ≤ ∫ y, (2 * ∑ i, ‖k i (s, y)‖ ^ 2 +
        2 * ∑ i, ‖k i (t, y) - k i (s, y)‖ ^ 2) ∂μ := by
      refine integral_mono (h2 t) (((h2 s).const_mul 2).add (h3.const_mul 2)) fun y => ?_
      beta_reduce
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 := norm_add_le (k i (s, y)) (k i (t, y) - k i (s, y))
      rw [add_sub_cancel] at h3
      nlinarith [norm_nonneg (k i (t, y)), sq_nonneg (‖k i (s, y)‖ - ‖k i (t, y) - k i (s, y)‖)]
    rw [integral_add ((h2 s).const_mul 2) (h3.const_mul 2), integral_const_mul,
      integral_const_mul] at h4
    exact h4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 zero_le_two))
  -- the slices off the gap
  set g : ℝ → ℝ := fun t =>
    ∫ y in {y | (t, y) ∈ Oᶜ}, (∑ i, ‖δ i (t, y)‖ ^ 2 + ∑ i, ‖E i (t, y)‖ ^ 2) ∂μ
  have hg0 : ∀ t, 0 ≤ g t := fun t => integral_nonneg fun y => by positivity
  have hgi : ∫ t, g t = D + T :=
    (hs2 (hδ2.add hE2)).symm.trans (integral_add hδ2.integrableOn hE2.integrableOn)
  have hfar : ∀ s, a ≤ |s| → κ s ≤ 2 * C * g s := fun s hs => by
    have h1 := hCB _ _ (hcr s hs) (hvp.isConnection s)
    have h2 : {y | (s, y) ∈ Oᶜ} = univ := eq_univ_of_forall fun y hy => (hOa _ hy).not_ge hs
    have h3 : ∀ i y, covExtDeriv f.isFrame (timeSlice B s) (timeSlice v s) (i + 1) (i + 2) y +
        S.deriv (timeSlice B s) (timeSlice v s) i y = δ i (s, y) - E i (s, y) := fun i y => by
      rw [hδ, hρ.eq_one hs, one_smul, hk, hZ, hv.covExtDeriv_succ_succ]
      abel
    simp only [h3] at h1
    rw [l2Inner] at h1
    simp only [real_inner_self_eq_norm_sq] at h1
    have h4 : κ s = ∫ y, ∑ i, ‖S.deriv (timeSlice B s) (timeSlice v s) i y‖ ^ 2 ∂μ := by
      simp only [κ, hk]
    rw [← h4] at h1
    refine h1.trans ?_
    rw [mul_comm 2 C, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h5 : ∀ {F : Fin 3 → ℝ × N → ℍ[ℝ]}, (∀ i, Continuous (F i)) →
        Integrable (fun y => ∑ i, ‖F i (s, y)‖ ^ 2) μ := fun hF =>
      hin (continuous_finsetSum _ fun i _ =>
        ((hF i).comp (Continuous.prodMk_right s)).norm.pow 2)
    simp only [g]
    rw [h2, setIntegral_univ, ← integral_const_mul]
    refine integral_mono (h5 (F := fun i p => δ i p - E i p) fun i => (hδc i).sub (hEc i))
      (((h5 hδc).add (h5 hEc)).const_mul 2) fun y => ?_
    beta_reduce
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h6 := norm_sub_le (δ i (s, y)) (E i (s, y))
    nlinarith [norm_nonneg (δ i (s, y) - E i (s, y)), sq_nonneg (‖δ i (s, y)‖ - ‖E i (s, y)‖)]
  obtain ⟨h1, h2⟩ := setIntegral_le_of_gap ha ha1 (by positivity) (by positivity : 0 ≤ M) hκ
    (hs1 (hδ2.add hE2)) hg0 hT hslow hfar
  have h3 : ∫ t in Icc (-a) a, κ t ≤ (D + T) / 8 := by
    refine h1.trans ?_
    rw [show ∫ t, ∫ y in {y | (t, y) ∈ Oᶜ}, ((fun p => ∑ i, ‖δ i p‖ ^ 2) +
      fun p => ∑ i, ‖E i p‖ ^ 2) (t, y) ∂μ = D + T from hgi]
    nlinarith [mul_nonneg ha (by positivity : 0 ≤ M), mul_nonneg (mul_nonneg ha
      (by positivity : 0 ≤ M)) hD, mul_le_mul_of_nonneg_right haC (add_nonneg hD hT)]
  -- the product with the derivative of the term
  have hkE : Integrable (fun p => ∑ i, ⟪k i p, E i p⟫) ν :=
    hi (continuous_finsetSum _ fun i _ => (hkc i).inner (hEc i)) fun p hp =>
      Finset.sum_eq_zero fun i _ => by rw [hkK i p hp, inner_zero_left]
  have h4 : ∫ p in Oᶜ, ∑ i, ⟪k i p, E i p⟫ ∂ν = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => Finset.sum_eq_zero fun i _ => by
      rw [hk, hO.deriv_eq_zero (hBp.isConnection p.1) (hvp.isConnection p.1) (not_not.1 hp),
        inner_zero_left], integral_prod _ hkE]
    have h5 := integral_eq_zero_of_hasDerivAt_of_integrable
      (hasDerivAt_integral_inner hO hB hB0 hF ht hv hS0) ?_ ?_
    · rw [integral_const_mul] at h5
      simp only [hk, hE]
      exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
    · have h6 := hkE.integral_prod_left.const_mul 2
      simp only [hk, hE] at h6
      exact h6
    · have h6 : Integrable (fun p => ∑ i : Fin 3, ⟪k i p, v i.succ p⟫) ν :=
        hi (continuous_finsetSum _ fun i _ => (hkc i).inner (hvc _).continuous) fun p hp =>
          Finset.sum_eq_zero fun i _ => by rw [hkK i p hp, inner_zero_left]
      have h7 := h6.integral_prod_left
      simp only [hk] at h7
      exact h7
  set J : Set (ℝ × N) := Icc (-a) a ×ˢ univ
  have hJ : MeasurableSet J := measurableSet_Icc.prod .univ
  have h5 : ∫ p in Oᶜ, J.indicator (fun p => ∑ i, ‖k i p‖ ^ 2) p ∂ν ≤ (D + T) / 8 := by
    refine (setIntegral_le_integral (hk2.indicator hJ) (.of_forall fun p =>
      indicator_nonneg (fun p _ => by positivity) p)).trans ?_
    rw [integral_indicator hJ, setIntegral_prod _ hk2.integrableOn]
    simpa only [setIntegral_univ] using h3
  have hEZ : Integrable (fun p => ∑ i, ⟪E i p, Z i p⟫) ν :=
    hi (continuous_finsetSum _ fun i _ => (hEc i).inner (hZc i)) fun p hp =>
      Finset.sum_eq_zero fun i _ => by rw [hEK i p hp, inner_zero_left]
  have hI1 : Integrable (fun p => 4 * ∑ i, ‖δ i p‖ ^ 2 - 5 / 4 * ∑ i, ‖E i p‖ ^ 2) ν :=
    (hδ2.const_mul 4).sub (hE2.const_mul _)
  have hI2 : Integrable (fun p => 2 * J.indicator (fun p => ∑ i, ‖k i p‖ ^ 2) p) ν :=
    (hk2.indicator hJ).const_mul 2
  have hI3 : Integrable (fun p => 4 * ∑ i, ‖δ i p‖ ^ 2 - 5 / 4 * ∑ i, ‖E i p‖ ^ 2 +
    2 * J.indicator (fun p => ∑ i, ‖k i p‖ ^ 2) p) ν := hI1.add hI2
  have h6 : ∫ p in Oᶜ, 2 * ∑ i, ⟪E i p, Z i p⟫ ∂ν ≤ ∫ p in Oᶜ, (4 * ∑ i, ‖δ i p‖ ^ 2 -
      5 / 4 * ∑ i, ‖E i p‖ ^ 2 + 2 * J.indicator (fun p => ∑ i, ‖k i p‖ ^ 2) p -
        2 * ∑ i, ⟪k i p, E i p⟫) ∂ν := by
    refine setIntegral_mono_on (hEZ.const_mul 2).integrableOn
      (hI3.sub (hkE.const_mul 2)).integrableOn hOm fun p _ => ?_
    have h7 : ∀ i, 2 * ⟪E i p, Z i p⟫ ≤ 4 * ‖δ i p‖ ^ 2 - 7 / 4 * ‖E i p‖ ^ 2 +
        2 * (1 - ρ p.1) * ⟪k i p, E i p⟫ - 2 * ⟪k i p, E i p⟫ := fun i => by
      have h8 : Z i p = δ i p - E i p - ρ p.1 • k i p := by
        rw [hδ]
        abel
      rw [h8, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
        real_inner_comm]
      have h9 := real_inner_le_norm (E i p) (δ i p)
      rw [real_inner_comm] at h9
      rw [real_inner_comm (k i p)]
      nlinarith [sq_nonneg (‖E i p‖ - 4 * ‖δ i p‖)]
    by_cases hp : |p.1| ≤ a
    · rw [indicator_of_mem (show p ∈ J from ⟨abs_le.1 hp, mem_univ _⟩)]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => (h7 i).trans ?_
      have h8 := (le_abs_self _).trans_eq (abs_mul (1 - ρ p.1) ⟪k i p, E i p⟫)
      have h9 := mul_le_mul (hρ.abs_sub_le p.1) (abs_real_inner_le_norm (k i p) (E i p))
        (abs_nonneg _) zero_le_one
      nlinarith [sq_nonneg (‖E i p‖ - 2 * ‖k i p‖)]
    · rw [indicator_of_notMem fun h => hp (abs_le.2 h.1), mul_zero, add_zero]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => (h7 i).trans ?_
      rw [hρ.eq_one (le_of_not_ge hp)]
      nlinarith [sq_nonneg ‖E i p‖]
  rw [integral_const_mul, integral_sub hI3.integrableOn (hkE.const_mul 2).integrableOn,
    integral_add hI1.integrableOn hI2.integrableOn,
    integral_sub (hδ2.const_mul 4).integrableOn (hE2.const_mul _).integrableOn, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, h4] at h6
  have h7 : ∫ p, ∑ i, ‖k i p‖ ^ 2 ∂ν ≤ (1 + 2 * C) * (D + T) := by
    rw [integral_prod _ hk2]
    refine h2.trans ?_
    rw [show ∫ t, ∫ y in {y | (t, y) ∈ Oᶜ}, ((fun p => ∑ i, ‖δ i p‖ ^ 2) +
      fun p => ∑ i, ‖E i p‖ ^ 2) (t, y) ∂μ = D + T from hgi]
    linarith
  have h8 : ∫ p in Oᶜ, ∑ i, ‖ρ p.1 • k i p‖ ^ 2 ∂ν ≤ 4 * ∫ p, ∑ i, ‖k i p‖ ^ 2 ∂ν := by
    have h9 := hk2.const_mul 4
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (.of_forall fun p => by positivity) h9.integrableOn
      (.of_forall fun p => ?_)).trans
        (setIntegral_le_integral h9 (.of_forall fun p => by positivity))
    beta_reduce
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := abs_le.1 (hρ.abs_sub_le p.1)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  refine h8.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h7.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The linearised equation on a cylinder with a short gap and a hole.** -/
theorem SliceTerm.gap_le :
    ∫ p in Oᶜ, ∑ i, ‖ρ p.1 • k i p‖ ^ 2 ∂volume.prod (frameVolume f.toFun) ≤
      4 * (1 + 2 * C) * (6 * (∫ p in Oᶜ, ∑ i, ‖E i p + Z i p + ρ p.1 • k i p‖ ^ 2
        ∂volume.prod (frameVolume f.toFun)) -
          2 * ∫ p in Oᶜ, ∑ i, ⟪E i p, Z i p⟫ ∂volume.prod (frameVolume f.toFun)) := by
  obtain ⟨u, hu, hut, hB', hB0, hBt, hconj⟩ := hB.exists_gaugeTransform_zero ht
  have hu0 : ∀ p, u p ≠ 0 := fun p => ne_zero_of_mem_gaugeGroup (hut p.1) p.2
  have hu1 : ∀ p, ‖u p‖ = 1 := fun p => (hut p.1).2.1 p.2
  have hBc := fun i p => hB.contMDiffAt i p (mem_univ _)
  have hvc := fun i p => hv.contMDiffAt i p (mem_univ _)
  have hBt' (t) : IsConnection (𝓡 3) q (timeSlice B t) := hB.isConnection_slice (mem_univ t)
  have hvt' (t) : IsConnection (𝓡 3) q (timeSlice v t) := hv.isConnection_slice (mem_univ t)
  have hn : ∀ (a : ℍ[ℝ]) p, ‖(u p)⁻¹ * a * u p‖ = ‖a‖ := fun a p => by
    rw [norm_mul, norm_mul, norm_inv, hu1 p, inv_one, one_mul, mul_one]
  have h := gap_le_of_temporal hO hB' (fun p hp i => ?_) ht (hconj v hv) (a := a) (r := r) (C := C)
    ?_ ?_ hOa (fun p hp i => ?_) hC hCB hρ hρc ha ha1 haC
    (E := fun i p => (u p)⁻¹ * E i p * u p) (Z := fun i p => (u p)⁻¹ * Z i p * u p)
    (k := fun i p => (u p)⁻¹ * k i p * u p) (fun i => funext fun p => ?_)
    (fun i => funext fun p => ?_) (fun i p => ?_) hB0
  · have h1 : ∀ i p, (u p)⁻¹ * E i p * u p + (u p)⁻¹ * Z i p * u p +
        ρ p.1 • ((u p)⁻¹ * k i p * u p) = (u p)⁻¹ * (E i p + Z i p + ρ p.1 • k i p) * u p :=
      fun i p => by rw [mul_add, mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc]
    simpa only [h1, norm_smul, hn, inner_conj (hu1 _)] using h
  · rw [curvature_gaugeTransform _ hu hu0 hBc, hF p hp, mul_zero, zero_mul]
  · funext i y
    rw [hBt, S.toFun_gaugeTransform ht (hBt' a) (hut a), hS0, Pi.zero_apply, Pi.zero_apply,
      mul_zero, zero_mul]
  · intro t h
    rw [hBt]
    exact (hcr t h).gaugeTransform ht (hut t)
  · rw [hvr p hp, mul_zero, zero_mul]
  · rw [covExtDeriv_gaugeTransform _ hu hu0 hBc hvc, hE]
  · rw [covExtDeriv_gaugeTransform _ hu hu0 hBc hvc, hZ]
  · rw [hk, hBt]
    exact (S.deriv_gaugeTransform ht (hBt' p.1) (hvt' p.1) (hut p.1) i p.2).symm

end FurtherProofs.PropertyP
