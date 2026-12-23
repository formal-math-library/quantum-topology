/-
Generic perturbations in a collar of an end, for which all solutions are in general position.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.GeneralPosition
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Localisation
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.NeckDetection
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.AvoidedRelations

/-!
# General position for generic perturbations

In a family of equations of anti-self-duality let the perturbations in a collar of an end be
parameters, and let them be localisable at the slices.  Then for generic parameters the solutions
are in general position in the collar.

## Main results

* `FurtherProofs.Orbifold.Problem.isRichAt_of_forall`: localised perturbations give rich
  parameters.
* `FurtherProofs.Orbifold.Problem.exists_isGδ_isGeneralInCollar`: general position.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm toForm pathVelocity)
open FurtherProofs.InstantonKnot.QuaternionBundle (conjForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The square of the norm of a path of one-forms, integrated over a compact set of times. -/
private theorem lintegral_enorm_sq_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [OrbifoldSpace I N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
    {F : QuaternionBundle T} {v : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hv : F.IsConnectionPath v)
    {K : Set ℝ} (hK : IsCompact K) : ∫⁻ t in K, ∫⁻ p, ‖v t p‖ₑ ^ 2 ∂T.volume =
      ENNReal.ofReal (∫ t in K, ∫ p, ‖v t p‖ ^ 2 ∂T.volume) := by
  have h1 : Continuous fun q : ℝ × N => ‖v q.1 q.2‖ ^ 2 := hv.isSmooth.continuous_norm.pow 2
  have h2 : Continuous fun t => ∫ p, ‖v t p‖ ^ 2 ∂T.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun t p => ‖v t p‖ ^ 2) h1 isCompact_univ
  rw [ofReal_integral_eq_lintegral_ofReal (h2.continuousOn.integrableOn_compact hK)
    (.of_forall fun t => by positivity)]
  refine lintegral_congr fun t => ?_
  have h3 : Continuous fun p => ‖v t p‖ ^ 2 := (hv.isConnection t).1.continuous_norm.pow 2
  rw [ofReal_integral_eq_lintegral_ofReal (h3.integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall fun p => by positivity)]
  exact lintegral_congr fun p => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

namespace Problem

open QuaternionBundle (covForm_gaugeTransform inner_conjForm inv_mem_gaugeGroup
  ne_zero_of_mem_gaugeGroup)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {Λ Q Φ X : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup X]
  [NormedSpace ℝ X] {P : Problem F.theory (Λ × Q) Φ} {e : F.End J}

/-- **Localised perturbations give rich parameters.** -/
theorem isRichAt_of_forall {V : {B : SmoothSection e.bundle.forms // e.bundle.IsConnection B} →
      X →L[ℝ] SmoothSection e.bundle.imaginaryPairs} {S : X → SliceTerm e.bundle}
    (hS : ∀ B x, V B x = (S x).gradientPair B.2) {y : Λ × Q → X} {z : (Λ × Q) × (M → FormSpace)}
    {Z : Set X} {K : Set ℝ} (hK : IsCompact K) {C : ℝ≥0} (hz : ∀ x ∈ Z, ∃ q,
      fderiv ℝ y z.1 (0, q) = x ∧ ‖P.linearization z ((0, q), 0)‖ₑ ^ 2 ≤
        C * ∫⁻ t in K, ∫⁻ p, ‖(S x).toFun (e.slice z.2 t) p‖ₑ ^ 2 ∂e.toEnd.frame.volume)
    (hA : ∀ t ∈ K, e.bundle.IsConnection (e.slice z.2 t))
    {a : ℝ → e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : e.bundle.IsConnectionPath a)
    (hza : ∀ t ∈ K, e.bundle.IsGaugeEquivalent (e.slice z.2 t) (a t))
    {s : ℝ} (hs : s ∈ K)
    (h : ∀ (m : ℕ) (b : Fin m → e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
      (∀ i, e.bundle.IsConnection (b i)) → (∀ (c : Fin m → ℝ) ξ, e.bundle.IsTest ξ →
        e.bundle.covForm (a s) ξ = ∑ i, c i • b i → c = 0) →
      ∀ δ > 0, ∃ x : Fin m → X, (∀ k, x k ∈ Z) ∧ (∀ j k, ∫ p, ⟪(S (x k)).toFun (a s) p, b j p⟫
          ∂e.toEnd.frame.volume = if j = k then 1 else 0) ∧
        ∀ k, ∫ t in K, ∫ p, ‖(S (x k)).toFun (a t) p‖ ^ 2 ∂e.toEnd.frame.volume ≤ δ) :
    P.IsRichAt e V y z s := by
  intro B hB m b hb hb' δ hδ
  obtain ⟨u, hu, hus⟩ := hza s hs
  have h0 := ne_zero_of_mem_gaugeGroup hu
  -- the gradients of the slice terms at the transforms
  have h1 {x : X} {A : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : e.bundle.IsConnection A)
      {u : e.toEnd.Slice → ℍ[ℝ]} (hu : u ∈ e.bundle.gaugeGroup) :
      (S x).toFun (e.bundle.gaugeTransform u A) = conjForm u ((S x).toFun A) :=
    funext fun p => PiLp.ext fun i => (S x).toFun_gaugeTransform hA hu p i
  obtain ⟨x, hxZ, hx, hx'⟩ := h m (fun j => conjForm u (b j)) (fun j => (hb j).conjForm hu)
    (fun c ξ hξ h2 => by
      have hζ := hξ.conj (inv_mem_gaugeGroup hu)
      refine hb' c _ hζ (funext fun p => PiLp.ext fun i => ?_)
      have h3 := covForm_gaugeTransform (A := B.1) (hu.1.isSmoothAt p) (h0 p)
        (hζ.isSmooth.isDiffAt p) i
      have h4 := congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => u p * v i * (u p)⁻¹)
        (congrFun h2 p)
      have h5 : (fun y => (u y)⁻¹ * (((u y)⁻¹)⁻¹ * ξ y * (u y)⁻¹) * u y) = ξ :=
        funext fun y => by simp [mul_assoc, h0 y]
      rw [h5, hB, hus] at h3
      rw [h3] at h4
      rw [hB]
      refine Eq.trans (by simp [mul_assoc, h0 p]) (h4.trans ?_)
      simp [conjForm, Finset.mul_sum, Finset.sum_mul, mul_assoc, h0 p])
    (δ ^ 2 / (C + 1)) (by positivity)
  choose q hq hq' using fun k => hz (x k) (hxZ k)
  refine ⟨q, fun j k => ?_, fun k => ?_⟩
  · rw [hq, hS, inner_formPair, ← hx j k, ← hus, ← hB, h1 B.2 hu]
    exact integral_congr_ae (.of_forall fun p => (inner_conjForm (hu.2 p) _ _).symm)
  have h2 : ∫⁻ t in K, ∫⁻ p, ‖(S (x k)).toFun (e.slice z.2 t) p‖ₑ ^ 2 ∂e.toEnd.frame.volume =
      ∫⁻ t in K, ∫⁻ p, ‖(S (x k)).toFun (a t) p‖ₑ ^ 2 ∂e.toEnd.frame.volume := by
    refine setLIntegral_congr_fun hK.measurableSet fun t ht => lintegral_congr fun p => ?_
    obtain ⟨v, hv, hvt⟩ := hza t ht
    have h3 (w : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ‖conjForm v w p‖ = ‖w p‖ :=
      (norm_eq_sqrt_real_inner (conjForm v w p)).trans
        ((congrArg Real.sqrt (inner_conjForm (hv.2 p) w w)).trans
          (norm_eq_sqrt_real_inner (w p)).symm)
    rw [← hvt, h1 (hA t ht) hv, ← ofReal_norm, ← ofReal_norm, h3]
  have h3 := hq' k
  rw [h2, lintegral_enorm_sq_path ((S (x k)).isConnectionPath ha) hK] at h3
  have h4 : ‖P.linearization z ((0, q k), 0)‖ ^ 2 ≤ δ ^ 2 := by
    have h5 := hx' k
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h3
    refine h3.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h5 C.coe_nonneg).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg δ, C.coe_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) hδ.le).1 h4

variable [T2Space M] {K : Set ((Λ × Q) × (M → FormSpace))} [P.IsInvariant K]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [NormedSpace ℝ Φ]
  [T2Space M] in
/-- **The path of a solution** in a part of an end where the metric does not change. -/
private theorem exists_path {Λ : Type*} {P : Problem F.theory Λ Φ} {l : Λ} {A : M → FormSpace}
    (hz : P.IsSolution (l, A)) {K : Set ℝ} (hK : IsClosed K) (hK0 : ∀ t ∈ K, 0 < e.toEnd.sign * t)
    {S : ℝ → SliceTerm e.bundle} (hS : ∀ t ∈ K, ∀ p, (P.metric l).toFun (e.toEnd.map (t, p)) = 1 ∧
      P.term l A (e.toEnd.map (t, p)) = liftForm ((S t).toFun (e.slice A t) p)) :
    ∃ a, e.bundle.IsConnectionPath a ∧ (∀ t ∈ K, e.bundle.IsGaugeEquivalent (e.slice A t) (a t)) ∧
      ∀ t ∈ K, ∀ p, pathVelocity a t p = -(S t).gradient (a t) p := by
  have hA := hz.isField.1
  obtain ⟨u, a, w, h⟩ := QuaternionBundle.exists_isNeckPath (G := e.bundle) (ψ := 0)
    (O := {t | 0 < e.toEnd.sign * t}) e.isIdentification
    (by ext q; simp [e.toEnd.mem_source_map]) hA QuaternionBundle.isConnection_zero (fun _ => rfl)
    hK hK0
  refine ⟨a, h.isConnectionPath, fun t ht => ⟨_, QuaternionBundle.slice_mem_gaugeGroup
    h.mem_gaugeGroup t, (h.eq_gaugeTransform ht).symm⟩, fun t ht p => ?_⟩
  -- the equation at the points of the end
  have h1 : F.IsSolution (fun B x => WithLp.toLp 2 (Fin.cons 0 fun i =>
      -F.selfDualCurvature B i x)) A := ⟨hA, fun i x => add_neg_cancel _⟩
  refine h.velocity_eq ht e.isIdentification h1
    (fun p => (e.toEnd.mem_source_map _).2 (hK0 t ht)) (S := S t) (fun p => ?_) p
  obtain ⟨h2, h3⟩ := hS t ht p
  have hAx := hA.1.isSmoothAt (e.toEnd.map (t, p))
  have h4 : F.theory.equation (P.metric l) A _ + P.term l A _ = 0 :=
    congrFun hz.equation_eq_zero (e.toEnd.map (t, p))
  rw [QuaternionBundle.equation_congr (G' := 1) hAx h2,
    QuaternionBundle.equation_of_eq_one (fun _ => rfl) hAx, h3] at h4
  refine Eq.trans (PiLp.ext fun i => ?_) (neg_eq_of_add_eq_zero_right h4)
  exact Fin.cases neg_zero.symm (fun _ => rfl) i

/-- **General position for generic parameters.** -/
theorem exists_isGδ_isGeneralInCollar [SigmaCompactSpace M] [FiniteDimensional ℝ Λ]
    [CompleteSpace Q] [SecondCountableTopology Q] [CompleteSpace Φ] {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) [∀ k, Finite (N k).CriticalClass]
    (h : ∀ z : P.SolutionSpace K, (∃ x, z.field ∈ W.withLimits x) →
      ∃ Ψ : (Λ × Q) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ,
        HasStrictFDerivAt Ψ (P.linearization (z.parameter, z.field)) 0 ∧
        (P.linearization (z.parameter, z.field) ∘L
          .inr ℝ (Λ × Q) F.imaginaryForms.jets).IsFredholm ∧
        ∀ U ∈ 𝓝 0, ∀ᶠ y in 𝓝 z, ∃ x ∈ U, Ψ x = 0 ∧ ∃ g : F.boundedGaugeGroup,
          F.theory.IsTranslate (z.parameter, z.field) x ((g • y).parameter, (g • y).field))
    [ConnectedSpace e.toEnd.Slice]
    {V : {B : SmoothSection e.bundle.forms // e.bundle.IsConnection B} →
      X →L[ℝ] SmoothSection e.bundle.imaginaryPairs} {C : ℝ≥0} (hV : LipschitzWith C V)
    {S : X → SliceTerm e.bundle} (hS : ∀ B x, V B x = (S x).gradientPair B.2) {Z : Set X}
    (hloc : SliceTerm.AreLocalisable {S' : SliceTerm e.bundle |
      ∃ x ∈ Z, ∀ A, e.bundle.IsConnection A → S'.toFun A = (S x).toFun A})
    {y : Λ × Q → X} (hy : ContDiff ℝ 1 y) (R : SliceTerm e.bundle) :
    ∃ G : Set Q, IsGδ G ∧ Dense G ∧ ∀ z : P.SolutionSpace K, (∃ x, z.field ∈ W.withLimits x) →
      z.parameter.2 ∈ G → ∀ {φ b : ℝ → ℝ} {α β γ δ : ℝ} {C : ℝ≥0}, IsCollarWeight φ b α β γ δ →
      0 < α →
      (∀ t, e.toEnd.sign * t ∈ Icc α δ → ∀ p,
        (P.metric z.parameter).toFun (e.toEnd.map (t, p)) = 1 ∧
        P.term z.parameter z.field (e.toEnd.map (t, p)) = liftForm ((φ (e.toEnd.sign * t) • R +
          b (e.toEnd.sign * t) • S (y z.parameter)).toFun (e.slice z.field t) p)) →
      (∀ x ∈ Z, ∃ q, fderiv ℝ y z.parameter (0, q) = x ∧
        ‖P.linearization (z.parameter, z.field) ((0, q), 0)‖ₑ ^ 2 ≤
          C * ∫⁻ t in {t | e.toEnd.sign * t ∈ Icc α δ},
            ∫⁻ p, ‖(S x).toFun (e.slice z.field t) p‖ₑ ^ 2 ∂e.toEnd.frame.volume) →
      (∀ t, e.toEnd.sign * t ∈ Icc α δ → ∀ ξ, e.bundle.IsTest ξ →
        e.bundle.covForm (e.slice z.field t) ξ = 0 → ξ = 0) →
      (∀ A, e.bundle.IsConnection A → e.bundle.starCurvature A = 0 → ∃ x i,
        e.bundle.covExtDeriv A ((S (y z.parameter)).toFun A) (i + 1) (i + 2) x ≠ 0) →
      e.bundle.IsGeneralInCollar R (S (y z.parameter)) e.toEnd.sign α β (e.slice z.field) := by
  obtain ⟨G, hG, hGd, h1⟩ := exists_isGδ_forall_not_isRichAt W h hV hS hy R
  refine ⟨G, hG, hGd, fun z hx hzG φ b α β γ δ C hb hα hterm hz hirr hflat => ?_⟩
  have hε : e.toEnd.sign ≠ 0 := left_ne_zero_of_mul (e.toEnd.sign_mul_self.trans_ne one_ne_zero)
  have hK : IsCompact {t | e.toEnd.sign * t ∈ Icc α δ} :=
    (Homeomorph.mulLeft₀ _ hε).isCompact_preimage.2 isCompact_Icc
  have hA {t : ℝ} (ht : e.toEnd.sign * t ∈ Icc α δ) : e.bundle.IsConnection (e.slice z.field t) :=
    e.isConnection_slice z.isSolution.isField.1 (hα.trans_le ht.1)
  have hI {t : ℝ} (ht : e.toEnd.sign * t ∈ Ico α β) : e.toEnd.sign * t ∈ Icc α δ :=
    ⟨ht.1, ht.2.le.trans hb.le⟩
  obtain ⟨a, ha, hza, hv⟩ :=
    exists_path z.isSolution hK.isClosed (fun t ht => hα.trans_le ht.1) hterm
  choose! u hu hut using fun t ht => (hza t ht).symm
  refine (QuaternionBundle.isGeneralInCollar_of_forall hb e.toEnd.sign_mul_self ha
    (fun t p ht => hv t ht p) hflat fun r₁ r₂ D hD => ?_).gaugeTransform e.toEnd.sign_mul_self hb.lt
      (fun t _ => ha.isConnection t) (fun t ht => hu t (hI ht)) fun t ht => (hut t (hI ht)).symm
  replace hI {t : ℝ} (ht : t ∈ Ioo r₁ r₂) := hI (Ioo_subset_Ico_self (hD t ht).1)
  filter_upwards [hloc ha hK] with s hs hsr
  by_contra! hne
  refine h1 z hx hzG r₁ r₂ D (fun t ht => ⟨hα.trans_le (hI ht).1, ?_⟩) s hsr (isRichAt_of_forall
    hS hK hz (fun t => hA) ha hza (hI hsr) fun m b hb hb' δ hδ => ?_)
  · rw [← hut t (hI ht)]
    exact fun _ => (hD t ht).2.imp (·.gaugeTransform (ha.isConnection t) (hu t (hI ht)))
      (·.gaugeTransform (hu t (hI ht)))
  · have hus := hu s (hI hsr)
    have h0 := ne_zero_of_mem_gaugeGroup hus
    obtain ⟨S', hS', h2, h3⟩ := hs (fun ξ hξ h2 => by
      have h3 := hirr s (hI hsr) _ (hξ.conj hus) (funext fun p => PiLp.ext fun i => by
        rw [← hut s (hI hsr), covForm_gaugeTransform (hus.1.isSmoothAt p) (h0 p)
          (hξ.isSmooth.isDiffAt p), h2]
        simp)
      exact funext fun p => by simpa [h0 p] using congrFun h3 p) hne m b hb hb' δ hδ
    choose x hxZ hx using hS'
    refine ⟨x, hxZ, fun j k => ?_, fun k => ?_⟩
    · rw [← h2, hx k _ (ha.isConnection s)]
    · simpa only [hx k _ (ha.isConnection _)] using h3 k

end Problem

end FurtherProofs.Orbifold
