/-
Weak gauge transformations over the orbifold of a cobordism, over the line times the three-sphere.
-/
import Canon.Lemmas.InstantonFloer.RadialDerivative
import Canon.Lemmas.InstantonFloer.SobolevSections.SobolevConnections
import Canon.Lemmas.Manifold.SobolevEmbedding.LinearSystem
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalJetError
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakGauge
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMeasure
import Canon.Lemmas.FurtherProofs.SingularCobordism.Derivatives
import Canon.Lemmas.FurtherProofs.SingularCobordism.PathForm

/-!
# Weak gauge transformations over a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is a four-orbifold.  A
weak gauge transformation over the orbifold is a section of local class `L²_1`.  Let it carry a
uniform limit of smooth connections to a smooth connection.  Then it is of class `C¹` over the
complement of the surface and a sheet, after a change on a set of measure zero.

Functions on this complement are extended to the rays in `ℝ × ℝ⁴`, where they solve a linear system
for all partial derivatives.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.mem_sobolevGaugeOrbit`: **the gauge classes.**
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory SingularInstanton
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath surfaceDeriv_single_zero
  surfaceDeriv_single_succ surfaceDeriv_eq_sum)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Bounded weak solutions of a linear system for the derivatives in a frame. -/
private theorem exists_contDiffOn_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    {O : Set E} (hO : IsOpen O) {c : E → Fin n → E →L[ℝ] ℝ} (hc : ContinuousOn c O)
    {w : ℕ → E → V} (hw : ∀ k, ContDiffOn ℝ 1 (w k) O) {d : ℕ → Fin n → E → V}
    (hd : ∀ k, ∀ x ∈ O, fderiv ℝ (w k) x = ∑ μ, (c x μ).smulRight (d k μ x)) {u : E → V}
    (hum : AEStronglyMeasurable u (m.restrict O)) {C : ℝ} (hu : ∀ x ∈ O, ‖u x‖ ≤ C)
    {Q : Fin n → E → V →L[ℝ] V} (hQ : ∀ μ, ContinuousOn (Q μ) O)
    (h0 : ∀ K ⊆ O, IsCompact K →
      Tendsto (fun k => eLpNorm (fun x => w k x - u x) 2 (m.restrict K)) atTop (𝓝 0))
    (h1 : ∀ K ⊆ O, IsCompact K → Tendsto (fun k => eLpNorm
      (fun x => ∑ μ, ‖d k μ x - Q μ x (u x)‖) 2 (m.restrict K)) atTop (𝓝 0)) :
    ∃ v : E → V, ContDiffOn ℝ 1 v O ∧ v =ᵐ[m.restrict O] u ∧
      ∀ x ∈ O, fderiv ℝ v x = ∑ μ, (c x μ).smulRight (Q μ x (v x)) := by
  let L (x : E) : V →L[ℝ] E →L[ℝ] V :=
    ∑ μ, (ContinuousLinearMap.smulRightL ℝ E V (c x μ)).comp (Q μ x)
  have hL (x : E) (z : V) : L x z = ∑ μ, (c x μ).smulRight (Q μ x z) := by simp [L]
  have h2 (K : Set E) (hKO : K ⊆ O) (hK : IsCompact K) : Tendsto (fun k =>
      eLpNorm (fun x => fderiv ℝ (w k) x - L x (u x)) 2 (m.restrict K)) atTop (𝓝 0) := by
    obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (hc.mono hKO)
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal b) (h1 K hKO hK)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun k => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (ae_restrict_of_forall_mem hK.measurableSet fun x hx => ?_) 2
    rw [hd k x (hKO hx), hL, ← Finset.sum_sub_distrib, Real.norm_of_nonneg (by positivity),
      Finset.mul_sum]
    refine norm_sum_le_of_le _ fun μ _ => ?_
    have h3 : (c x μ).smulRight (d k μ x) - (c x μ).smulRight (Q μ x (u x)) =
        (c x μ).smulRight (d k μ x - Q μ x (u x)) :=
      ContinuousLinearMap.ext fun v => (smul_sub _ _ _).symm
    rw [h3, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (c x) μ).trans (hb x hx)) (norm_nonneg _)
  obtain ⟨v, hv, hvu, hvd⟩ := Manifold.SobolevEmbedding.exists_contDiffOn_of_tendsto (k := 0)
    (L := L) hO hw hum hu (contDiffOn_zero.2 (continuousOn_finsetSum _ fun μ _ =>
      ((ContinuousLinearMap.smulRightL ℝ E V).continuous.comp_continuousOn
        (continuousOn_pi.1 hc μ)).clm_comp (hQ μ))) h0 h2
  exact ⟨v, by simpa using hv, hvu, fun x hx => (hvd x hx).trans (hL _ _)⟩

/-- The dual forms on the vectors of the frame. -/
private theorem sum_dualForm_frameVector (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (z : Fin 4 → ℍ[ℝ])
    (μ : Fin 4) : ∑ ν, dualForm (t, x) ν (frameVector μ x) • z ν = z μ := by
  have h1 (a b : Fin 3) : ⟪x * imUnit b, x * imUnit a⟫ = Pi.single (M := fun _ => ℝ) b 1 a := by
    rw [← inner_sum_smul_mul_imUnit hx (Pi.single b 1) a]
    simp [Pi.single_apply]
  refine μ.cases ?_ fun a => ?_
  · simp [Fin.sum_univ_succ, dualForm, frameVector]
  · rw [Fin.sum_univ_succ]
    simp [dualForm, frameVector, hx, h1, Pi.single_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}

namespace IsCobordism

/-- A section over the complement of surface and sheet, and its covariant derivatives. -/
private theorem isSmoothOver_and_deriv_eq (h : IsCobordism V G A₀ R F r) {w : X → ℍ[ℝ]}
    (hw : F.IsSmooth w) : IsSmoothOver V (fun t q => Function.extend r w 0 (t, q)) ∧
      ∀ x, (r x).2 ∈ V (r x).1 → ∀ i, F.deriv i w x = ∑ μ, R (r x).1 (r x).2 i μ •
        (alongFrame μ (fun t q => Function.extend r w 0 (t, q)) (r x).1 (r x).2 +
          ⁅component A₀ μ (r x).1 (r x).2, w x⁆) := by
  have h1 (x : X) : Function.extend r w 0 ((r x).1, (r x).2) = w x := h.injective.extend_apply _ _ x
  have h2 : IsSmoothOver V fun t q => Function.extend r w 0 (t, q) := by
    refine h.isReading.isSmoothOver_of_isSmoothAt (fun t q hq => ?_) fun y _ => ?_
    · obtain ⟨x, hx⟩ := h.mem_range hq
      exact ⟨lift x, (congrArg r (proj_lift x)).trans hx⟩
    · simp only [Function.comp_apply, h1]
      exact InstantonKnot.MetricBundle.isSmooth_iff.1 hw y
  refine ⟨h2, fun x hx i => ?_⟩
  have hx' : (r (proj (lift x : Cover I X))).2 ∈ V (r (proj (lift x : Cover I X))).1 := by
    rwa [proj_lift]
  have h3 := h.isReading.contMDiffAt_comp h2 hx'
  have h4 := (h.isReading.isDiffAt_and_deriv_eq hx' (h3.mdifferentiableAt (by simp))).2 i
  rw [h.isReading.frameDeriv_comp h2 hx', surfaceDeriv_eq_sum] at h4
  simp only [Function.comp_apply, h1, proj_lift] at h4
  have h5 (μ : Fin 4) : surfaceDeriv (fun t q => Function.extend r w 0 (t, q)) (r x)
      (Pi.single μ 1) = alongFrame μ (fun t q => Function.extend r w 0 (t, q)) (r x).1 (r x).2 :=
    μ.cases (surfaceDeriv_single_zero _ _) (surfaceDeriv_single_succ _ _)
  refine (show F.deriv i w x = _ from h4).trans ?_
  simp only [h5, Function.comp_apply, proj_lift, readPath, smul_add, Finset.sum_add_distrib,
    Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub,
    Finset.sum_sub_distrib]

/-- The derivative of a section which is near a weak gauge transformation. -/
private theorem norm_alongFrame_sub_le (h : IsCobordism V G A₀ R F r) {w u : X → ℍ[ℝ]}
    (hw : F.IsSmooth w) {B C : PairPath} {b c : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : X}
    (hx : (r x).2 ∈ V (r x).1) (hb : b x = readPath R r (B - A₀) x)
    (hc : c x = readPath R r (C - A₀) x) {μ : Fin 4} {K : ℝ}
    (hR : ∀ i, |(R (r x).1 (r x).2)⁻¹ μ i| ≤ K) (hA : ‖component A₀ μ (r x).1 (r x).2‖ ≤ K) :
    ‖alongFrame μ (fun t q => Function.extend r w 0 (t, q)) (r x).1 (r x).2 -
      (u x * component C μ (r x).1 (r x).2 - component B μ (r x).1 (r x).2 * u x)‖ ≤
        2 * K * (‖w x - u x‖ + ∑ i, ‖F.deriv i w x - (u x * c x i - b x i * u x)‖) := by
  set g := fun t q => Function.extend r w 0 (t, q)
  set M := R (r x).1 (r x).2 with hM
  let e (i : Fin 4) := F.deriv i w x - (u x * c x i - b x i * u x)
  let z (μ : Fin 4) := alongFrame μ g (r x).1 (r x).2 + ⁅component A₀ μ (r x).1 (r x).2, w x⁆ -
    (u x * component (C - A₀) μ (r x).1 (r x).2 - component (B - A₀) μ (r x).1 (r x).2 * u x)
  have h1 (i : Fin 4) : e i = ∑ μ, M i μ • z μ := by
    dsimp only [e, z]
    rw [(h.isSmoothOver_and_deriv_eq hw).2 x hx i, hb, hc]
    simp only [readPath, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, g, hM]
  have h2 := InstantonKnot.sum_smul_sum_smul M⁻¹ M z μ
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h.isReading.det_pos hx).ne')] at h2
  simp only [← h1, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h2
  have h3 (D : PairPath) : component (D - A₀) μ (r x).1 (r x).2 =
      component D μ (r x).1 (r x).2 - component A₀ μ (r x).1 (r x).2 :=
    μ.cases rfl fun _ => rfl
  have h4 : alongFrame μ g (r x).1 (r x).2 - (u x * component C μ (r x).1 (r x).2 -
      component B μ (r x).1 (r x).2 * u x) = ∑ i, M⁻¹ μ i • e i -
        (component A₀ μ (r x).1 (r x).2 * (w x - u x) -
          (w x - u x) * component A₀ μ (r x).1 (r x).2) := by
    rw [h2]
    simp only [z, h3, Ring.lie_def]
    noncomm_ring
  rw [h4]
  have h5 : ‖∑ i, M⁻¹ μ i • e i‖ ≤ K * ∑ i, ‖e i‖ := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hR i) (norm_nonneg _)
  have h6 (p q : ℍ[ℝ]) (hp : ‖p‖ ≤ K) : ‖p * q - q * p‖ ≤ 2 * K * ‖q‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖q‖, ← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) zero_le_two
  have h7 : 0 ≤ K * ∑ i, ‖e i‖ := mul_nonneg ((norm_nonneg _).trans hA) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add h5 (h6 _ (w x - u x) hA)).trans ?_)
  change _ ≤ 2 * K * (‖w x - u x‖ + ∑ i, ‖e i‖)
  linarith

/-- Uniform limits of connections are continuous over the complement of surface and sheet. -/
private theorem continuousOn_component (h : IsCobordism V G A₀ R F r)
    {b : ℕ → X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {b₀ : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hb : ∀ n, F.IsConnection (b n)) (hb₀ : TendstoUniformly b b₀ atTop) {B : PairPath}
    (hB : ∀ x, (r x).2 ∈ V (r x).1 → b₀ x = readPath R r (B - A₀) x) (μ : Fin 4) :
    ContinuousOn (fun q : ℝ × ℍ[ℝ] => component B μ q.1 (‖q.2‖⁻¹ • q.2))
      {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1} := by
  have h1 (a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) {q : ℝ × ℍ[ℝ]} {x : X}
      (hx : r x = (q.1, ‖q.2‖⁻¹ • q.2)) :
      Function.extend r a 0 (q.1, ‖q.2‖⁻¹ • q.2) = a x := by
    rw [← hx, h.injective.extend_apply]
  have h2 (n : ℕ) : ContinuousOn
      (fun q : ℝ × ℍ[ℝ] => Function.extend r (b n) 0 (q.1, ‖q.2‖⁻¹ • q.2))
        {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1} := by
    have h3 := h.isSmoothSection_ofPath (hb n)
    have h4 (ν : Fin 4) : IsSmoothOver V (component (ofPath V R r (b n)) ν) := ν.cases h3.1 h3.2.1
    have h5 : ContinuousOn (fun q : ℝ × ℍ[ℝ] => WithLp.toLp 2 fun i => ∑ ν,
        R q.1 (‖q.2‖⁻¹ • q.2) i ν • component (ofPath V R r (b n)) ν q.1 (‖q.2‖⁻¹ • q.2))
          {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1} :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i =>
        continuousOn_finsetSum _ fun ν _ => (h.isReading.isSmoothOver i ν).continuousOn.smul
          (h4 ν).continuousOn)
    refine h5.congr fun q hq => ?_
    obtain ⟨x, hx⟩ := h.mem_range hq
    have hx' : (r x).2 ∈ V (r x).1 := by rwa [hx]
    refine (h1 _ hx).trans ((h.readPath_ofPath (a := b n) hx').symm.trans ?_)
    rw [readPath, hx]
  have h3 : TendstoUniformlyOn
      (fun n (q : ℝ × ℍ[ℝ]) => Function.extend r (b n) 0 (q.1, ‖q.2‖⁻¹ • q.2))
      (fun q => Function.extend r b₀ 0 (q.1, ‖q.2‖⁻¹ • q.2)) atTop {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1} := by
    refine fun U hU => (hb₀ U hU).mono fun n hn q hq => ?_
    obtain ⟨x, hx⟩ := h.mem_range hq
    simpa only [h1 _ hx] using hn x
  have h4 := h3.continuousOn (.of_forall h2)
  have h5 (i : Fin 4) : ContinuousOn (fun q : ℝ × ℍ[ℝ] => (R q.1 (‖q.2‖⁻¹ • q.2))⁻¹ μ i)
      {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1} :=
    (InstantonKnot.IsSmoothOver.matrix_inv h.isReading.isSmoothOver
      (fun hx => (h.isReading.det_pos hx).ne') μ i).continuousOn
  have h6 : ContinuousOn (fun q : ℝ × ℍ[ℝ] => component A₀ μ q.1 (‖q.2‖⁻¹ • q.2) +
      ∑ i, (R q.1 (‖q.2‖⁻¹ • q.2))⁻¹ μ i • Function.extend r b₀ 0 (q.1, ‖q.2‖⁻¹ • q.2) i)
        {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1} :=
    (h.isSmoothOver μ).continuousOn.add (continuousOn_finsetSum _ fun i _ => (h5 i).smul
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn h4))
  refine h6.congr fun q hq => ?_
  obtain ⟨x, hx⟩ := h.mem_range hq
  have hx' : (r x).2 ∈ V (r x).1 := by rwa [hx]
  have h7 := h.component_eq hx' ((hB x hx').symm.trans (h.readPath_ofPath (a := b₀) hx').symm) μ
  rw [h.component_ofPath hx', hx] at h7
  simp only [h1 _ hx]
  refine Eq.trans ?_ (congrArg (component A₀ μ q.1 (‖q.2‖⁻¹ • q.2) + ·) h7)
  exact μ.cases (add_sub_cancel _ _).symm fun _ => (add_sub_cancel _ _).symm

/-- **Weak gauge transformations** over the orbifold are gauge transformations of class `C¹` over
the complement of surface and sheet if they carry a limit of connections to a connection. -/
theorem mem_sobolevGaugeOrbit [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (h : IsCobordism V G A₀ R F r) {b : ℕ → X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    {b₀ c : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {u : X → ℍ[ℝ]} (hb : ∀ n, F.IsConnection (b n))
    (hb₀ : TendstoUniformly b b₀ atTop) (hc : F.IsConnection c) (hu : F.IsWeakGauge b₀ c u)
    {A A' : PairPath} (hA : ∀ᵐ x ∂T.volume, b₀ x = readPath R r (A - A₀) x)
    (hA' : ∀ x, (r x).2 ∈ V (r x).1 → c x = readPath R r (A' - A₀) x) :
    A' ∈ sobolevGaugeOrbit V A := by
  borelize ℍ[ℝ]
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  have := isAddHaarMeasure_coneMeasure
  have hO := h.isReading.isOpen
  have h1 {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ V t) : ‖x‖ = 1 := h.isSmoothPart.norm_eq_one hx
  have hO0 (q : ℝ × ℍ[ℝ]) (hq : ‖q.2‖⁻¹ • q.2 ∈ V q.1) : q.2 ≠ 0 := fun h0 => by
    simpa [h0] using h1 hq
  -- the limit of the connections is a continuous one-form `B` over the complement
  set B := A₀ + ofPath V R r b₀
  have hB := h.eq_readPath_ofPath b₀
  have hBc := h.continuousOn_component hb hb₀ hB
  have hAc := h.continuousOn_component (fun _ => hc)
    (fun _ hU => .of_forall fun _ _ => refl_mem_uniformity hU) hA'
  -- smooth functions near the gauge transformation
  obtain ⟨w, e, hw, h0, hem, he, hle⟩ := hu.isLocalJet.exists_error
  have hg (k : ℕ) := (h.isSmoothOver_and_deriv_eq (hw k)).1
  have hr (f : X → ℍ[ℝ]) {q : ℝ × ℍ[ℝ]} {x : X} (hx : r x = (q.1, ‖q.2‖⁻¹ • q.2)) :
      Function.extend r f 0 (q.1, ‖q.2‖⁻¹ • q.2) = f x := by
    rw [← hx, h.injective.extend_apply]
  let Q (μ : Fin 4) (q : ℝ × ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (component A' μ q.1 (‖q.2‖⁻¹ • q.2)) -
      ContinuousLinearMap.mul ℝ ℍ[ℝ] (component B μ q.1 (‖q.2‖⁻¹ • q.2))
  have hQ (μ : Fin 4) (q : ℝ × ℍ[ℝ]) (z : ℍ[ℝ]) :
      Q μ q z = z * component A' μ q.1 (‖q.2‖⁻¹ • q.2) - component B μ q.1 (‖q.2‖⁻¹ • q.2) * z := by
    simp [Q]
  have k1 (q : ℝ × ℍ[ℝ]) (hq : ‖q.2‖⁻¹ • q.2 ∈ V q.1) :
      ‖Function.extend r u 0 (q.1, ‖q.2‖⁻¹ • q.2)‖ = 1 := by
    obtain ⟨x, hx⟩ := h.mem_range hq
    rw [hr u hx, hu.norm_eq_one]
  have k2 (μ : Fin 4) : ContinuousOn (Q μ) {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1} :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp_continuousOn (hAc μ)).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp_continuousOn (hBc μ))
  have k3 (K : Set (ℝ × ℍ[ℝ])) (hKV : K ⊆ {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1}) (hK : IsCompact K) :
      Tendsto (fun k => eLpNorm (fun q : ℝ × ℍ[ℝ] => Function.extend r (w k) 0
        (q.1, ‖q.2‖⁻¹ • q.2) - Function.extend r u 0 (q.1, ‖q.2‖⁻¹ • q.2)) 2
          (coneMeasure.restrict K)) atTop (𝓝 0) := by
    refine h.tendsto_eLpNorm_of_le hem he hK hKV zero_le_one fun k q hq x hx => ?_
    rw [hr _ hx, hr _ hx, one_mul, ← hle]
    exact le_add_of_nonneg_right (by positivity)
  have k4 (K : Set (ℝ × ℍ[ℝ])) (hKV : K ⊆ {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1}) (hK : IsCompact K) :
      Tendsto (fun k => eLpNorm (fun q : ℝ × ℍ[ℝ] => ∑ μ, ‖alongFrame μ
        (fun t z => Function.extend r (w k) 0 (t, z)) q.1 (‖q.2‖⁻¹ • q.2) -
          Q μ q (Function.extend r u 0 (q.1, ‖q.2‖⁻¹ • q.2))‖) 2 (coneMeasure.restrict K))
            atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (E := Fin 4 → ℍ[ℝ] × (Fin 4 → ℝ))
      (f := fun q μ => (component A₀ μ q.1 (‖q.2‖⁻¹ • q.2), fun i => (R q.1 (‖q.2‖⁻¹ • q.2))⁻¹ μ i))
      (continuousOn_pi.2 fun μ => ((h.isSmoothOver μ).continuousOn.mono hKV).prodMk
        (continuousOn_pi.2 fun i => (InstantonKnot.IsSmoothOver.matrix_inv h.isReading.isSmoothOver
          (fun hx => (h.isReading.det_pos hx).ne') μ i).continuousOn.mono hKV))
    refine h.tendsto_eLpNorm_of_le hem he hK hKV (c := 4 * (2 * |C|)) (by positivity)
      fun k q hq x hx => ?_
    have hxV : (r x).2 ∈ V (r x).1 := hx ▸ hKV hq
    rw [Real.norm_of_nonneg (by positivity)]
    have k5 (μ : Fin 4) : ‖component A₀ μ (r x).1 (r x).2‖ ≤ |C| ∧
        ∀ i, |(R (r x).1 (r x).2)⁻¹ μ i| ≤ |C| := by
      have k5 := ((norm_le_pi_norm _ μ).trans (hC q hq)).trans (le_abs_self C)
      rw [hx]
      exact ⟨(norm_fst_le _).trans k5, fun i => (norm_le_pi_norm _ i).trans
        ((norm_snd_le _).trans k5)⟩
    have k6 (μ : Fin 4) := h.norm_alongFrame_sub_le (hw k) (u := u) hxV (hB x hxV) (hA' x hxV)
      (k5 μ).2 (k5 μ).1
    refine (Finset.sum_le_card_nsmul _ _ (2 * |C| * e k x) fun μ _ => ?_).trans_eq ?_
    · rw [hQ, hr u hx, ← hle]
      simpa only [hx] using k6 μ
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (mul_assoc _ _ _).symm
  obtain ⟨v, hv, hvu, hvd⟩ := exists_contDiffOn_of_tendsto (m := coneMeasure) hO
    (continuousOn_pi.2 fun μ => (contDiffOn_dualForm μ).continuousOn.mono hO0)
    (fun k => (hg k).of_le (by simp)) (fun k q hq => (hasFDerivAt_radial (f := fun t z =>
      Function.extend r (w k) 0 (t, z)) (hO0 q hq) (((hg k).contDiffAt
        (hO.mem_nhds hq)).differentiableAt (by simp))).fderiv)
    (h.aestronglyMeasurable_extend hu.aestronglyMeasurable) (fun q hq => (k1 q hq).le) k2 k3 k4
  have hsm : EqOn (fun q => ‖v q‖) (fun _ => 1) {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1} :=
    Measure.eqOn_open_of_ae_eq (μ := coneMeasure) (by
      filter_upwards [hvu, ae_restrict_mem hO.measurableSet] with q hq hqO
      rw [hq, k1 q hqO]) hO hv.continuousOn.norm continuousOn_const
  have hn {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ V t) : ‖x‖⁻¹ • x ∈ V t := by
    rwa [h1 hx, inv_one, one_smul]
  have hvn {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ V t) : ‖v (t, x)‖ = 1 := hsm (x := (t, x)) (hn hx)
  -- the equation of the gauge transformation
  have key {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ V t) (μ : Fin 4) : alongFrame μ (fun t x => v (t, x)) t x =
      v (t, x) * component A' μ t x - component B μ t x * v (t, x) := by
    have hd : HasFDerivAt v
        (∑ ν, (dualForm (t, x) ν).smulRight (Q ν (t, x) (v (t, x)))) (t, x) := by
      have hm : ((t, x) : ℝ × ℍ[ℝ]) ∈ {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ V q.1} := hn hx
      rw [← hvd _ hm]
      exact ((hv.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
    have k5 : (∑ ν, (dualForm (t, x) ν).smulRight (Q ν (t, x) (v (t, x)))) (frameVector μ x) =
        v (t, x) * component A' μ t x - component B μ t x * v (t, x) := by
      rw [_root_.sum_apply]
      refine (sum_dualForm_frameVector t (h1 hx) _ μ).trans ?_
      rw [hQ, h1 hx, inv_one, one_smul]
    refine Eq.trans ?_ k5
    clear k5
    refine μ.cases ?_ fun a => ?_
    · exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
    · have k6 : HasFDerivAt (fun y => v (t, y)) _ x :=
        hd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      exact (frameDeriv_eq_of_hasFDerivAt a k6).trans rfl
  have hAB := h.isVolume.ae_of_ae (P := fun p => valueAt A p = valueAt B p) (by
    filter_upwards [hA, h.ae_mem] with x hx hxV
    have k5 := h.valueAt_eq_of_readPath hxV (hx.symm.trans (hB x hxV))
    change valueAt A _ - valueAt A₀ _ = valueAt B _ - valueAt A₀ _ at k5
    exact sub_left_injective k5)
  refine ⟨fun t x => v (t, x), hv.comp (f := radial) (fun q hq => ?_) (fun q hq => hn hq),
    fun t x hx => hvn hx, ?_⟩
  · exact ((contDiffAt_radial (hO0 q hq)).of_le (by simp)).contDiffWithinAt
  filter_upwards [hAB] with p hp hpV
  set t := p.1
  set x := toQuaternion p.2
  have h2 : v (t, x) ≠ 0 := norm_ne_zero_iff.1 (by simp [hvn hpV])
  have k5 (μ : Fin 4) : component B μ t x = component A μ t x :=
    μ.cases (congrArg Prod.fst (hp hpV).symm) fun a => congrFun (congrArg Prod.snd (hp hpV).symm) a
  have k6 (μ : Fin 4) : component A' μ t x = (v (t, x))⁻¹ * component A μ t x * v (t, x) +
      (v (t, x))⁻¹ * alongFrame μ (fun t x => v (t, x)) t x := by
    rw [key hpV, k5, mul_sub, inv_mul_cancel_left₀ h2, ← mul_assoc, add_sub_cancel]
  exact Prod.ext (k6 0) (funext fun a => k6 a.succ)

end IsCobordism

end FurtherProofs.Orbifold
