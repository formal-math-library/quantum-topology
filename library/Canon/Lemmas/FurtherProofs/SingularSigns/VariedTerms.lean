/-
The derivative of the perturbations of a family of cobordisms in the parameter.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapContraction
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Products
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.Continuity
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticTerms

/-!
# Perturbations of translated pieces

Over a family of cobordisms whose pieces are translated against each other the perturbations at a
connection which is carried along change with the parameter.  Over the orbifold of one of the
cobordisms the pieces stand still, and the times change.  The two derivatives agree up to a
translation of the connection in the time.

## Main results

* `FurtherProofs.Orbifold.IsStaticTerm.fderiv_slide`: the derivative over the cobordisms.
* `FurtherProofs.Orbifold.IsStaticTerm.hasDerivAt_term`: the derivative over the orbifold.
* `FurtherProofs.Orbifold.IsFamilyReading.hasDerivAt_term`: they agree up to a translation.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton TranslationFamily Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (formMap headForm readForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {n : ℕ} {K : Finset (Fin n)} {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]}
  {P : (Fin n → ℝ) → ℝ → Form → Form} {χ : Fin n → ℍ[ℝ] → ℝ} {τ : parameterSpace K}
  {r : X → ℝ × ℍ[ℝ]} {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ} {θ : Λ → X → ℝ}
  {t₀ : ℝ} {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {g : Gram} {M : Form} {R' : Gram}
  {ρ : N.Slice → ℍ[ℝ]} {c : OpenPartialHomeomorph (ℝ × N.Slice) X} {u : ℝ × N.Slice → ℍ[ℝ]}
  {U : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : ℝ × N.Slice → FormSpace}
  {f : parameterSpace K × ℝ → Form → ℝ} {S : parameterSpace K × ℝ → SliceTerm N.bundle}

/-- **The slice terms along a path** of parameters, times and connections. -/
theorem IsStaticTerm.hasDerivAt (ht : IsStaticTerm W P τ e Q θ t₀ V g M R' ρ c U b f S)
    {B : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : N.bundle.forms.IsSmoothFamily univ B)
    (hB' : ∀ s, N.bundle.IsConnection (B s)) {z : ℝ → parameterSpace K × ℝ}
    {ζ : parameterSpace K × ℝ} (h0 : z 0 = (τ, t₀)) (hz : HasDerivAt z ζ 0) {y : N.Slice}
    {w : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hw : HasDerivAt (fun s => (S (τ, t₀)).toFun (B s) y) w 0) :
    HasDerivAt (fun s => (S (z s)).toFun (B s) y)
      (fderiv ℝ (fun z => (S z).toFun (B 0) y) (τ, t₀) ζ + w) 0 := by
  have h1 := (ht.differentiableAt (hB.comp_param (φ := fun c : Fin 1 → ℝ => c 0)
    (contDiff_apply ..).contDiffOn (mapsTo_univ _ _)) (fun c => hB' _) y).hasFDerivAt
  set L := fderiv ℝ (fun q : (Fin 1 → ℝ) × parameterSpace K × ℝ => (S q.2).toFun (B (q.1 0)) y)
    (0, τ, t₀)
  have h2 : HasDerivAt (fun (s : ℝ) (_ : Fin 1) => s) (fun _ => 1) 0 :=
    hasDerivAt_pi.2 fun _ => hasDerivAt_id 0
  have h3 := h1.comp_hasDerivAt_of_eq (0 : ℝ) (h2.prodMk hz) (by rw [h0]; rfl)
  have h4 := h1.comp_hasDerivAt_of_eq (0 : ℝ) (h2.prodMk (hasDerivAt_const 0 (τ, t₀))) rfl
  have h5 := HasFDerivAt.comp (τ, t₀) h1 (hasFDerivAt_prodMk_right (0 : Fin 1 → ℝ) (τ, t₀))
  refine h3.congr_deriv ?_
  have h6 : fderiv ℝ (fun z => (S z).toFun (B 0) y) (τ, t₀) ζ = L (0, ζ) :=
    congrArg (fun L => L ζ) h5.fderiv
  rw [h6, hw.unique h4, ← map_add, Prod.mk_add_mk, zero_add, add_zero]

/-- The displacement is differentiable in the parameter. -/
private theorem differentiable_displacement (x : ℍ[ℝ]) :
    Differentiable ℝ fun v : parameterSpace K => displacement χ v x :=
  .fun_sum fun i _ => ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (parameterSpace K).subtypeL).differentiable.mul_const _

/-- The displacement is linear in the parameter. -/
private theorem displacement_smul (s : ℝ) (v : Fin n → ℝ) (x : ℍ[ℝ]) :
    displacement χ (s • v) x = s * displacement χ v x := by
  simp [displacement, Finset.mul_sum, mul_assoc]

section Matrix

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {B : Matrix (Fin 3) (Fin 3) ℝ}
  {p : V' → Fin 3 → ℍ[ℝ]} {v₀ : V'}

/-- The components of differentiable vectors in another frame. -/
private theorem differentiableAt_of_sum_smul (hB : IsUnit B.det)
    (h : ∀ i, DifferentiableAt ℝ (fun v => ∑ k, B i k • p v k) v₀) (k : Fin 3) :
    DifferentiableAt ℝ (fun v => p v k) v₀ := by
  have h1 (v : V') : p v k = ∑ i, B⁻¹ k i • ∑ l, B i l • p v l := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, B.nonsing_inv_mul hB, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [funext h1]
  exact .fun_sum fun i _ => (h i).fun_const_smul _

end Matrix

/-- The derivative of a function which is turned by another one. -/
private theorem turn_aux {q q' φ D a : ℍ[ℝ]} (h : q ≠ 0) :
    (q' * φ + q * (D + ⁅φ, q⁻¹ * a * q + q⁻¹ * q'⁆)) * q⁻¹ + q * φ * -(q⁻¹ * q' * q⁻¹) +
      ⁅a, q * φ * q⁻¹⁆ = q * D * q⁻¹ := by
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc,
    mul_inv_cancel_left₀ h, mul_inv_cancel₀ h, mul_one]
  abel

section Slab

variable (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1))
  (hs : IsStaticSlab F r t₀ N V g M R' ρ c u U b)
  (ht : IsStaticTerm W P τ e Q θ t₀ V g M R' ρ c U b f S) {q : ℝ → ℍ[ℝ] → ℍ[ℝ]}
  (hq : ∀ t x, ‖q t x‖ = 1) (hq' : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ V,
    ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => q p.1 (‖p.2‖⁻¹ • p.2)) (t, x))
  {A' : ℝ × N.Slice → FormSpace} (hA' : N.bundle.cylinder.IsConnection A') {A : PairPath}
  (hA : ∀ᶠ t in 𝓝 t₀, ∀ y, ρ y ∈ V → A' (t, y) = WithLp.toLp 2 (Fin.cons
    ((q t (ρ y))⁻¹ * (A t).1 (ρ y) * q t (ρ y) + (q t (ρ y))⁻¹ * deriv (fun s => q s (ρ y)) t)
    (readForm R' ρ (gaugeTransform (q t) (A t).2 - M) y))) {y : N.Slice} (hy : ρ y ∈ V)
include hχ hs ht hq hq' hA' hA hy

/-- **The derivative of the perturbations** along the translations of the pieces. -/
theorem IsStaticTerm.fderiv_slide :
    (∀ k, DifferentiableAt ℝ (fun v : parameterSpace K =>
      P (τ + v : parameterSpace K) (t₀ + displacement χ v (ρ y))
        (slide (displacement χ v) A (t₀ + displacement χ v (ρ y))).2 k (ρ y)) 0) ∧
    ∀ (v : parameterSpace K) (i : Fin 3),
      ∑ k, R' (ρ y) i k • fderiv ℝ (fun v : parameterSpace K =>
        P (τ + v : parameterSpace K) (t₀ + displacement χ v (ρ y))
          (slide (displacement χ v) A (t₀ + displacement χ v (ρ y))).2 k (ρ y)) 0 v =
      q t₀ (ρ y) * (fderiv ℝ (fun z => (S z).toFun (timeSlice A' t₀) y) (τ, t₀)
          (v, displacement χ v (ρ y)) + (S (τ, t₀)).deriv (timeSlice A' t₀)
            (fun x => (displacement χ v (ρ y) - displacement χ v (ρ x)) •
              WithLp.toLp 2 fun i => N.bundle.cylinder.curvature A' 0 i.succ (t₀, x)) y) i *
        (q t₀ (ρ y))⁻¹ := by
  have := hs.compactSpace
  set p : parameterSpace K → Fin 3 → ℍ[ℝ] := fun v k =>
    P (τ + v : parameterSpace K) (t₀ + displacement χ v (ρ y))
      (slide (displacement χ v) A (t₀ + displacement χ v (ρ y))).2 k (ρ y)
  have h1 : ∀ᶠ v : parameterSpace K in 𝓝 0, ∀ i, ∑ k, R' (ρ y) i k • p v k =
      q t₀ (ρ y) * (S (τ + v, t₀ + displacement χ v (ρ y))).toFun (N.frame.graphForm A'
          fun x => t₀ + displacement χ v (ρ y) - displacement χ v (ρ x)) y i *
            (q t₀ (ρ y))⁻¹ := by
    filter_upwards [(Continuous.prodMk_left t₀).continuousAt.eventually
      (ht.eventually_readForm_eq hχ hs hq hq' hA' hA)] with v hv i using hv y hy i
  have h2 : DifferentiableAt ℝ (fun v : parameterSpace K =>
      (S (τ + v, t₀ + displacement χ v (ρ y))).toFun (N.frame.graphForm A'
          fun x => t₀ + displacement χ v (ρ y) - displacement χ v (ρ x)) y) 0 := by
    have h3 : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
        fun z : (Fin n → ℝ) × Cover (𝓡 3) N.Slice =>
          t₀ + displacement χ z.1 (ρ y) - displacement χ z.1 (ρ (proj z.2)) := by
      have h4 (i : Fin n) : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
          fun z : (Fin n → ℝ) × Cover (𝓡 3) N.Slice => z.1 i :=
        (contDiff_apply ℝ ℝ i).contMDiff.comp contMDiff_fst
      exact (contMDiff_const.add (contMDiff_finsetSum fun i _ => (h4 i).mul contMDiff_const)).sub
        (contMDiff_finsetSum fun i _ => (h4 i).mul
          ((hs.isSphere.isSmoothFunction (hχ i)).comp contMDiff_snd))
    have h4 := ht.differentiableAt (QuaternionBundle.isSmoothFamily_graphForm
      (f := fun (c : Fin n → ℝ) x => t₀ + displacement χ c (ρ y) - displacement χ c (ρ x)) hA'.1 h3)
      (fun c => hA'.graphForm (h3.comp (contMDiff_const.prodMk contMDiff_id))) y
    have h5 : DifferentiableAt ℝ (fun v : parameterSpace K =>
        ((v : Fin n → ℝ), (τ + v, t₀ + displacement χ v (ρ y)))) 0 :=
      (parameterSpace K).subtypeL.differentiableAt.prodMk
        ((differentiableAt_id.const_add _).prodMk ((differentiable_displacement _ _).const_add _))
    exact DifferentiableAt.comp (0 : parameterSpace K) (by simpa [displacement] using h4) h5
  have h6 (i : Fin 3) : DifferentiableAt ℝ (fun v => ∑ k, R' (ρ y) i k • p v k) 0 := by
    have h7 := ((differentiableAt_piLp 2).1 h2 i).const_mul (q t₀ (ρ y)) |>.mul_const (q t₀ (ρ y))⁻¹
    exact h7.congr_of_eventuallyEq (h1.mono fun v hv => hv i)
  have h7 := differentiableAt_of_sum_smul (hs.isSphere.isReading.det_pos hy).ne'.isUnit h6
  refine ⟨h7, fun v i => ?_⟩
  have h8 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h9 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((h7 k).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h8 (zero_smul ℝ v).symm).fun_const_smul
      (R' (ρ y) i k)
  refine h9.unique ?_
  set η : N.Slice → ℝ := fun x => displacement χ v (ρ y) - displacement χ v (ρ x)
  have h10 : IsSmoothFunction (𝓡 3) η := contMDiff_const.sub
    (hs.isSphere.isSmoothFunction (SingularCobordism.smoothOn_displacement hχ v))
  have h11 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun z : ℝ × Cover (𝓡 3) N.Slice => t₀ + z.1 * η (proj z.2) :=
    contMDiff_const.add (contMDiff_fst.mul (h10.comp contMDiff_snd))
  have h12 := (S (τ, t₀)).hasDerivAt_graphForm hA' h10 t₀ y
  have h13 := ht.hasDerivAt (QuaternionBundle.isSmoothFamily_graphForm
    (f := fun s x => t₀ + s * η x) hA'.1 h11)
    (fun s => hA'.graphForm (h11.comp (contMDiff_const.prodMk contMDiff_id)))
    (z := fun s => (τ + s • v, t₀ + s * displacement χ v (ρ y))) (by simp)
    ((h8.const_add τ).prodMk (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add t₀)) h12
  have h14 := (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    h13).const_mul (q t₀ (ρ y))).mul_const (q t₀ (ρ y))⁻¹
  refine (h14.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h8.continuousAt.eventually (by simpa only [zero_smul] using h1)] with s hs
    refine (hs i).trans ?_
    simp [displacement_smul, η, mul_sub, add_sub_assoc]
  · simp [N.frame.graphForm_const, η, Ring.lie_def]

/-- **The derivative of the perturbation in the time.** -/
theorem IsStaticTerm.deriv_time :
    (∀ k, DifferentiableAt ℝ (fun t => P τ t (A t).2 k (ρ y)) t₀) ∧
    ∀ i : Fin 3, ∑ k, R' (ρ y) i k • (deriv (fun t => P τ t (A t).2 k (ρ y)) t₀ +
        ⁅(A t₀).1 (ρ y), P τ t₀ (A t₀).2 k (ρ y)⁆) =
      q t₀ (ρ y) * (fderiv ℝ (fun z => (S z).toFun (timeSlice A' t₀) y) (τ, t₀) (0, 1) +
        (S (τ, t₀)).deriv (timeSlice A' t₀)
          (fun x => WithLp.toLp 2 fun i => N.bundle.cylinder.curvature A' 0 i.succ (t₀, x)) y) i *
        (q t₀ (ρ y))⁻¹ := by
  have := hs.compactSpace
  set p : ℝ → Fin 3 → ℍ[ℝ] := fun t k => P τ t (A t).2 k (ρ y)
  set Φ : ℝ → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun t =>
    (S (τ, t)).toFun (timeSlice A' t) y
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ i, ∑ k, R' (ρ y) i k • p t k =
      q t (ρ y) * Φ t i * (q t (ρ y))⁻¹ := by
    have h2 : displacement χ (0 : parameterSpace K) = fun _ => 0 := by
      funext z
      simp [displacement]
    have h3 (t : ℝ) : slide (fun _ => 0) A t = A t := by
      refine Prod.ext ?_ ?_
      · simp [slide]
      · funext k z
        simp [slide, frameDeriv]
    filter_upwards [(Continuous.prodMk_right (0 : parameterSpace K)).continuousAt.eventually
      (ht.eventually_readForm_eq hχ hs hq hq' hA' hA)] with t h4 i
    have h5 := h4 y hy i
    simp only [h2, h3, add_zero, sub_zero, N.frame.graphForm_const] at h5
    exact h5
  have hq0 (t : ℝ) : q t (ρ y) ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  have h4 := (S (τ, t₀)).hasDerivAt_graphForm hA' (η := fun _ => 1) contMDiff_const t₀ y
  have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun z : ℝ × Cover (𝓡 3) N.Slice => t₀ + z.1 * 1 :=
    contMDiff_const.add (contMDiff_fst.mul contMDiff_const)
  have hΦ := ht.hasDerivAt (QuaternionBundle.isSmoothFamily_graphForm (f := fun s _ => t₀ + s * 1)
    hA'.1 h5) (fun s => hA'.graphForm (h5.comp (contMDiff_const.prodMk contMDiff_id)))
    (z := fun s => (τ, t₀ + s)) (by simp)
    ((hasDerivAt_const 0 τ).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t₀)) h4
  simp only [mul_one, add_zero, N.frame.graphForm_const, one_smul] at hΦ
  set Φ' := fderiv ℝ (fun z => (S z).toFun (timeSlice A' t₀) y) (τ, t₀) (0, 1) +
    ((S (τ, t₀)).deriv (timeSlice A' t₀)
      (fun x => WithLp.toLp 2 fun i => N.bundle.cylinder.curvature A' 0 i.succ (t₀, x)) y +
      WithLp.toLp 2 fun i => ⁅(S (τ, t₀)).toFun (timeSlice A' t₀) y i, A' (t₀, y) 0⁆)
  have hΦ1 : HasDerivAt Φ Φ' t₀ := by
    have h6 := HasDerivAt.comp_sub_const t₀ t₀ (by rwa [sub_self])
    simpa only [add_sub_cancel] using h6
  have hq1 : HasDerivAt (fun t => q t (ρ y)) (deriv (fun t => q t (ρ y)) t₀) t₀ := by
    have h6 := (hq'.self_of_nhds _ hy).differentiableAt (by simp)
    have h7 := DifferentiableAt.comp t₀ (f := fun t => (t, ρ y)) h6 (by fun_prop)
    refine (h7.congr_of_eventuallyEq (.of_forall fun t => ?_)).hasDerivAt
    simp [hs.isSphere.norm_eq_one]
  have hq2 : HasDerivAt (fun t => (q t (ρ y))⁻¹)
      (-((q t₀ (ρ y))⁻¹ * deriv (fun t => q t (ρ y)) t₀ * (q t₀ (ρ y))⁻¹)) t₀ :=
    ((hasFDerivAt_inv' (𝕜 := ℝ) (hq0 t₀)).comp_hasDerivAt t₀ hq1).congr_deriv (by simp)
  have h6 (i : Fin 3) := (((hq1.mul ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ])
    i).hasFDerivAt.comp_hasDerivAt t₀ hΦ1)).mul hq2).congr_of_eventuallyEq (h1.mono fun t h => h i))
  have h7 := differentiableAt_of_sum_smul (hs.isSphere.isReading.det_pos hy).ne'.isUnit
    fun i => (h6 i).differentiableAt
  refine ⟨h7, fun i => ?_⟩
  have h9 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (h7 k).hasDerivAt.fun_const_smul (R' (ρ y) i k)
  have h10 := h9.unique (h6 i)
  have h11 : ⁅(A t₀).1 (ρ y), ∑ k, R' (ρ y) i k • p t₀ k⁆ = ∑ k, R' (ρ y) i k •
      ⁅(A t₀).1 (ρ y), p t₀ k⁆ := by
    simp [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, smul_sub]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [h10, ← h11, h1.self_of_nhds i]
  have h12 : Φ' i = (fderiv ℝ (fun z => (S z).toFun (timeSlice A' t₀) y) (τ, t₀) (0, 1) +
      (S (τ, t₀)).deriv (timeSlice A' t₀) (fun x => WithLp.toLp 2 fun i =>
        N.bundle.cylinder.curvature A' 0 i.succ (t₀, x)) y) i + ⁅Φ t₀ i, A' (t₀, y) 0⁆ := by
    simp only [Φ', PiLp.add_apply, add_assoc]
    rfl
  have h13 : A' (t₀, y) 0 = (q t₀ (ρ y))⁻¹ * (A t₀).1 (ρ y) * q t₀ (ρ y) +
      (q t₀ (ρ y))⁻¹ * deriv (fun s => q s (ρ y)) t₀ :=
    congrArg (fun v : FormSpace => v 0) (hA.self_of_nhds y hy)
  rw [h13] at h12
  refine Eq.trans ?_ (turn_aux (q' := deriv (fun s => q s (ρ y)) t₀) (φ := Φ t₀ i)
    (a := (A t₀).1 (ρ y)) (hq0 t₀))
  exact congrArg (fun z => (_ + _ * z) * _ + _ + _) h12

end Slab


omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- **The contraction over a static slab** with the time. -/
theorem IsStaticSlab.formMap_contraction [I.Boundaryless]
    (hs : IsStaticSlab F r t₀ N V g M R' ρ c u U b) (hr : IsSmoothFunction I fun x => (r x).1)
    {a : X → FormSpace} (ha : F.IsConnection a)
    {A' : ℝ × N.Slice → FormSpace} (hA : ∀ᶠ t in 𝓝 t₀, ∀ y,
      A' (t, y) = formMap 1 (U (t, y)).symm (a (c (t, y))) + b (t, y)) (y : N.Slice) :
    formMap 1 (U (t₀, y)).symm (F.contraction (fun x => (r x).1) a (c (t₀, y))) =
      N.bundle.cylinder.curvatureForm A' (t₀, y) 0 := by
  have hc : (t₀, y) ∈ c.source := hs.mem_source.self_of_nhds y
  have h1 := hs.isBundleMap.contraction_eq hc (hr.isDiffFunctionAt _)
    (fun _ _ => one_mem _) (ha.1.isDiffAt _)
  refine h1.symm.trans ?_
  have h2 : (fun x => (r x).1) ∘ c =ᶠ[𝓝 (t₀, y)] Prod.fst := by
    filter_upwards [c.open_source.mem_nhds hc] with p hp
    exact congrArg Prod.fst (hs.apply_eq hp)
  have h3 : (fun p => formMap 1 (U p).symm (a (c p)) + b p) =ᶠ[𝓝 (t₀, y)] A' := by
    filter_upwards [continuous_fst.continuousAt.eventually hA] with p hp using (hp p.2).symm
  have h4 : _ = _ := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    congrArg (· • N.bundle.cylinder.curvatureForm
      (fun p => formMap 1 (U p).symm (a (c p)) + b p) (t₀, y) i)
        ((N.frame.cylinder.frameDeriv_congr i h2).trans (N.frame.frameDeriv_fst i _))
  refine h4.trans ?_
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact PiLp.ext fun m => QuaternionBundle.curvature_congr h3 0 m

/-- **The perturbation over the orbifold**, when the parameter and the connection change. -/
theorem IsStaticTerm.hasDerivAt_term [I.Boundaryless]
    (hs : IsStaticSlab F r t₀ N V g M R' ρ c u U b)
    (ht : IsStaticTerm W P τ e Q θ t₀ V g M R' ρ c U b f S)
    (hr : IsSmoothFunction I fun x => (r x).1) (hθ0 : ∀ x, θ (e τ) x = (r x).1)
    (hθ : ∀ x, DifferentiableAt ℝ (fun l => θ l x) (e τ)) {a : X → FormSpace}
    (ha : F.IsConnection a) {A' : ℝ × N.Slice → FormSpace} (hA' : N.bundle.cylinder.IsConnection A')
    (hA : ∀ᶠ t in 𝓝 t₀, ∀ y, A' (t, y) = formMap 1 (U (t, y)).symm (a (c (t, y))) + b (t, y))
    {γ : X → ℝ} (hγ : IsSmoothFunction I γ) (v : parameterSpace K) (y : N.Slice) :
    HasDerivAt (fun s : ℝ => Q.term (e τ + s • e v)
        (a + s • fun x => γ x • F.contraction (fun x => (r x).1) a x) (c (t₀, y)))
      (formMap 1 (U (t₀, y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (headForm 3 ℍ[ℝ]
        (fderiv ℝ (fun z => (S z).toFun (timeSlice A' t₀) y) (τ, t₀)
          (v, fderiv ℝ (fun l => θ l (c (t₀, y))) (e τ) (e v)) +
        (S (τ, t₀)).deriv (timeSlice A' t₀) (fun x => γ (c (t₀, x)) •
          WithLp.toLp 2 fun i => N.bundle.cylinder.curvature A' 0 i.succ (t₀, x)) y))) 0 := by
  set Z : X → FormSpace := fun x => γ x • F.contraction (fun x => (r x).1) a x
  have hZ : F.IsConnection Z := ⟨(ha.contraction hr).1.smul hγ, fun x i =>
    InstantonKnot.imaginary.smul_mem _ ((ha.contraction hr).2 x i)⟩
  set b₁ : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun x => γ (c (t₀, x)) •
    WithLp.toLp 2 fun i => N.bundle.cylinder.curvature A' 0 i.succ (t₀, x)
  obtain ⟨A₁, hA₁, h1⟩ := hs.exists_isConnection hZ
  obtain ⟨A₂, hA₂, h2⟩ := hs.exists_isConnection QuaternionBundle.isConnection_zero
  have h3 : timeSlice A₁ t₀ - timeSlice A₂ t₀ = b₁ := by
    funext x
    refine PiLp.ext fun i => ?_
    have h4 : A₁ (t₀, x) - A₂ (t₀, x) =
        γ (c (t₀, x)) • N.bundle.cylinder.curvatureForm A' (t₀, x) 0 := by
      rw [h1.self_of_nhds x, h2.self_of_nhds x, add_sub_add_right_eq_sub, Pi.zero_apply, map_zero,
        sub_zero, map_smul, hs.formMap_contraction hr ha hA]
    exact congrArg (fun v : FormSpace => v i.succ) h4
  have hA0 := hA'.isConnectionPath_timeSlice.isConnection t₀
  have hb : N.bundle.IsConnection b₁ := by
    have h4 := hA₁.isConnectionPath_timeSlice.isConnection t₀
    have h5 := hA₂.isConnectionPath_timeSlice.isConnection t₀
    rw [← h3]
    exact ⟨h4.1.sub h5.1, fun x i => InstantonKnot.imaginary.sub_mem (h4.2 x i) (h5.2 x i)⟩
  have h4 := (S (τ, t₀)).hasDerivAt 0 y (hA0.line hb)
  have h5 (x : N.Slice) : deriv (fun s : ℝ => (timeSlice A' t₀ + s • b₁) x) 0 = b₁ x := by
    have h6 := ((hasDerivAt_id (0 : ℝ)).smul_const (b₁ x)).const_add (timeSlice A' t₀ x)
    exact h6.deriv.trans (one_smul _ _)
  simp only [zero_smul, add_zero, h5] at h4
  have h6 : HasDerivAt (fun s : ℝ => e τ + s • e v) (e v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e v)).const_add (e τ)
  have h7 := (hθ (c (t₀, y))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h6 (by simp)
  have h8 : θ (e τ) (c (t₀, y)) = t₀ :=
    (hθ0 _).trans (congrArg Prod.fst (hs.apply_eq (hs.mem_source.self_of_nhds y)))
  have h9 := ht.hasDerivAt (B := fun s : ℝ => timeSlice A' t₀ + s • b₁)
    (hA0.1.isSmoothFamily.add (MetricBundle.IsSmoothFamily.smul contDiffOn_id hb.1.isSmoothFamily))
    (fun s => (hA0.line hb).isConnection s)
    (z := fun s => (τ + s • v, θ (e τ + s • e v) (c (t₀, y)))) (by simp [h8])
    ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add τ).prodMk h7) h4
  have h10 := (formMap 1 (U (t₀, y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h9)
  refine (h10.congr_of_eventuallyEq ?_).congr_deriv ?_
  · have h11 : Tendsto (fun s : ℝ => (e τ + s • e v, t₀)) (𝓝 0) (𝓝 (e τ, t₀)) := by
      simpa using h6.continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x := t₀))
    filter_upwards [h11.eventually ht.familyTerm_eq] with s h12
    have h13 : timeSlice (fun p => formMap 1 (U p).symm ((a + s • Z) (c p)) + b p) t₀ =
        timeSlice A' t₀ + s • b₁ := by
      funext x
      refine PiLp.ext fun i => ?_
      have h14 : formMap 1 (U (t₀, x)).symm ((a + s • Z) (c (t₀, x))) + b (t₀, x) =
          A' (t₀, x) + s • γ (c (t₀, x)) • N.bundle.cylinder.curvatureForm A' (t₀, x) 0 := by
        rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul, map_smul,
          hs.formMap_contraction hr ha hA, hA.self_of_nhds x, add_right_comm]
      exact congrArg (fun v : FormSpace => v i.succ) h14
    have h15 : F.IsConnection (a + s • Z) := (ha.line hZ).isConnection s
    refine (h12 _ h15 y).trans ?_
    rw [h13, map_add, map_smul, e.symm_apply_apply, e.symm_apply_apply]
    rfl
  · simp


variable {G : (Fin n → ℝ) → Gram4} {A₀ : (Fin n → ℝ) → PairPath} {R : Gram4} [I.Boundaryless]

/-- **The derivative of the perturbations.**  When the pieces are translated, the perturbations over
the cobordism and over the orbifold change in the same way, up to a translation of the solution in
the time. -/
theorem IsFamilyReading.hasDerivAt_term (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r)
    (hQ : IsFamilyReading W G P χ τ r e Q θ) {a : X → FormSpace} (ha : F.IsConnection a)
    {A : PairPath} (hA : ∀ x, (r x).2 ∈ W τ (r x).1 → a x = InstantonKnot.readPath R r (A - A₀ τ) x)
    (v : parameterSpace K) {γ : X → ℝ} (hγ : IsSmoothFunction I γ)
    (hγ' : ∀ x, γ x = fderiv ℝ (fun l => θ l x) (e τ) (e v) - displacement χ v (r x).2) {x : X}
    (hx : (r x).2 ∈ W τ (r x).1) :
    (∀ k, DifferentiableAt ℝ (fun v : parameterSpace K =>
      P (τ + v : parameterSpace K) ((r x).1 + displacement χ v (r x).2)
        (slide (displacement χ v) A ((r x).1 + displacement χ v (r x).2)).2 k (r x).2) 0) ∧
    ∃ w₁ w₂, HasDerivAt (fun s : ℝ => Q.term (e τ + s • e v) a x) w₁ 0 ∧
      HasDerivAt (fun s : ℝ => Q.term (e τ)
        (a + s • fun x => γ x • F.contraction (fun x => (r x).1) a x) x) w₂ 0 ∧
      w₁ + w₂ = InstantonKnot.readValue R r (fun t => (0, fun k z =>
        fderiv ℝ (fun v : parameterSpace K => P (τ + v : parameterSpace K) (t + displacement χ v z)
          (slide (displacement χ v) A (t + displacement χ v z)).2 k z) 0 v)) x +
        γ x • InstantonKnot.readValue R r (fun t => (0, fun k z =>
          deriv (fun s => P τ s (A s).2 k z) t + ⁅(A t).1 z, P τ t (A t).2 k z⁆)) x := by
  have hr : IsSmoothFunction I fun x => (r x).1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).contMDiff.comp h.isReading.contMDiff
  have hZ : F.IsConnection fun x => γ x • F.contraction (fun x => (r x).1) a x :=
    ⟨(ha.contraction hr).1.smul hγ, fun x i =>
      InstantonKnot.imaginary.smul_mem _ ((ha.contraction hr).2 x i)⟩
  rcases hQ.isStaticTerm (r x).1 with ⟨h1, h2⟩ | ⟨N, V, g, M, R', ρ, c, u, U, b, f, S, hs, ht⟩
  · have h3 : Tendsto (fun v : parameterSpace K => (τ + v, (r x).1 + displacement χ v (r x).2))
        (𝓝 0) (𝓝 (τ, (r x).1)) := by
      have h4 := ((continuous_const_add τ).tendsto 0).prodMk_nhds
        ((differentiable_displacement (χ := χ) (r x).2 0).continuousAt.tendsto.const_add (r x).1)
      simpa [displacement] using h4
    have h4 (k : Fin 3) : (fun v : parameterSpace K =>
        P (τ + v : parameterSpace K) ((r x).1 + displacement χ v (r x).2)
          (slide (displacement χ v) A ((r x).1 + displacement χ v (r x).2)).2 k (r x).2) =ᶠ[𝓝 0]
        fun _ => 0 := by
      filter_upwards [h3.eventually h1] with v hv using
        hv _ k _ ((hQ.isTrivialisation.2 v (r x).1 (r x).2).2 hx)
    have h5 : ∀ᶠ s in 𝓝 (r x).1, (r x).2 ∈ W τ s := by
      have h6 := (Continuous.prodMk_left (r x).2).continuousAt.eventually
        (h.isReading.isOpen.mem_nhds (x := r x) (by simpa [h.norm_eq_one] using hx))
      filter_upwards [h6] with s hs
      simpa [h.norm_eq_one] using hs
    have h6 (k : Fin 3) : (fun s => P τ s (A s).2 k (r x).2) =ᶠ[𝓝 (r x).1] fun _ => 0 := by
      filter_upwards [h5, (Continuous.prodMk_right τ).continuousAt.eventually h1] with s hs hs'
        using hs' _ k _ hs
    refine ⟨fun k => (differentiableAt_const 0).congr_of_eventuallyEq (h4 k), 0, 0,
      (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq ?_,
      (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (.of_forall fun s =>
        h2.self_of_nhds _ ((ha.line hZ).isConnection s) x rfl), ?_⟩
    · have h7 : Tendsto (fun s : ℝ => (e τ + s • e v, (r x).1)) (𝓝 0) (𝓝 (e τ, (r x).1)) :=
        (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
      filter_upwards [h7.eventually h2] with s hs using hs a ha x rfl
    · have h8 (k : Fin 3) : P τ (r x).1 (A (r x).1).2 k (r x).2 = 0 := (h6 k).self_of_nhds
      refine PiLp.ext (Fin.cases ?_ fun i => ?_)
      · simp [InstantonKnot.readValue]
      · simp only [InstantonKnot.readValue, (h4 _).fderiv_eq, (h6 _).deriv_eq, h8]
        simp [Ring.lie_def]
  have hW : ∀ᶠ t in 𝓝 (r x).1, W τ t = V :=
    (Continuous.prodMk_right τ).continuousAt.eventually ht.slice_eq
  obtain ⟨hR, q, A', hq, hq', hA', h1, h2⟩ := hs.exists_reading h hW ha hA
  have h2' := h2.mono fun t h y hy => (h y hy).2
  rw [hW.self_of_nhds] at hx
  obtain ⟨y, hy⟩ := hs.isSphere.subset_range hx
  have hy' : ρ y ∈ V := hy ▸ hx
  have h3 : r (c ((r x).1, y)) = ((r x).1, ρ y) := hs.apply_eq (hs.mem_source.self_of_nhds y)
  have h4 : c ((r x).1, y) = x := h.injective (h3.trans (Prod.ext rfl hy))
  obtain ⟨h5, h6⟩ := ht.fderiv_slide hQ.isTrivialisation.1 hs hq hq' hA' h2' hy'
  obtain ⟨h7, h8⟩ := ht.deriv_time hQ.isTrivialisation.1 hs hq hq' hA' h2' hy'
  have hθ (x : X) : DifferentiableAt ℝ (fun l => θ l x) (e τ) := by
    have h9 := (hQ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := lift x)))).contDiff
    simpa [Function.comp_def, proj_lift] using h9.differentiable (by simp) (e τ)
  have h9 := ht.hasDerivAt_term hs hr hQ.time_eq hθ ha hA' h1 (γ := 0) contMDiff_const v y
  have h9' := ht.hasDerivAt_term hs hr hQ.time_eq hθ ha hA' h1 hγ 0 y
  simp only [h4, Pi.zero_apply, zero_smul, ← Pi.zero_def, smul_zero, add_zero] at h9
  simp only [h4, map_zero, smul_zero, add_zero] at h9'
  simp only [hy] at h5 h6 h7 h8
  refine ⟨h5, _, _, h9, h9', ?_⟩
  rw [← map_add, ← map_add]
  rw [readValue_eq hy.symm (hR.self_of_nhds _ hy'), readValue_eq hy.symm (hR.self_of_nhds _ hy')]
  refine PiLp.ext fun μ => ?_
  rw [InstantonKnot.formMap_one_apply, (h2.self_of_nhds y hy').1]
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [headForm]
  set D := fderiv ℝ (fun z => (S z).toFun (timeSlice A' (r x).1) y) (τ, (r x).1)
  set B := timeSlice A' (r x).1
  set Ξ : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun x' =>
    WithLp.toLp 2 fun i => N.bundle.cylinder.curvature A' 0 i.succ ((r x).1, x')
  have h10 : (S (τ, (r x).1)).deriv B (fun x' => γ (c ((r x).1, x')) • Ξ x') y =
      (S (τ, (r x).1)).deriv B
        (fun x' => (displacement χ v (r x).2 - displacement χ v (ρ x')) • Ξ x') y +
          γ x • (S (τ, (r x).1)).deriv B Ξ y := by
    have h10 (x' : N.Slice) : γ (c ((r x).1, x')) =
        displacement χ v (r x).2 - displacement χ v (ρ x') + γ x := by
      have h11 : (fun l => θ l (c ((r x).1, x'))) =ᶠ[𝓝 (e τ)] fun l => θ l x := by
        filter_upwards [(Continuous.prodMk_left (r x).1).continuousAt.eventually ht.time_eq]
          with l hl
        exact (hl x' y).trans (congrArg (θ l) h4)
      have h12 : r (c ((r x).1, x')) = ((r x).1, ρ x') :=
        hs.apply_eq (hs.mem_source.self_of_nhds x')
      rw [hγ', hγ', h11.fderiv_eq, h12]
      ring
    have h11 : N.bundle.IsConnection Ξ := ⟨hA'.isSmooth_curvature_cylinder_zero.slice (r x).1,
      fun z i => QuaternionBundle.re_curvature hA'.2 (hA'.1.isDiffAt _) 0 i.succ⟩
    have h12 : IsSmoothFunction (𝓡 3)
        fun x' => displacement χ v (r x).2 - displacement χ v (ρ x') :=
      contMDiff_const.sub (hs.isSphere.isSmoothFunction
        (SingularCobordism.smoothOn_displacement hQ.isTrivialisation.1 v))
    have h13 : N.bundle.IsConnection
        fun x' => (displacement χ v (r x).2 - displacement χ v (ρ x')) • Ξ x' :=
      ⟨h11.1.smul h12, fun z i => InstantonKnot.imaginary.smul_mem _ (h11.2 z i)⟩
    have h14 : N.bundle.IsConnection (γ x • Ξ) :=
      ⟨h11.1.smul contMDiff_const, fun z i => InstantonKnot.imaginary.smul_mem _ (h11.2 z i)⟩
    have hB : N.bundle.IsConnection B := hA'.isConnectionPath_timeSlice.isConnection _
    have h15 := congrFun ((S (τ, (r x).1)).deriv_add hB h13 h14) y
    rw [(S (τ, (r x).1)).deriv_smul _ hB h11] at h15
    refine Eq.trans (congrArg (fun b => (S (τ, (r x).1)).deriv B b y) ?_) h15
    funext x'
    simp only [h10, add_smul]
    rfl
  have h11 : D (v, fderiv ℝ (fun l => θ l x) (e τ) (e v)) =
      D (v, displacement χ v (r x).2) + γ x • D (0, 1) := by
    rw [← map_smul, ← map_add, hγ' x]
    simp
  have h12 := h6 v i
  have h13 := h8 i
  have h14 : (S (τ, (r x).1)).deriv B 0 = 0 := by
    have h14 := (S (τ, (r x).1)).deriv_smul 0
      (hA'.isConnectionPath_timeSlice.isConnection (r x).1) QuaternionBundle.isConnection_zero
    rwa [smul_zero, zero_smul] at h14
  rw [h10, h11, h14, Prod.mk_zero_zero, map_zero, zero_add, Pi.zero_apply, add_zero]
  simp only [PiLp.add_apply, PiLp.smul_apply, Fin.cons_succ, readForm, hy, h12, h13]
  have h15 (p p' w w' : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      headForm 3 ℍ[ℝ] (p + γ x • p' + (w + γ x • w')) i.succ = p i + w i + γ x • (p' i + w' i) := by
    show (p + γ x • p' + (w + γ x • w')) i = _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_add]
    abel
  rw [h15, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

end FurtherProofs.Orbifold
