/-
The connection of a surface on the connections of a bundle split by a line bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Splitting

/-!
# The connection of a surface under gauge transformations

On the bundle of a line bundle, the connection of a surface over the irreducible connections changes
by a function `g` on the parameters if the connections change by the constant gauge transformations
`g`.  The factor is the inverse of the degree of the line bundle over the surface.

## Main definition

* `FurtherProofs.InstantonKnot.LineBundle.surfaceDegree L β`: the degree of `L` over the surface
  which belongs to `β`.

## Main result

* `FurtherProofs.InstantonKnot.LineBundle.isGaugeAt_surfaceConnection`: the connection of the
  surface under gauge transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Only the values of the first connection near the point matter. -/
theorem IsGaugeAt.congr_left {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A A' C : P → P →L[ℝ] ℍ[ℝ]} {g : P → ℍ[ℝ]} {p : P} (h : IsGaugeAt g A C p)
    (hA : A =ᶠ[𝓝 p] A') : IsGaugeAt g A' C p where
  ne_zero := h.ne_zero
  contDiffAt := h.contDiffAt
  differentiableAt_left := h.differentiableAt_left.congr_of_eventuallyEq hA.symm
  differentiableAt_right := h.differentiableAt_right
  eventually := by
    filter_upwards [h.eventually, hA] with q h1 h2 w
    rw [← h2, h1]

/-- The logarithmic derivative of a function with values on the circle is imaginary. -/
theorem exists_fderiv_eq_mul_I {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    {g : P → ℂ} (hg : DifferentiableAt ℝ g p) (hg1 : ∀ᶠ q in 𝓝 p, ‖g q‖ = 1) (w : P) :
    ∃ r : ℝ, fderiv ℝ g p w = r * Complex.I * g p := by
  have h := (hg.hasFDerivAt.norm_sq).unique ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq
    (hg1.mono fun q hq => by simp [hq]))
  have h1 := DFunLike.congr_fun h w
  have h2 : g p * starRingEnd ℂ (g p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg1.self_of_nhds]
    simp
  have h3 : (fderiv ℝ g p w * starRingEnd ℂ (g p)).re = 0 := by
    simp [Complex.inner] at h1
    simp
    linarith
  refine ⟨(fderiv ℝ g p w * starRingEnd ℂ (g p)).im, ?_⟩
  have h4 : (fderiv ℝ g p w * starRingEnd ℂ (g p)) =
      ((fderiv ℝ g p w * starRingEnd ℂ (g p)).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [h3]
  rw [← h4, mul_assoc, mul_comm (starRingEnd ℂ _), h2, mul_one]

namespace LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {L : LineBundle T}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {p : P} {g : P → ℂ}

/-- Constant complex numbers are parallel sections. -/
theorem deriv_ofComplex (i : Fin n) (z : ℂ) (x : M) :
    L.toQuaternionBundle.deriv i (fun _ => (z : ℍ[ℝ])) x = 0 := by
  have h : (MetricBundle.trivial T ℂ).IsDiffAt (fun _ => z) x :=
    (MetricBundle.isSmooth_trivial.2 contMDiff_const).isDiffAt x
  refine (L.isParallel_ofComplex.deriv h i).trans ?_
  rw [MetricBundle.deriv_trivial, frameDeriv_fun_const, map_zero]

theorem isSmooth_ofComplex (z : ℂ) : L.toQuaternionBundle.IsSmooth fun _ => (z : ℍ[ℝ]) :=
  L.isParallel_ofComplex.isSmooth (MetricBundle.isSmooth_trivial.2 contMDiff_const)

/-- Families of constant complex numbers are families of sections. -/
theorem isSmoothFamily_ofComplex (hg : ContDiffOn ℝ ∞ g U) :
    L.toQuaternionBundle.IsSmoothFamily U fun q _ => (g q : ℍ[ℝ]) :=
  L.isParallel_ofComplex.isSmoothFamily (MetricBundle.isSmoothFamily_trivial.2
    (hg.contMDiffOn.comp contMDiff_fst.contMDiffOn fun _ hz => hz.1))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ P] {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}

/-- The degree of a line bundle over the surface which belongs to `β`, up to a factor: the integral
of the product of `β` and the curvature. -/
def surfaceDegree (L : LineBundle T)
    (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) : ℝ :=
  ∫ x, ∑ i, ∑ j, β x i j *
    ⟪((Complex.I : ℂ) : ℍ[ℝ]), L.toQuaternionBundle.curvature 0 i j x⟫ ∂T.volume

variable {B B' : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {v : M → ℂ}
  [I.Boundaryless] [T2Space M] [T.HasGreen] [SigmaCompactSpace M]

/-- **The connection of a surface** changes by `g` if the connections change by `g v`, where `v` has
no derivatives along the surface. -/
theorem isGaugeAt_surfaceConnection (hβ : IsClosedBivector T β) (hL : L.surfaceDegree β ≠ 0)
    (hU : IsOpen U) (hB : L.toQuaternionBundle.forms.IsSmoothFamily U B)
    (hBi : MapsTo B U L.toQuaternionBundle.irreducibles)
    (hv : L.toQuaternionBundle.IsSmooth fun x => (v x : ℍ[ℝ])) (hv1 : ∀ x, ‖v x‖ = 1)
    (hvβ : ∀ x j, ∑ i, β x i j • L.toQuaternionBundle.deriv i (fun x => (v x : ℍ[ℝ])) x = 0)
    (hg : ContDiffOn ℝ ∞ g U) (hg1 : ∀ q ∈ U, ‖g q‖ = 1)
    (h : ∀ q ∈ U, B' q = L.toQuaternionBundle.gaugeTransform
      (fun x => ((v x * g q : ℂ) : ℍ[ℝ])) (B q)) (hp : p ∈ U) :
    IsGaugeAt (fun q => (g q : ℍ[ℝ]))
      (QuaternionBundle.parameterForm (L.toQuaternionBundle.surfaceConnection β
        (L.surfaceDegree β)⁻¹) B)
      (QuaternionBundle.parameterForm (L.toQuaternionBundle.surfaceConnection β
        (L.surfaceDegree β)⁻¹) B') p := by
  have hu : L.toQuaternionBundle.IsSmoothFamily U fun q x => ((v x * g q : ℂ) : ℍ[ℝ]) :=
    (L.toQuaternionBundle.isParallelPairing_mul.isSmoothFamily hv.isSmoothFamily
      (isSmoothFamily_ofComplex hg)).congr fun q _ x => Quaternion.coeComplex_mul _ _
  have hu' (q) (hq : q ∈ U) : (fun x => ((v x * g q : ℂ) : ℍ[ℝ])) ∈
      L.toQuaternionBundle.gaugeGroup := by
    refine ⟨hu.isSmooth hq, fun x => ?_⟩
    rw [norm_coeComplex, norm_mul, hv1, hg1 q hq, one_mul]
  have hB' : L.toQuaternionBundle.forms.IsSmoothFamily U B' :=
    (QuaternionBundle.isSmoothFamily_gaugeTransform hU hu hu' hB).congr
      fun q hq x => congrFun (h q hq) x
  have hBi' : MapsTo B' U L.toQuaternionBundle.irreducibles := fun q hq => h q hq ▸
    QuaternionBundle.mem_irreducibles_gaugeTransform (hBi hq) (hu' q hq)
  have hd {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
      (hB : L.toQuaternionBundle.forms.IsSmoothFamily U B)
      (hBi : MapsTo B U L.toQuaternionBundle.irreducibles) :=
    ((QuaternionBundle.contDiffOn_surfaceConnection (c := (L.surfaceDegree β)⁻¹) hβ hU hB
      hBi).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hgd {q} (hq : q ∈ U) : DifferentiableAt ℝ g q :=
    (hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hg' : ContDiffOn ℝ ∞ (fun q => (g q : ℍ[ℝ])) U :=
    (LinearMap.toContinuousLinearMap Quaternion.ofComplex.toLinearMap).contDiff.comp_contDiffOn hg
  refine ⟨fun h0 => ?_, (hg'.contDiffAt (hU.mem_nhds hp)).of_le (WithTop.coe_le_coe.2 le_top),
    hd hB hBi, hd hB' hBi', ?_⟩
  · have h1 := norm_coeComplex (g p)
    rw [h0, norm_zero, hg1 p hp] at h1
    exact zero_ne_one h1
  filter_upwards [hU.mem_nhds hp] with q hq w
  obtain ⟨r, hr⟩ := exists_fderiv_eq_mul_I (hgd hq)
    (Filter.eventually_of_mem (hU.mem_nhds hq) hg1) w
  have hgw (z : ℂ) : fderiv ℝ (fun q => ((z * g q : ℂ) : ℍ[ℝ])) q w =
      ((z * fderiv ℝ g q w : ℂ) : ℍ[ℝ]) := congrArg (· w)
    ((LinearMap.toContinuousLinearMap Quaternion.ofComplex.toLinearMap).hasFDerivAt.comp q
      ((hgd hq).hasFDerivAt.const_mul z)).fderiv
  have hI (r : ℝ) : ((r * Complex.I : ℂ) : ℍ[ℝ]) = r • ((Complex.I : ℂ) : ℍ[ℝ]) := by
    rw [← Complex.real_smul]
    exact map_smul Quaternion.ofComplex r Complex.I
  have h1 := QuaternionBundle.pullback_surfacePotential_gaugeTransform hβ hU hB hBi hu hu' hq
    (J := fun _ => ((Complex.I : ℂ) : ℍ[ℝ])) (v := fun _ => w) (t := r) ?_ (isSmooth_ofComplex _)
      ?_ ?_ ?_
  · have h2 : variation B' q = variation (fun q => L.toQuaternionBundle.gaugeTransform
        (fun x => ((v x * g q : ℂ) : ℍ[ℝ])) (B q)) q := LinearMap.ext fun w => funext fun x =>
      congrArg (fun l : P →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] => l w)
        (Filter.EventuallyEq.fderiv_eq
          (Filter.eventually_of_mem (hU.mem_nhds hq) fun q hq => congrFun (h q hq) x))
    have h3 : (L.toQuaternionBundle.surfacePotential β).pullback B' q (fun _ => w) =
        (L.toQuaternionBundle.surfacePotential β).pullback
          (fun q => L.toQuaternionBundle.gaugeTransform (fun x => ((v x * g q : ℂ) : ℍ[ℝ])) (B q)) q
            fun _ => w := by
      rw [SectionForm.pullback_apply, SectionForm.pullback_apply, h2, h q hq]
    have h4 := hgw 1
    simp only [one_mul] at h4
    rw [QuaternionBundle.parameterForm_surfaceConnection,
      QuaternionBundle.parameterForm_surfaceConnection, h3, h1, h4, hr, mul_add, mul_left_comm _ r]
    rw [show ∫ x, ∑ i, ∑ j, β x i j * ⟪((Complex.I : ℂ) : ℍ[ℝ]),
      L.toQuaternionBundle.curvature 0 i j x⟫ ∂T.volume = L.surfaceDegree β from rfl,
      inv_mul_cancel₀ hL, mul_one, ← hI, ← hI, ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_add]
    refine congrArg _ ?_
    push_cast
    ring
  · intro x j
    have h2 (i : Fin n) : L.toQuaternionBundle.deriv i (fun x => ((v x * g q : ℂ) : ℍ[ℝ])) x =
        L.toQuaternionBundle.deriv i (fun x => (v x : ℍ[ℝ])) x * g q := by
      simp only [Quaternion.coeComplex_mul]
      exact (QuaternionBundle.deriv_mul (hv.isDiffAt x) ((isSmooth_ofComplex _).isDiffAt x)).trans
        (by rw [deriv_ofComplex, mul_zero, add_zero])
    simp only [h2, ← smul_mul_assoc, ← Finset.sum_mul, hvβ, zero_mul]
  · simp
  · funext x
    ext i : 1
    rw [QuaternionBundle.covForm_zero]
    exact deriv_ofComplex i _ x
  · intro x
    rw [hgw, hr, inv_mul_eq_iff_eq_mul₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup (hu' q hq) x),
      ← hI, ← Quaternion.coeComplex_mul]
    exact congrArg _ (by ring)

end LineBundle

end FurtherProofs.InstantonKnot
