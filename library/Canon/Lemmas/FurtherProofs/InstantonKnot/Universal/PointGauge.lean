/-
Gauge transformations of families of connections, seen at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointConnection

/-!
# Families of gauge transformations at a point

A connection on the fibre at a point over the connections modulo gauge gives a connection on the
parameters of each smooth family of connections.  A smooth family of gauge transformations changes
it by a gauge transformation, the values at the point.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.isGaugeAt`: the change of gauge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
  {x : M} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {B B' : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : P → M → ℍ[ℝ]} {p : P}

omit [FiniteDimensional ℝ P] in
/-- The derivatives of a function with values in a hyperplane. -/
private theorem apply_fderiv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : P → V} (L : V →L[ℝ] ℝ) (hf : DifferentiableAt ℝ f p) {c : ℝ}
    (h : ∀ᶠ q in 𝓝 p, L (f q) = c) (v : P) : L (fderiv ℝ f p v) = 0 :=
  DFunLike.congr_fun ((L.hasFDerivAt.comp p hf.hasFDerivAt).unique
    ((hasFDerivAt_const c p).congr_of_eventuallyEq h)) v

/-- **Gauge transformations of families of connections** change the connection on the parameters
by the gauge transformation of their values at the point. -/
theorem isGaugeAt (θ : F.PointConnection 𝒟 x) (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hB0 : ∀ p ∈ U, F.IsConnection (B p)) (hu : F.IsSmoothFamily U u)
    (hu0 : ∀ p ∈ U, u p ∈ F.gaugeGroup) (h𝒟 : MapsTo B U 𝒟) (h𝒟' : MapsTo B' U 𝒟)
    (h : ∀ p ∈ U, B' p = F.gaugeTransform (u p) (B p)) (hp : p ∈ U) :
    IsGaugeAt (fun p => u p x) (parameterForm θ.form B) (parameterForm θ.form B') p := by
  have hB' : F.forms.IsSmoothFamily U B' := (isSmoothFamily_gaugeTransform hU hu hu0 hB).congr
    fun p hp x => congrFun (h p hp) x
  have hd {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hB : F.forms.IsSmoothFamily U B)
      (h𝒟 : MapsTo B U 𝒟) : DifferentiableAt ℝ (parameterForm θ.form B) p :=
    ((θ.contDiffOn hU hB h𝒟).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  refine ⟨ne_zero_of_mem_gaugeGroup (hu0 p hp) x, ((hu.contDiffOn x).contDiffAt
    (hU.mem_nhds hp)).of_le ENat.LEInfty.out, hd hB h𝒟, hd hB' h𝒟', ?_⟩
  filter_upwards [hU.mem_nhds hp] with q hq w
  have h0 (y : M) := ne_zero_of_mem_gaugeGroup (hu0 q hq) y
  let ξ (y : M) : ℍ[ℝ] := (u q y)⁻¹ * fderiv ℝ (fun p => u p y) q w
  have hξ : F.IsSmooth ξ := isSmooth_mul (inv_mem_gaugeGroup (hu0 q hq)).1
    ((hu.fderiv hU w).isSmooth hq)
  have h1 : variation B' q w = conjForm (u q) (variation B q w) + F.covForm (B' q) ξ := by
    funext y
    have h2 : (fun p => B' p y) =ᶠ[𝓝 q] fun p => F.gaugeTransform (u p) (B p) y :=
      Filter.eventually_of_mem (hU.mem_nhds hq) fun p hp => congrFun (h p hp) y
    rw [variation_apply, h2.fderiv_eq, fderiv_gaugeTransform hU hu hu0 hB hq, ← h q hq]
    rfl
  have h2 (y : M) : (ξ y).re = 0 := by
    have h3 := (((hu.contDiffOn y).contDiffAt (hU.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) q).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hq) fun p hp => by simp [(hu0 p hp).2 y]))
    have h4 := DFunLike.congr_fun h3 w
    simp only [ξ, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, (hu0 q hq).2 y]
    simp [Quaternion.inner_def, Quaternion.re_mul] at h4 ⊢
    linarith
  have h3 : parameterForm θ.form B' q w =
      (u q x)⁻¹ * parameterForm θ.form B q w * u q x + ξ x := by
    show θ.form (B' q) (variation B' q w) = _
    rw [h1, map_add, θ.form_covForm (h𝒟' hq) (h q hq ▸ (hB0 q hq).gaugeTransform (hu0 q hq)) hξ h2,
      h q hq, θ.form_gaugeTransform (h𝒟 hq) (hB0 q hq) (hu0 q hq) ?_]
    · rfl
    · refine ⟨(hB.fderiv hU w).isSmooth hq, fun y i => ?_⟩
      exact apply_fderiv_eq_zero (PropertyP.realPart ∘L PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i)
        (((hB.contDiffOn y).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
          (Filter.eventually_of_mem (hU.mem_nhds hq) fun p hp => (hB0 p hp).2 y i) w
  rw [h3]
  simp only [ξ, mul_add, mul_assoc, mul_inv_cancel_left₀ (h0 x)]
  exact add_comm _ _

end FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection
