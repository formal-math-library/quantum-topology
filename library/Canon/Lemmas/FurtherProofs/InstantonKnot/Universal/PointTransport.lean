/-
Connections at a point are carried to other points by parallel transport.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointTransgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SegmentTransport

/-!
# Connections at different points

Parallel transport from a point `x` to a near point `y` depends on the connection, so it carries
connections at `x` over the space of connections to connections at `y`.  In a gauge this is a gauge
transformation, and the four-form of the curvature does not change.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.exists_transport`: smooth families
  of connections at near points come from smooth families at one point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.exists_fourForm_eq`: all points of
  a component have connections with the same four-form.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.exists_near`: connections at a
  point extend to the points near it.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem contDiffAt_inv_of_ne {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ContDiffAt ℝ ∞ (Inv.inv : ℍ[ℝ] → ℍ[ℝ]) q := by
  simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 q hq)

private theorem contDiffAt_inv_conj {q : ℍ[ℝ] × ℍ[ℝ]} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℍ[ℝ] × ℍ[ℝ] => q.1⁻¹ * q.2 * q.1) q :=
  ContDiffAt.mul (𝔸 := ℍ[ℝ]) (ContDiffAt.mul (𝔸 := ℍ[ℝ])
    ((contDiffAt_inv_of_ne hq).comp q contDiffAt_fst) contDiffAt_snd) contDiffAt_fst

private theorem contDiffAt_conj_add {q : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] => q.1 * q.2.1 * q.1⁻¹ + q.2.2) q :=
  (ContDiffAt.mul (𝔸 := ℍ[ℝ]) (ContDiffAt.mul (𝔸 := ℍ[ℝ]) contDiffAt_fst contDiffAt_snd.fst)
    ((contDiffAt_inv_of_ne hq).comp q contDiffAt_fst)).add contDiffAt_snd.snd

/-- The curvature in another frame of the quaternions. -/
theorem localCurvature_comp_mul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {θ : P → P →L[ℝ] ℍ[ℝ]} {p : P} (τ : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hτ : ∀ q r, τ (q * r) = τ q * τ r)
    (hθ : DifferentiableAt ℝ θ p) (s t : P) :
    localCurvature (fun q => τ ∘L θ q) univ p s t = τ (localCurvature θ univ p s t) := by
  have h (s t : P) : fderiv ℝ (fun q => τ ∘L θ q) p s t = τ (fderiv ℝ θ p s t) :=
    congrArg (fun L : P →L[ℝ] P →L[ℝ] ℍ[ℝ] => L s t)
      (((ContinuousLinearMap.compL ℝ P ℍ[ℝ] ℍ[ℝ] τ).hasFDerivAt.comp p hθ.hasFDerivAt).fderiv)
  simp only [localCurvature, fderivWithin_univ, h, ContinuousLinearMap.comp_apply, ← hτ, ← map_sub,
    ← map_add]

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}

/-- Parallel transport of connections from the point `x` to the point `y`, read in the gauge `k`. -/
private structure Transport (F : QuaternionBundle T) (k : T.Index) (x y : M) where
  support : Set M
  isCompact_support : IsCompact support
  hol : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → ℍ[ℝ]
  rate : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ]
  hol_ne_zero : ∀ A, hol A ≠ 0
  contDiffOn_hol {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : IsOpen U →
      F.forms.IsSmoothFamily U B → ContDiffOn ℝ ∞ (fun p => hol (B p)) U
  contDiffOn_rate {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : IsOpen U →
      F.forms.IsSmoothFamily U B → ∀ v,
        ContDiffOn ℝ ∞ (fun p => rate (B p) (variation B p v)) U
  fderiv_hol {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : IsOpen U →
      F.forms.IsSmoothFamily U B → ∀ p ∈ U, ∀ v, fderiv ℝ (fun q => hol (B q)) p v =
        -(rate (B p) (variation B p v) * hol (B p))
  hol_gaugeTransform {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} : F.IsConnection A →
    u ∈ F.gaugeGroup → hol (F.gaugeTransform u A) =
      (F.turn k y (u y))⁻¹ * hol A * F.turn k x (u x)
  rate_gaugeTransform {A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} : F.IsConnection A →
    F.IsConnection b → u ∈ F.gaugeGroup → rate (F.gaugeTransform u A) (conjForm u b) =
      (F.turn k y (u y))⁻¹ * rate A b * F.turn k y (u y)
  rate_covForm {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ξ : M → ℍ[ℝ]} : F.IsConnection A →
    F.IsSmooth ξ → (∀ x, (ξ x).re = 0) → rate A (F.covForm A ξ) =
      F.turn k y (ξ y) - hol A * F.turn k x (ξ x) * (hol A)⁻¹
  hol_congr {A A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : EqOn A A' support → hol A = hol A'
  rate_congr {A A' b b' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : EqOn A A' support →
    EqOn b b' support → rate A b = rate A' b'

/-- Transport to the centre of a neighbourhood. -/
private def SegmentTransport.toTransport {x₀ : M} (S : F.SegmentTransport x₀) {x : M}
    (hx : x ∈ S.source) : F.Transport S.index x x₀ where
  support := S.support
  isCompact_support := S.isCompact_support
  hol := S.hol x
  rate := S.rate x
  hol_ne_zero := S.hol_ne_zero x
  contDiffOn_hol hU hB := ((S.contMDiffOn_hol hU hB).comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun _ hp => ⟨hp, hx⟩).contDiffOn
  contDiffOn_rate hU hB v := ((S.contMDiffOn_rate hU hB v).comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun _ hp => ⟨hp, hx⟩).contDiffOn
  fderiv_hol hU hB p hp v := S.fderiv_hol hU hB p hp x hx v
  hol_gaugeTransform hA hu := S.hol_gaugeTransform hA hu x hx
  rate_gaugeTransform hA hb hu := S.rate_gaugeTransform hA hb hu x hx
  rate_covForm hA hξ hξ' := S.rate_covForm hA hξ hξ' x hx
  hol_congr h := S.hol_congr h x hx
  rate_congr h h' := S.rate_congr h h' x hx

namespace Transport

variable {k : T.Index} {x y : M}

private theorem contDiffOn_inv_hol (S : F.Transport k x y) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) :
    ContDiffOn ℝ ∞ (fun p => (S.hol (B p))⁻¹) U := fun p hp =>
  (contDiffAt_inv_of_ne (S.hol_ne_zero (B p))).comp_contDiffWithinAt p
    (S.contDiffOn_hol hU hB p hp)

private theorem fderiv_inv_hol (S : F.Transport k x y) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    {p : P} (hp : p ∈ U) (v : P) : fderiv ℝ (fun q => (S.hol (B q))⁻¹) p v =
      (S.hol (B p))⁻¹ * S.rate (B p) (variation B p v) := by
  have h1 := ((S.contDiffOn_hol hU hB).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h2 := (hasFDerivAt_inv' (𝕜 := ℝ) (S.hol_ne_zero (B p))).comp p h1.hasFDerivAt
  refine (congrArg (· v) h2.fderiv).trans ?_
  have h3 := S.fderiv_hol hU hB p hp v
  have h4 := S.hol_ne_zero (B p)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply, h3]
  rw [mul_neg, neg_mul, neg_neg, mul_assoc, mul_assoc, mul_inv_cancel₀ h4, mul_one]

/-- The transport back. -/
private def symm (S : F.Transport k x y) : F.Transport k y x where
  support := S.support
  isCompact_support := S.isCompact_support
  hol A := (S.hol A)⁻¹
  rate A := -(LinearMap.mulRight ℝ (S.hol A) ∘ₗ LinearMap.mulLeft ℝ (S.hol A)⁻¹ ∘ₗ S.rate A)
  hol_ne_zero A := inv_ne_zero (S.hol_ne_zero A)
  contDiffOn_hol hU hB := S.contDiffOn_inv_hol hU hB
  contDiffOn_rate hU hB v := (ContDiffOn.mul (𝔸 := ℍ[ℝ]) (ContDiffOn.mul (𝔸 := ℍ[ℝ])
    (S.contDiffOn_inv_hol hU hB) (S.contDiffOn_rate hU hB v)) (S.contDiffOn_hol hU hB)).neg
  fderiv_hol hU hB p hp v := by
    rw [S.fderiv_inv_hol hU hB hp]
    simp [mul_assoc, S.hol_ne_zero]
  hol_gaugeTransform hA hu := by
    simp only [S.hol_gaugeTransform hA hu, mul_inv_rev, inv_inv, mul_assoc]
  rate_gaugeTransform hA hb hu := by
    simp [S.hol_gaugeTransform hA hu, S.rate_gaugeTransform hA hb hu, mul_assoc,
      ne_zero_of_mem_gaugeGroup hu]
  rate_covForm hA hξ hξ' := by
    simp [S.rate_covForm hA hξ hξ', mul_sub, sub_mul, mul_assoc, S.hol_ne_zero]
  hol_congr h := congrArg _ (S.hol_congr h)
  rate_congr h h' := by simp [S.hol_congr h, S.rate_congr h h']

/-- The fibre at `x` is carried to the fibre at `y`. -/
private def map (S : F.Transport k x y) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  (F.turn k y).symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulRight ℝ (S.hol A)⁻¹ ∘ₗ
    LinearMap.mulLeft ℝ (S.hol A) ∘ₗ (F.turn k x).toLinearEquiv.toLinearMap

private theorem turn_map (S : F.Transport k x y) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (q : ℍ[ℝ]) :
    F.turn k y (S.map A q) = S.hol A * F.turn k x q * (S.hol A)⁻¹ :=
  (F.turn k y).apply_symm_apply _

private theorem map_gaugeTransform (S : F.Transport k x y) {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {u : M → ℍ[ℝ]} (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) (q : ℍ[ℝ]) :
    S.map (F.gaugeTransform u A) ((u x)⁻¹ * q * u x) = (u y)⁻¹ * S.map A q * u y := by
  have h1 : F.turn k x (u x) ≠ 0 := by simp [ne_zero_of_mem_gaugeGroup hu]
  apply (F.turn k y).injective
  simp [turn_map, F.turn_mul, F.turn_inv, S.hol_gaugeTransform hA hu, mul_assoc, h1]

private theorem inner_map (S : F.Transport k x y) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (q r : ℍ[ℝ]) : ⟪S.map A q, S.map A r⟫ = ⟪q, r⟫ := by
  have h1 := inner_conj (inv_ne_zero (S.hol_ne_zero A)) (F.turn k x q) (F.turn k x r)
  rw [inv_inv, ← turn_map, ← turn_map] at h1
  simpa only [LinearIsometryEquiv.inner_map_map] using h1

/-- The form of the carried connection. -/
private def carryForm (S : F.Transport k x y)
    (form : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ])
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] :=
  S.map A ∘ₗ form A + (F.turn k y).symm.toLinearEquiv.toLinearMap ∘ₗ S.rate A

section

variable {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} (S : F.Transport k x y)
  (θ : F.PointConnection 𝒟 x) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

private theorem contDiffOn_carryForm (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (h𝒟 : MapsTo B U 𝒟) : ContDiffOn ℝ ∞ (parameterForm (S.carryForm θ.form) B) U :=
  contDiffOn_clm_apply.2 fun v p hp => by
    have h1 : ContDiffOn ℝ ∞ (fun p => F.turn k x (parameterForm θ.form B p v)) U :=
      (F.turn k x).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        ((θ.contDiffOn hU hB h𝒟).clm_apply contDiffOn_const)
    have h2 := (contDiffAt_conj_add (q := (S.hol (B p), _, _)) (S.hol_ne_zero (B p)))
      |>.comp_contDiffWithinAt p ((S.contDiffOn_hol hU hB p hp).prodMk
        ((h1 p hp).prodMk (S.contDiffOn_rate hU hB v p hp)))
    exact ((F.turn k y).symm.toContinuousLinearEquiv.contDiff.comp_contDiffWithinAt h2).congr
      (fun q _ => (map_add (F.turn k y).symm _ _).symm) (map_add (F.turn k y).symm _ _).symm

private theorem localCurvature_carryForm (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (h𝒟 : MapsTo B U 𝒟) {p : P} (hp : p ∈ U) (s t : P) :
    localCurvature (parameterForm (S.carryForm θ.form) B) univ p s t =
      S.map (B p) (localCurvature (parameterForm θ.form B) univ p s t) := by
  have h1 := ((θ.contDiffOn hU hB h𝒟).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h2 := ((S.contDiffOn_carryForm θ hU hB h𝒟).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)
  let τ (z : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (F.turn k z).toContinuousLinearEquiv.toContinuousLinearMap
  have hτ (z : M) (q r : ℍ[ℝ]) : τ z (q * r) = τ z q * τ z r := F.turn_mul k z q r
  have h3 : IsGaugeAt (fun q => (S.hol (B q))⁻¹) (fun q => τ x ∘L parameterForm θ.form B q)
      (fun q => τ y ∘L parameterForm (S.carryForm θ.form) B q) p :=
    { ne_zero := inv_ne_zero (S.hol_ne_zero _)
      contDiffAt := ((S.contDiffOn_inv_hol hU hB).contDiffAt (hU.mem_nhds hp)).of_le
        ENat.LEInfty.out
      differentiableAt_left := (ContinuousLinearMap.compL ℝ P ℍ[ℝ] ℍ[ℝ] (τ x)).differentiableAt.comp
        p h1
      differentiableAt_right :=
        (ContinuousLinearMap.compL ℝ P ℍ[ℝ] ℍ[ℝ] (τ y)).differentiableAt.comp p h2
      eventually := by
        filter_upwards [hU.mem_nhds hp] with q hq w
        rw [S.fderiv_inv_hol hU hB hq]
        have h4 : τ y (parameterForm (S.carryForm θ.form) B q w) =
            S.hol (B q) * τ x (parameterForm θ.form B q w) * (S.hol (B q))⁻¹ +
              S.rate (B q) (variation B q w) :=
          (map_add (τ y) _ _).trans (congrArg₂ (· + ·) (S.turn_map _ _)
            ((F.turn k y).apply_symm_apply _))
        simp [h4, mul_add, mul_assoc, S.hol_ne_zero, add_comm] }
  have h4 := h3.localCurvature_eq s t
  rw [localCurvature_comp_mul (τ y) (hτ y) h2, localCurvature_comp_mul (τ x) (hτ x) h1, inv_inv]
    at h4
  exact (F.turn k y).injective (h4.trans (S.turn_map _ _).symm)

end

/-- Connections at `x` are carried to `y`. -/
private def carry {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} (S : F.Transport k x y)
    (θ : F.PointConnection 𝒟 x) : F.PointConnection 𝒟 y where
  form := S.carryForm θ.form
  curvature A := (S.map A).compAlternatingMap (θ.curvature A)
  support := θ.support ∪ S.support
  contDiffOn hU hB h𝒟 := S.contDiffOn_carryForm θ hU hB h𝒟
  curvature_eq hU hB h𝒟 p hp v := (congrArg (S.map _) (θ.curvature_eq hU hB h𝒟 p hp v)).trans
    (S.localCurvature_carryForm θ hU hB h𝒟 hp _ _).symm
  form_gaugeTransform h𝒟 hA hu hb := by
    apply (F.turn k y).injective
    simp [carryForm, θ.form_gaugeTransform h𝒟 hA hu hb, S.map_gaugeTransform hA hu,
      S.rate_gaugeTransform hA hb hu, F.turn_mul, F.turn_inv, mul_add, add_mul]
  curvature_gaugeTransform h𝒟 hA hu hb :=
    (congrArg (S.map _) (θ.curvature_gaugeTransform h𝒟 hA hu hb)).trans
      (S.map_gaugeTransform hA hu _)
  form_covForm h𝒟 hA hξ hξ' := by
    apply (F.turn k y).injective
    simp [carryForm, θ.form_covForm h𝒟 hA hξ hξ', S.rate_covForm hA hξ hξ', turn_map]
  curvature_eq_zero h𝒟 hA hξ hξ' hb :=
    (congrArg (S.map _) (θ.curvature_eq_zero h𝒟 hA hξ hξ' hb)).trans (map_zero _)
  form_congr h h' := by
    have h1 := S.hol_congr (h.mono subset_union_right)
    have h2 := S.rate_congr (h.mono subset_union_right) (h'.mono subset_union_right)
    have h3 := θ.form_congr (h.mono subset_union_left) (h'.mono subset_union_left)
    simp [carryForm, map, h1, h2, h3]
  curvature_congr h h' := by
    have h1 := S.hol_congr (h.mono subset_union_right)
    have h3 := θ.curvature_congr (h.mono subset_union_left) fun i => (h' i).mono subset_union_left
    simp [map, h1, h3]

private theorem fourForm_carry {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} (S : F.Transport k x y)
    (θ : F.PointConnection 𝒟 x) : (S.carry θ).fourForm = θ.fourForm := by
  funext A
  ext b
  simp only [PointConnection.fourForm_apply]
  simp [carry, inner_map]

end Transport

namespace PointConnection

variable {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}

/-- **Transport to a near point.**  Connections at the points `x` near `x₀` which depend smoothly on
`x` are carried to `x₀`, with the same four-forms. -/
theorem exists_transport {x₀ : M} (S : F.SegmentTransport x₀) (θ : ∀ x, F.PointConnection 𝒟 x)
    (hθ : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
      {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}, IsOpen U → F.forms.IsSmoothFamily U B →
        MapsTo B U 𝒟 → ∀ v, F.IsSmoothFamily U fun p x => (θ x).form (B p) (variation B p v)) :
    ∃ θ' : M → F.PointConnection 𝒟 x₀, IsSmoothOn I (interior S.source) θ' ∧
      ∀ x ∈ S.source, (θ' x).fourForm = (θ x).fourForm := by
  classical
  let θ' (x : M) : F.PointConnection 𝒟 x₀ :=
    if hx : x ∈ S.source then (S.toTransport hx).carry (θ x) else θ x₀
  have h1 (x) (hx : x ∈ S.source) : θ' x = (S.toTransport hx).carry (θ x) := dif_pos hx
  refine ⟨θ', fun {P _ _ _ U B} hU hB h𝒟 z hz => ?_, fun x hx => ?_⟩
  · have hz' : U ×ˢ S.source ∈ 𝓝 z := Filter.mem_of_superset
      ((hU.prod isOpen_interior).mem_nhds hz) (prod_mono_right interior_subset)
    refine (contMDiffAt_clm_of_apply fun v => ?_).contMDiffWithinAt
    have h2 := (S.contMDiffOn_hol hU hB).contMDiffAt hz'
    have h3 := (S.contMDiffOn_rate hU hB v).contMDiffAt hz'
    have h4 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun z : P × M => F.turn S.index z.2 ((θ z.2).form (B z.1) (variation B z.1 v))) z :=
      (hθ hU hB h𝒟 v S.index).contMDiffAt (Filter.mem_of_superset hz'
        (prod_mono_right S.source_subset))
    have h5 := (contDiffAt_conj_add (q := (S.hol z.2 (B z.1), _, _))
      (S.hol_ne_zero z.2 (B z.1))).contMDiffAt.comp z (h2.prodMk_space (h4.prodMk_space h3))
    have h6 := (F.turn S.index x₀).symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp
      z h5
    refine h6.congr_of_eventuallyEq ?_
    filter_upwards [hz'] with w hw
    refine (congrArg (fun ϑ : F.PointConnection 𝒟 x₀ => ϑ.form (B w.1) (variation B w.1 v))
      (h1 w.2 hw.2)).trans ?_
    exact (map_add (F.turn S.index x₀).symm _ _).symm
  · rw [h1 x hx, Transport.fourForm_carry]

/-- **Connections at all points of a component** with the same four-form. -/
theorem exists_fourForm_eq [I.Boundaryless] [T2Space M] {x x' : M} (θ : F.PointConnection 𝒟 x)
    (hx : x' ∈ connectedComponent x) (hθ : ∃ K, IsCompact K ∧ θ.support ⊆ K) :
    ∃ θ' : F.PointConnection 𝒟 x',
      θ'.fourForm = θ.fourForm ∧ ∃ K, IsCompact K ∧ θ'.support ⊆ K := by
  let Z : Set M := {y | ∃ θ' : F.PointConnection 𝒟 y,
    θ'.fourForm = θ.fourForm ∧ ∃ K, IsCompact K ∧ θ'.support ⊆ K}
  have hZ {k : T.Index} {y z : M} (S : F.Transport k y z) : y ∈ Z → z ∈ Z :=
    fun ⟨θ', h1, K, hK, h2⟩ => ⟨S.carry θ', (S.fourForm_carry θ').trans h1, K ∪ S.support,
      hK.union S.isCompact_support, union_subset_union_left _ h2⟩
  have hZ' : IsClopen Z := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_),
      isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    · obtain ⟨S⟩ := F.nonempty_segmentTransport y
      filter_upwards [S.source_mem] with z hz h
      exact hy (hZ (S.toTransport hz) h)
    · obtain ⟨S⟩ := F.nonempty_segmentTransport y
      filter_upwards [S.source_mem] with z hz
      exact hZ (S.toTransport hz).symm hy
  exact hZ'.connectedComponent_subset ⟨θ, rfl, hθ⟩ hx

end PointConnection

/-- **A connection at a point extends to the points near it.** -/
theorem ConnectionField.exists_near {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {x₀ : M}
    (S : F.SegmentTransport x₀) (θ₀ : F.PointConnection 𝒟 x₀) (h𝒟 : ∀ A ∈ 𝒟, F.IsConnection A) :
    ∃ θ : F.ConnectionField 𝒟 (interior S.source),
      ∀ x ∈ interior S.source, (θ.toFun x).support = θ₀.support ∪ S.support := by
  classical
  let θ (x : M) : F.PointConnection {A | A ∈ 𝒟 ∧ x ∈ interior S.source} x :=
    if hx : x ∈ S.source then ((S.toTransport hx).symm.carry θ₀).mono fun _ hA => hA.1
    else .average (ι := Empty) (fun _ => 0) (fun i => i.elim) fun ⟨_, hA⟩ =>
      (hx (interior_subset hA.2)).elim
  have h1 (x) (hx : x ∈ S.source) :
      θ x = ((S.toTransport hx).symm.carry θ₀).mono fun _ hA => hA.1 := dif_pos hx
  have h2 (A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x) (hx : x ∈ S.source) :
      F.turn S.index x ((θ x).form A b) =
        (S.hol x A)⁻¹ * (F.turn S.index x₀ (θ₀.form A b) - S.rate x A b) * S.hol x A := by
    rw [h1 x hx]
    refine (map_add (F.turn S.index x) _ _).trans ((congrArg₂ (· + ·)
      ((S.toTransport hx).symm.turn_map _ _) ((F.turn S.index x).apply_symm_apply _)).trans ?_)
    simp [Transport.symm, SegmentTransport.toTransport, mul_add, add_mul, sub_eq_add_neg, mul_assoc]
  have h3 {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
      {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
      {f : P → ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f U) (p : P) (hp : p ∈ U) (x : M)
      (hx : x ∈ interior S.source) (v : P) : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun z : P × M => (S.hol z.2 (B z.1))⁻¹ *
          (f z.1 - S.rate z.2 (B z.1) (variation B z.1 v)) * S.hol z.2 (B z.1)) (p, x) := by
    have hz : U ×ˢ S.source ∈ 𝓝 (p, x) := Filter.mem_of_superset
      ((hU.prod isOpen_interior).mem_nhds ⟨hp, hx⟩) (prod_mono_right interior_subset)
    have h4 := (S.contMDiffOn_hol hU hB).contMDiffAt hz
    have h5 := (S.contMDiffOn_rate hU hB v).contMDiffAt hz
    have h6 := (hf.contDiffAt (hU.mem_nhds hp)).contMDiffAt.comp (p, x)
      (contMDiffAt_fst (J := I))
    exact (contDiffAt_inv_conj (q := (S.hol x (B p), _)) (S.hol_ne_zero x (B p))).contMDiffAt.comp
      (p, x) (h4.prodMk_space (h6.sub h5))
  refine ⟨⟨θ, h𝒟 _, fun {A b x} hA hb hx => ?_, fun {P _ _ _ U B} hU hB hB' p hp x hx v => ?_⟩,
    fun x hx => ?_⟩
  · have hB : F.forms.IsSmoothFamily univ fun (r : ℝ) y => A y + r • b y :=
      (h𝒟 A hA).1.isSmoothFamily.add fun k => (contMDiff_fst.contMDiffOn.smul
        (hb.1.isSmoothFamily k)).congr fun z _ => map_smul _ _ _
    have hb' : variation (fun (r : ℝ) y => A y + r • b y) 0 1 = b := funext fun y => by
      have h4 := (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (b y)).const_add (A y)).fderiv
      exact (congrArg (fun L : ℝ →L[ℝ] _ => L 1) h4).trans (one_smul ℝ (b y))
    have h4 := (h3 isOpen_univ hB (contDiffOn_const (c := F.turn S.index x₀ (θ₀.form A b))) 0
      trivial x hx 1).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    refine (MetricBundle.isSmoothAt_iff (S.source_subset (interior_subset hx))).2
      (h4.congr_of_eventuallyEq ?_)
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    refine (h2 A b y hy).trans ?_
    simp [hb']
  · have h4 : ContDiffOn ℝ ∞ (fun p => F.turn S.index x₀ (parameterForm θ₀.form B p v)) U :=
      (F.turn S.index x₀).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        ((θ₀.contDiffOn hU hB hB').clm_apply contDiffOn_const)
    refine (MetricBundle.isSmoothFamilyAt_iff (S.source_subset (interior_subset hx))).2
      ((h3 hU hB h4 p hp x hx v).congr_of_eventuallyEq ?_)
    filter_upwards [continuousAt_snd.eventually (mem_interior_iff_mem_nhds.1 hx)] with z hz
    exact h2 _ _ z.2 hz
  · exact congrArg PointConnection.support (h1 x (interior_subset hx))

end QuaternionBundle

end FurtherProofs.InstantonKnot
