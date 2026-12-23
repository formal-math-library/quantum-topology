/-
The integral identity of a local propagator kernel of any flat connection.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.LocalIntegral

/-!
# The integral identity of a local kernel up to harmonic sections

The correction of the cut-off parametrix solves `d + δ` with the remainder as right-hand side only
up to harmonic sections, if the connection has cohomology.  Harmonic sections are orthogonal to the
image of `d + δ`, so the pairing of the difference with `Δ φ` still has the integral `d* φ`.

## Main results

* `FurtherNotions.Propagator.volumeIntegral_correctionSection_of_harmonic`: the integral of the
  correction.
* `FurtherNotions.Propagator.isIntegralOverConfigurations_of_harmonic`: the identity.
-/

open MulOpposite Module Set Filter MeasureTheory Manifold FormCoeff Gauge Gauge.AxelrodSinger
open Gauge.AxelrodSinger.Parametrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.Propagator

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {c x₁ : M}

/-- **Harmonic sections do not pair with the image of `d + δ`**: if `(d + δ) p` and `r` differ by a
harmonic section, then `p` pairs with `(d + δ)² q` as `r` does with `(d + δ) q`. -/
theorem volumeIntegral_flatInner_of_harmonic {d : ℕ} {K : FlatFrames d M}
    {p r : (flatCharts g o K).sections}
    (h : flatOperator g o K (flatOperator g o K p - r) = 0) (q : (flatCharts g o K).sections) :
    volumeIntegral g o
        (flatInner g o (flatTuple p) (flatTuple (flatOperator g o K (flatOperator g o K q)))) =
      volumeIntegral g o (flatInner g o (flatTuple r) (flatTuple (flatOperator g o K q))) := by
  let _ := (flatCharts g o K).normedAddCommGroup volume
  let _ := (flatCharts g o K).innerProductSpace volume
  have hsym := (isDirac_flatOperator g o K).isSymmetric
  rw [← volumeIntegral_flatInner_flatOperator, volumeIntegral_flatInner, volumeIntegral_flatInner]
  have h0 : ⟪flatOperator g o K p - r, flatOperator g o K q⟫ = 0 :=
    (hsym _ q).symm.trans (by rw [h]; exact inner_zero_left _)
  exact sub_eq_zero.1 ((inner_sub_left _ _ _).symm.trans h0)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {F : AdjointFrames Θ B}
  {K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {P₀ : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {V₀ : Set (EuclideanSpace ℝ (Fin 3))}
  {u r : EuclideanSpace ℝ (Fin 3) → Fin (finrank ℝ E) → Finset (Fin 3) →
    (flatCharts g o F.flatFrames).sections}

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The combination of sections with the remainders as components. -/
theorem flatTuple_correctionSection_eq_sum {x : M}
    (hr : ∀ a S, flatTuple (r (extChartAt (𝓡 3) c x) a S) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
        (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1) else 0)
    (ξ : E) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    flatTuple (correctionSection F c r x ξ v) =
      ∑ a, ∑ S, (B ξ (F.basis a) *
          vecProd (fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j)) S) •
        chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
          (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
            cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1)
          else 0 := by
  simp only [correctionSection, ← hr, flatTuple_finsetSum]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- The reading of that combination is the remainder at the products. -/
theorem tupleReading_correctionSection {x : M}
    (hr : ∀ a S, flatTuple (r (extChartAt (𝓡 3) c x) a S) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
        (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1) else 0)
    (ξ : E) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3)) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) (hz₁ : (extChartAt (𝓡 3) c).symm z ∈ F.dom x₁)
    (i : Fin (finrank ℝ E)) :
    tupleReading g o F.flatFrames x₁ c (flatTuple (correctionSection F c r x ξ v)) i z =
      F.coordinate i ξ • (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
        cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
          (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j)) := by
  set vp := vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j) with hvp
  have hdecomp : ∑ S, vp S • (EuclideanSpace.single S (1 : ℝ)) = vp := PiLp.ext fun S => by
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  rw [flatTuple_correctionSection_eq_sum hr, tupleReading_sum_smul]
  simp only [tupleReading_chartTuple (Fr := F.flatFrames) (x₁ := x₁) _ hz hz₁, smul_ite, smul_zero]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  conv_rhs => rw [← hdecomp, map_sum]
  simp only [if_true, map_smul, Finset.smul_sum, smul_smul, F.apply_eq_coordinate, ← hvp]
  exact Finset.sum_congr rfl fun S _ => congrArg (· • _) (by ring)

/-- The pairing of that combination with a section is the pairing with the remainder. -/
theorem volumeIntegral_flatInner_correctionSection (hχc : HasCompactSupport χ)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    {x : M}
    (hr : ∀ a S, flatTuple (r (extChartAt (𝓡 3) c x) a S) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
        (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1) else 0)
    (ξ : E) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (p : (flatCharts g o F.flatFrames).sections)
    (hint : ∀ i, Integrable fun z => hodgeDensity g o c z *
      ⟪tupleReading g o F.flatFrames x₁ c (flatTuple p) i z,
        cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
          (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))⟫) :
    volumeIntegral g o (flatInner g o (flatTuple (correctionSection F c r x ξ v)) (flatTuple p)) =
      ∑ i, F.coordinate i ξ * ((hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ *
        ∫ z, hodgeDensity g o c z * ⟪tupleReading g o F.flatFrames x₁ c (flatTuple p) i z,
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
            (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))⟫) := by
  rw [volumeIntegral_flatInner_eq_integral _ p (C := tsupport χ) hχc
    (f := fun i z => F.coordinate i ξ • (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
      cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
        (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))) hχT ?_
    (fun z hz i => tupleReading_correctionSection hr ξ v (hχT hz).1 (hχT hz).2 i)
    fun z hz i => by simp [cutRemainder_eq_zero hz]]
  · simp only [real_inner_smul_left, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [real_inner_comm]
      ring
    · intro i _
      refine (((hint i).const_mul (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹).const_mul
        (F.coordinate i ξ)).congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [real_inner_comm]
      ring
  · intro y hy
    rw [flatTuple_correctionSection_eq_sum hr]
    refine sum_smul_apply_eq_zero _ _ fun a S => chartTuple_eq_zero fun hys => funext fun i => ?_
    have hz : extChartAt (𝓡 3) c y ∉ tsupport χ :=
      fun h => hy ⟨_, h, (extChartAt (𝓡 3) c).left_inv hys⟩
    rw [cutRemainder_eq_zero hz]
    simp

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- If the sections solve `d + δ` up to harmonic sections, so do their combinations. -/
theorem flatOperator_correctionSection_sub {x : M}
    (hu : ∀ a S, flatOperator g o F.flatFrames (flatOperator g o F.flatFrames
      (u (extChartAt (𝓡 3) c x) a S) - r (extChartAt (𝓡 3) c x) a S) = 0)
    (ξ : E) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    flatOperator g o F.flatFrames (flatOperator g o F.flatFrames (correctionSection F c u x ξ v) -
      correctionSection F c r x ξ v) = 0 := by
  simp only [correctionSection, map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub, hu,
    smul_zero, Finset.sum_const_zero]

omit [T2Space M] [CompactSpace M] in
/-- The twisted Laplacian in terms of the two twisted operators. -/
theorem eq_of_isTwistedLaplacian [T2Space G] [CompactSpace G] {k : ℕ}
    {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} (hφ : IsAdjointForm Θ φ)
    (hΔ : IsTwistedLaplacian Θ g o φ ψ) :
    ψ = twistedDeriv Θ (twistedCodiff g o Θ φ) + twistedCodiff g o Θ (twistedDeriv Θ φ) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := hΔ
  obtain rfl := eq_twistedCodiff g o hφ ha
  obtain rfl := eq_twistedDeriv hφ hb
  rw [eq_twistedDeriv (isAdjointForm_twistedCodiff g o hφ) hc,
    eq_twistedCodiff g o (isAdjointForm_twistedDeriv hφ) hd]

omit [CompactSpace M] in
/-- `(d + δ)²` of the tuple of a form is the tuple of its twisted Laplacian. -/
theorem flatOperator_flatOperator_toTuple [T2Space G] [CompactSpace G] (F : AdjointFrames Θ B)
    {k : ℕ} {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hφ : IsAdjointForm Θ φ) (hψ : IsAdjointForm Θ ψ) (hΔ : IsTwistedLaplacian Θ g o φ ψ) :
    flatOperator g o F.flatFrames (flatOperator g o F.flatFrames
        (flatSection g o (F.toTuple φ) (F.isSmoothTuple_toTuple g o hφ))) =
      flatSection g o (F.toTuple ψ) (F.isSmoothTuple_toTuple g o hψ) := by
  rw [flatOperator_flatOperator]
  refine flatTuple_injective ?_
  show F.flatFrames.twistOp totalD (F.flatFrames.twistOp (totalCodiff g o) (F.toTuple φ)) +
      F.flatFrames.twistOp (totalCodiff g o) (F.flatFrames.twistOp totalD (F.toTuple φ)) =
    F.toTuple ψ
  rw [F.twistOp_totalCodiff_toTuple g o hφ, F.twistOp_totalD_toTuple hφ,
    F.twistOp_totalD_toTuple (isAdjointForm_twistedCodiff g o hφ),
    F.twistOp_totalCodiff_toTuple g o (isAdjointForm_twistedDeriv hφ), ← AdjointFrames.toTuple_add,
    eq_of_isTwistedLaplacian hφ hΔ]

omit [CompactSpace M] in
/-- The lower part of `d + δ` of the tuple of a form is its twisted codifferential. -/
theorem flatOperator_toTuple_apply [T2Space G] [CompactSpace G] (F : AdjointFrames Θ B)
    {k : ℕ} {φ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hφ : IsAdjointForm Θ φ)
    (hη : IsTwistedCodiff Θ g o φ η) (x : M) (a : Fin (finrank ℝ E)) :
    flatTuple (flatOperator g o F.flatFrames
      (flatSection g o (F.toTuple φ) (F.isSmoothTuple_toTuple g o hφ))) x a k =
      F.toTuple η x a k := by
  rw [flatOperator_apply, eq_twistedCodiff g o hφ hη]
  show (F.flatFrames.twistOp totalD (F.toTuple φ) x a +
      F.flatFrames.twistOp (totalCodiff g o) (F.toTuple φ) x a) k = _
  rw [F.twistOp_totalCodiff_toTuple g o hφ, F.twistOp_totalD_toTuple hφ]
  simp [AdjointFrames.toTuple, formSingle, Pi.single_eq_of_ne (show k ≠ k + 1 + 1 by omega)]

/-- **The integral of the correction.**  If the sections `u` solve `d + δ` at `x`, with the
remainder as right-hand side, up to harmonic sections, their pairing with `(d + δ)² p` is the
pairing of `(d + δ) p` with the remainder. -/
theorem volumeIntegral_correctionSection_of_harmonic (hχc : HasCompactSupport χ)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    {x : M}
    (hr : ∀ a S, flatTuple (r (extChartAt (𝓡 3) c x) a S) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
        (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1) else 0)
    (hu : ∀ a S, flatOperator g o F.flatFrames (flatOperator g o F.flatFrames
      (u (extChartAt (𝓡 3) c x) a S) - r (extChartAt (𝓡 3) c x) a S) = 0)
    (ξ : E) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (p : (flatCharts g o F.flatFrames).sections)
    (hint : ∀ i, Integrable fun z => hodgeDensity g o c z *
      ⟪tupleReading g o F.flatFrames x₁ c (flatTuple (flatOperator g o F.flatFrames p)) i z,
        cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
          (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))⟫) :
    volumeIntegral g o (flatInner g o (flatTuple (correctionSection F c u x ξ v))
        (flatTuple (flatOperator g o F.flatFrames (flatOperator g o F.flatFrames p)))) =
      ∑ i, F.coordinate i ξ * ((hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ *
        ∫ z, hodgeDensity g o c z *
          ⟪tupleReading g o F.flatFrames x₁ c (flatTuple (flatOperator g o F.flatFrames p)) i z,
            cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
              (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))⟫) :=
  (volumeIntegral_flatInner_of_harmonic (flatOperator_correctionSection_sub hu ξ v) p).trans
    (volumeIntegral_flatInner_correctionSection hχc hχT hr ξ v _ hint)

/-- **The integral identity of a local kernel**: the cut-off parametrix less a correction pairs with
`ψ` to `η` if there is a solution `p` of `(d + δ) p = ψ` with lower part `η` that pairs with the
remainder as the correction does with `ψ`. -/
theorem isIntegralOverConfigurations_of_volumeIntegral [T2Space G] [CompactSpace G]
    (h : IsHodgeParametrix g o c K R P₀)
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτo : IsOrthonormalFraming g o τ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    (hV : IsOpen V₀) (hV1 : ∀ z ∈ V₀, χ z = 1) {x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) (hxV : extChartAt (𝓡 3) c x ∈ V₀)
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {σ : M → P.E} (hσ : ∀ x, P.proj (σ x) = x) (hσx : σ x = F.sec x₁ x) {ξ : E}
    (hLb : ∀ (b : G) (q : P.E) (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (ξ ζ : E), L (σ x) (op b • q) u ξ ζ = L (σ x) q u ξ (LieGroup.adjoint I G b ζ))
    (hL : ∀ y ∈ (extChartAt (𝓡 3) c).source, y ∈ F.dom x₁ →
      ∀ i (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
        L (σ x) (F.sec x₁ y) u ξ (F.basis i) = χ (extChartAt (𝓡 3) c y) *
          (F.coordinate i ξ * chartPairForm c (parametrixForm g o c K) (x, y) u))
    (hL0 : ∀ q, P.proj q ∉ (extChartAt (𝓡 3) c).symm '' tsupport χ → L (σ x) q = 0)
    {k : ℕ} {ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hψ : IsAdjointForm Θ ψ) (hη : IsAdjointForm Θ η) (v : Fin k → EuclideanSpace ℝ (Fin 3))
    {p w : (flatCharts g o F.flatFrames).sections} (hw : flatTuple w = F.toTuple ψ)
    (hpw : flatOperator g o F.flatFrames p = w)
    (hpη : ∀ x a, flatTuple p x a k = F.toTuple η x a k)
    (hval : (∀ i, Integrable fun z => hodgeDensity g o c z *
        ⟪tupleReading g o F.flatFrames x₁ c (flatTuple p) i z,
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
            (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))⟫) →
      volumeIntegral g o (flatInner g o (flatTuple (correctionSection F c u x ξ v)) (flatTuple w)) =
        ∑ i, F.coordinate i ξ * ((hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ *
          ∫ z, hodgeDensity g o c z * ⟪tupleReading g o F.flatFrames x₁ c (flatTuple p) i z,
            cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
              (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))⟫)) :
    Jacobi.Diagram.IsIntegralOverConfigurations o
      (fun (y : Fin 1 → M) (u' : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
        kernelPairing (fun a b => L a b - correctionKernel F τ c u σ (fun y => F.sec y y) a b) ψ
          (σ x) (F.sec (y 0) (y 0)) ξ v fun i => u' (0, i))
      (B (η (σ x) v) ξ) := by
  set φc := extChartAt (𝓡 3) c
  set z₀ := φc x
  set vp := vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j) with hvp
  have hs := isVolumeCoefficient_singular (g := g) (o := o) F hx hχT hLb hL hL0 hψ.1 v
  obtain ⟨hint, hsi⟩ := hasVolumeIntegral_cutKernel (Fr := F.flatFrames) (x₁ := x₁) h hχ hχc hχT
    hV hV1 hxV p (fun i => F.coordinate i ξ) vp
  rw [hpw, hw] at hsi
  have hc := isVolumeCoefficient_kernelPairing_correctionKernel (F := F) (c := c) (u := u) hτo hσ
    (σ' := fun y => F.sec y y) (fun _ => rfl) hw x ξ v
  have hci := hasVolumeIntegral_of_continuous (g := g) (o := o)
    (continuous_flatInner (correctionSection F c u x ξ v) w)
  rw [hval hint] at hci
  refine Eq.subst (motive := fun f => Jacobi.Diagram.IsIntegralOverConfigurations o f _)
    (funext fun y => funext fun u' => (kernelPairing_sub ψ _ _ ξ v _).symm) ?_
  refine (congrArg (Jacobi.Diagram.IsIntegralOverConfigurations o _) ?_).mpr
    ((hs.sub hc).isIntegralOverConfigurations_iff.2 (hsi.sub hci))
  rw [← Finset.sum_sub_distrib, ← F.sum_coordinate_mul_coordinate ξ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_sub_cancel_right]
  refine congrArg (F.coordinate i ξ * ·) ?_
  have hx₁ : x ∈ F.dom x₁ := by
    have h := (hχT (subset_tsupport χ (show χ z₀ ≠ 0 by simp [hV1 z₀ hxV]))).2
    rwa [mem_preimage, φc.left_inv hx] at h
  have hread : tupleReading g o F.flatFrames x₁ c (flatTuple p) i z₀ =
      pointCoeff (positiveFrameMap g o c x) (F.flatFrames.act x₁ x (flatTuple p x) i) := by
    simp only [tupleReading, DiracSystem.SectionCharts.reading]
    rw [φc.left_inv hx]
    rfl
  rw [hread, real_inner_comm, hvp, inner_vecProd_pointCoeff]
  have hk : F.flatFrames.act x₁ x (flatTuple p x) i k =
      (F.coordinate i).compContinuousAlternatingMap (sectionForm η (F.sec x₁) x) := by
    have h' : F.flatFrames.act x₁ x (flatTuple p x) i k =
        F.flatFrames.act x₁ x (F.toTuple η x) i k := by
      simp [FlatFrames.act_apply, hpη x]
    rw [h', F.act_toTuple hη.1 hx₁]
    exact congrFun (formSingle_same k _) x
  rw [hk, hσx]
  have hfr : ∀ j, positiveFrameMap g o c x (((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃)
      (v j)) = v j := fun j =>
    (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx).isInvertible.self_apply_inverse _
  exact (congrArg (fun w => F.coordinate i (η (F.sec x₁ x) w)) (funext hfr)).symm

/-- **The integral identity of the local kernel of any flat connection** at a point of the section:
the cut-off parametrix less a correction up to harmonic sections pairs with `Δ φ` to `d* φ`. -/
theorem isIntegralOverConfigurations_of_harmonic [T2Space G] [CompactSpace G]
    (h : IsHodgeParametrix g o c K R P₀)
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτo : IsOrthonormalFraming g o τ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    (hV : IsOpen V₀) (hV1 : ∀ z ∈ V₀, χ z = 1) {x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) (hxV : extChartAt (𝓡 3) c x ∈ V₀)
    (hr : ∀ a S, flatTuple (r (extChartAt (𝓡 3) c x) a S) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
        (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1) else 0)
    (hu : ∀ a S, flatOperator g o F.flatFrames (flatOperator g o F.flatFrames
      (u (extChartAt (𝓡 3) c x) a S) - r (extChartAt (𝓡 3) c x) a S) = 0)
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {σ : M → P.E} (hσ : ∀ x, P.proj (σ x) = x) (hσx : σ x = F.sec x₁ x) {ξ : E}
    (hLb : ∀ (b : G) (q : P.E) (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (ξ ζ : E), L (σ x) (op b • q) u ξ ζ = L (σ x) q u ξ (LieGroup.adjoint I G b ζ))
    (hL : ∀ y ∈ (extChartAt (𝓡 3) c).source, y ∈ F.dom x₁ →
      ∀ i (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
        L (σ x) (F.sec x₁ y) u ξ (F.basis i) = χ (extChartAt (𝓡 3) c y) *
          (F.coordinate i ξ * chartPairForm c (parametrixForm g o c K) (x, y) u))
    (hL0 : ∀ q, P.proj q ∉ (extChartAt (𝓡 3) c).symm '' tsupport χ → L (σ x) q = 0)
    {k : ℕ} {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hφ : IsAdjointForm Θ φ)
    (hψ : IsAdjointForm Θ ψ) (hΔ : IsTwistedLaplacian Θ g o φ ψ)
    (hη : IsTwistedCodiff Θ g o φ η) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    Jacobi.Diagram.IsIntegralOverConfigurations o
      (fun (y : Fin 1 → M) (u' : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
        kernelPairing (fun a b => L a b - correctionKernel F τ c u σ (fun y => F.sec y y) a b) ψ
          (σ x) (F.sec (y 0) (y 0)) ξ v fun i => u' (0, i))
      (B (η (σ x) v) ξ) := by
  have hw := flatOperator_flatOperator_toTuple F hφ hψ hΔ
  refine isIntegralOverConfigurations_of_volumeIntegral h hτo hχ hχc hχT hV hV1 hx hxV hσ hσx hLb hL
    hL0 hψ (isAdjointForm_of_isTwistedCodiff g o hφ hη) v (flatTuple_flatSection _ _) hw
    (flatOperator_toTuple_apply F hφ hη) fun hint => ?_
  rw [← hw]
  exact volumeIntegral_correctionSection_of_harmonic hχc hχT hr hu ξ v _ hint

end FurtherNotions.Propagator
