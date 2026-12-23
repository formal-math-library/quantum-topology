/-
The integral of the curvature against the sections of the adjoint bundle as a linear function.
-/
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.PullbackPath
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.MomentDerivative
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.PairingForm

/-!
# The function `r ∫ ⟨Ω(A) ∧ ζ⟩`

For a space `S` of sections `ζ` of the adjoint bundle and a number `r` the multiples
`r ∫ ⟨Ω(A) ∧ ζ⟩` are linear in `ζ` and do not depend on the fundamental cycle. For `r = 2` they are
a moment map.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.exists_curvatureFunction`: the function.
* `FurtherTheorems.ChernSimonsMomentMap.curvatureFunction_eq_zero_iff`: its zeros.
* `FurtherTheorems.ChernSimonsMomentMap.hasDerivAt_curvatureFunction`: its derivative.
* `FurtherTheorems.ChernSimonsMomentMap.curvatureFunction_pullback`: its invariance.
-/

open Bundle MulOpposite Set Manifold ChernSimons
open FurtherTheorems.ClassicalChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G}

/-- The integral of the curvature against the sections of the adjoint bundle, times `r`. -/
theorem exists_curvatureFunction (pol : LieGroup.InvariantQuadraticForm I G) (r : ℝ)
    (S : Submodule ℝ (P.bundle.E → GroupLieAlgebra I G))
    (hS : ∀ ζ ∈ S, ContMDiff P.IQ 𝓘(ℝ, E) ∞ (fun q => @id E (ζ q)) ∧
      ∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) :
    ∃ μ : P.Connection → S →ₗ[ℝ] ℝ, ∀ (A : P.Connection) (ζ : S),
      ∃ β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ,
        IsSmoothForm (𝓡 2) β ∧ IsCurvaturePairing pol A ζ.1 β ∧
        ∀ y : SmoothFundamentalCycle P.surface.orientation 2,
          μ A ζ = r * chainIntegral (𝓡 2) β y.chain := by
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  choose β hβ hβp using fun (A : P.Connection) (ζ : S) =>
    exists_curvaturePairing pol A (hS ζ.1 ζ.2).1 (hS ζ.1 ζ.2).2
  have hadd : ∀ A ζ ζ', β A (ζ + ζ') = β A ζ + β A ζ' := fun A ζ ζ' =>
    surfaceForm_ext fun q u v => by
      show _ = β A ζ _ _ + β A ζ' _ _
      rw [hβp, hβp, hβp]
      simp only [invariantForm_comm pol (LieGroup.curvatureForm I P.IQ A.1 q u v)]
      exact invariantForm_add pol _ _ _
  have hsmul : ∀ A (c : ℝ) ζ, β A (c • ζ) = c • β A ζ := fun A c ζ =>
    surfaceForm_ext fun q u v => by
      show _ = c * β A ζ _ _
      rw [hβp, hβp]
      simp only [invariantForm_comm pol (LieGroup.curvatureForm I P.IQ A.1 q u v)]
      exact invariantForm_smul pol _ _ _
  refine ⟨fun A =>
    { toFun := fun ζ => r * chainIntegral (𝓡 2) (β A ζ) y.chain
      map_add' := fun ζ ζ' => by
        rw [hadd, chainIntegral_add (hβ A ζ) (hβ A ζ'), mul_add]
      map_smul' := fun c ζ => by
        rw [hsmul, chainIntegral_const_smul, RingHom.id_apply, smul_eq_mul, mul_left_comm] },
    fun A ζ => ⟨β A ζ, hβ A ζ, hβp A ζ, fun y' => ?_⟩⟩
  exact congrArg (r * ·) (y.chainIntegral_eq (hβ A ζ) y')

/-- For a nondegenerate form it vanishes exactly for the flat connections. -/
theorem curvatureFunction_eq_zero_iff {pol : LieGroup.InvariantQuadraticForm I G}
    (hnd : IsNondegenerateForm pol) {r : ℝ} (hr : r ≠ 0)
    {S : Submodule ℝ (P.bundle.E → GroupLieAlgebra I G)}
    (hS : ∀ ζ, ContMDiff P.IQ 𝓘(ℝ, E) ∞ (fun q => @id E (ζ q)) →
      (∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) → ζ ∈ S)
    {A : P.Connection} {f : S →ₗ[ℝ] ℝ}
    (hf : ∀ ζ : S, ∃ β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 2) β ∧ IsCurvaturePairing pol A ζ.1 β ∧
      ∀ y : SmoothFundamentalCycle P.surface.orientation 2,
        f ζ = r * chainIntegral (𝓡 2) β y.chain) :
    f = 0 ↔ A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth := by
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  refine ⟨fun h0 => ⟨A.2, curvatureForm_eq_zero_of_forall hnd y fun ζ hζ hζg β _ hβA => ?_⟩,
    fun hA => LinearMap.ext fun ζ => ?_⟩
  · obtain ⟨β', -, hp, hy⟩ := hf ⟨ζ, hS ζ hζ hζg⟩
    obtain rfl : β' = β := surfaceForm_ext fun q u v => (hp q u v).trans (hβA q u v).symm
    have := hy y
    rw [h0, LinearMap.zero_apply] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hr
  · obtain ⟨β, -, hp, hy⟩ := hf ζ
    obtain rfl : β = 0 := surfaceForm_ext fun q u v => (hp q u v).trans <| by
      rw [hA.2 q u v]
      exact pol.1.map_coord_zero 0 rfl
    rw [hy y, chainIntegral_zero, mul_zero]
    rfl

/-- The function `2 ∫ ⟨Ω(A) ∧ ζ⟩` has the derivative `ω(d_A ζ, a)` along a variation `a`. -/
theorem hasDerivAt_curvatureFunction {pol : LieGroup.InvariantQuadraticForm I G}
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P pol w)
    {ζ : P.bundle.E → GroupLieAlgebra I G} (hζ : ContMDiff P.IQ 𝓘(ℝ, E) ∞ fun q => @id E (ζ q))
    (hζg : ∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) {Φ : ℝ → P.Gauge}
    {γ δ : ℝ → P.Connection} {c d : P.Variation} (hΦ : HasVelocity Φ ζ)
    (hγ : ∀ t, P.IsPullback (Φ t) (γ t) (γ 0)) (hc : P.HasVariation γ 0 1 c)
    (hδ : P.IsSmoothFamily δ) (hd : P.HasVariation δ 0 1 d) (h0 : δ 0 = γ 0) {f : P.Connection → ℝ}
    (hf : ∀ A, ∃ β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 2) β ∧ IsCurvaturePairing pol A ζ β ∧
      ∀ y : SmoothFundamentalCycle P.surface.orientation 2,
        f A = 2 * chainIntegral (𝓡 2) β y.chain) :
    HasDerivAt (fun t => f (δ t)) (w c d) 0 := by
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  choose β hβ hp hy using fun t => hf (δ t)
  simp only [fun t => hy t y]
  refine hasDerivAt_integral_curvaturePairing hw hδ hd hζ hζg (fun q u => ?_) hβ hp y
  rw [h0]
  exact hΦ.variation_eq hγ hc q u

omit [FiniteDimensional ℝ E] in
/-- The multiples are invariant under gauge transformations. -/
theorem curvatureFunction_pullback {pol : LieGroup.InvariantQuadraticForm I G} {φ : P.Gauge}
    {A' A : P.Connection} (hφ : P.IsPullback φ A' A) {ζ' ζ : P.bundle.E → GroupLieAlgebra I G}
    (hζ : ∀ q, ζ' q = ζ (φ.toDiffeomorph q)) {r f' f : ℝ}
    (h' : ∃ β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 2) β ∧ IsCurvaturePairing pol A' ζ' β ∧
      ∀ y : SmoothFundamentalCycle P.surface.orientation 2,
        f' = r * chainIntegral (𝓡 2) β y.chain)
    (h : ∃ β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 2) β ∧ IsCurvaturePairing pol A ζ β ∧
      ∀ y : SmoothFundamentalCycle P.surface.orientation 2,
        f = r * chainIntegral (𝓡 2) β y.chain) : f' = f := by
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  obtain ⟨β, -, hp, hy⟩ := h
  obtain ⟨β', -, hp', hy'⟩ := h'
  obtain rfl : β' = β := surfaceForm_ext fun q u v => (hp' q u v).trans <| by
    rw [hζ]
    exact (curvaturePairing_pullback hφ hp q u v).symm
  rw [hy y, hy' y]

end FurtherTheorems.ChernSimonsMomentMap
