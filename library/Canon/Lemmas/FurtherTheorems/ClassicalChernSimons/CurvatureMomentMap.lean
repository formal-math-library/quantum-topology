/-
The function `2 ∫ ⟨Ω(A) ∧ ζ⟩` on the connections of a surface bundle as a moment map.
-/
import Canon.Lemmas.ChernSimons.FrameTransport
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Quotient
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.QuotientDiffeology
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.MomentDerivative
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.MomentLift
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.SymplecticQuotient
import Canon.FurtherTheorems.ChernSimonsMomentMap

/-!
# The curvature as a moment map

The function `2 ∫ ⟨Ω(A) ∧ ζ⟩` of the connection `A` and the section `ζ` of the adjoint bundle is a
moment map of the gauge action, the one that the Chern–Simons lines induce; for a nondegenerate
invariant form its zeros are the flat connections, and their classes are the symplectic quotient.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.exists_isCurvatureMomentMap`: the function exists.
* `FurtherTheorems.ChernSimonsMomentMap.IsCurvatureMomentMap.eq_zero_iff`: its zeros.
* `FurtherTheorems.ChernSimonsMomentMap.IsCurvatureMomentMap.isMomentMap`,
  `IsCurvatureMomentMap.isInducedMomentMap`: it is the induced moment map.
* `FurtherTheorems.ChernSimonsMomentMap.IsCurvatureMomentMap.isSymplecticManifold`: the quotient.
-/

open Bundle MulOpposite Set ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {P : SurfaceBundle I G} {pol : LieGroup.InvariantQuadraticForm I G}

omit [IsTopologicalGroup G] in
/-- The function `2 ∫ ⟨Ω(A) ∧ ζ⟩` exists. -/
theorem exists_isCurvatureMomentMap (P : SurfaceBundle I G)
    (pol : LieGroup.InvariantQuadraticForm I G) :
    ∃ μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ, IsCurvatureMomentMap P pol μ := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  choose β hβ hpair using fun (A : P.Connection) (ζ : infinitesimalGauge P) =>
    ClassicalChernSimons.exists_curvaturePairing pol A ζ.2.1 ζ.2.2
  have hadd : ∀ A ζ ζ', β A (ζ + ζ') = β A ζ + β A ζ' := fun A ζ ζ' =>
    surfaceForm_ext fun q u v => (hpair A (ζ + ζ') q u v).trans <| by
      rw [invariantForm_comm]
      refine (invariantForm_add pol (ζ.1 q) (ζ'.1 q) _).trans ?_
      rw [invariantForm_comm, invariantForm_comm pol (ζ'.1 q), ← hpair, ← hpair]
      rfl
  have hsmul : ∀ A (r : ℝ) ζ, β A (r • ζ) = r • β A ζ := fun A r ζ =>
    surfaceForm_ext fun q u v => (hpair A (r • ζ) q u v).trans <| by
      rw [invariantForm_comm]
      refine (invariantForm_smul pol r (ζ.1 q) _).trans ?_
      rw [invariantForm_comm, ← hpair]
      rfl
  exact ⟨fun A =>
    { toFun := fun ζ => 2 * Manifold.chainIntegral (𝓡 2) (β A ζ) y.chain
      map_add' := fun ζ ζ' => by
        rw [hadd, Manifold.chainIntegral_add (hβ A ζ) (hβ A ζ'), mul_add]
      map_smul' := fun r ζ => by
        rw [hsmul, Manifold.chainIntegral_const_smul, RingHom.id_apply, smul_eq_mul,
          mul_left_comm] },
    fun A ζ => ⟨β A ζ, hβ A ζ, hpair A ζ, fun y' =>
      congrArg (2 * ·) (y.chainIntegral_eq (hβ A ζ) y')⟩⟩

variable {μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ}

omit [IsTopologicalGroup G] in
/-- The zeros of `2 ∫ ⟨Ω(A) ∧ ζ⟩` are the flat connections. -/
theorem IsCurvatureMomentMap.eq_zero_iff (h : IsCurvatureMomentMap P pol μ)
    (hnd : IsNondegenerateForm pol) (A : P.Connection) :
    μ A = 0 ↔ A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  refine ⟨fun h0 => ⟨A.2, ClassicalChernSimons.curvatureForm_eq_zero_of_forall hnd y
    fun ζ hζ hζg β hβ hβA => ?_⟩, fun hA => LinearMap.ext fun ζ => ?_⟩
  · obtain ⟨β', hβ', hp, hy⟩ := h A ⟨ζ, hζ, hζg⟩
    obtain rfl : β' = β := surfaceForm_ext fun q u v => (hp q u v).trans (hβA q u v).symm
    have := hy y
    rw [h0, LinearMap.zero_apply] at this
    linarith
  · obtain ⟨β, hβ, hp, hy⟩ := h A ζ
    obtain rfl : β = 0 := surfaceForm_ext fun q u v => (hp q u v).trans <| by
      rw [hA.2 q u v]
      exact pol.1.map_coord_zero 0 rfl
    rw [hy y, Manifold.chainIntegral_zero, mul_zero]
    rfl

omit [IsTopologicalGroup G] in
/-- The function `2 ∫ ⟨Ω(A) ∧ ζ⟩` is a moment map for the two-form (3.18). -/
theorem IsCurvatureMomentMap.isMomentMap (h : IsCurvatureMomentMap P pol μ)
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P pol w) :
    IsMomentMap w μ := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  refine ⟨fun ζ Φ γ δ c d hΦ hc hδ hd h0 => ?_, fun φ A' A ζ' ζ hφ hζ => ?_⟩
  · choose β hβ hp hy using fun t => h (δ t) ζ
    simp only [fun t => hy t y]
    refine ClassicalChernSimons.hasDerivAt_integral_curvaturePairing hw hδ hd ζ.2.1 ζ.2.2
      (fun q u => ?_) hβ hp y
    rw [h0]
    exact hΦ.variation_eq hc q u
  · obtain ⟨β, hβ, hp, hy⟩ := h A ζ
    obtain ⟨β', hβ', hp', hy'⟩ := h A' ζ'
    obtain rfl : β' = β := surfaceForm_ext fun q u v => (hp' q u v).trans <| by
      rw [hζ]
      exact (ClassicalChernSimons.curvaturePairing_pullback hφ hp q u v).symm
    rw [hy y, hy' y]

/-- The function `2 ∫ ⟨Ω(A) ∧ ζ⟩` is the moment map that the Chern–Simons lines induce. -/
theorem IsCurvatureMomentMap.isInducedMomentMap [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
    {D : UniversalData I G ξ lam} (h : IsCurvatureMomentMap P D.form μ) :
    IsInducedMomentMap P
      (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
        IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P)
      (fun φ _ _ Ψ => IsGaugeLift D P φ Ψ) μ := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  have hinv := FurtherTheory.ChernSimons.isInvariantLift_isTransport D P
  refine ⟨hinv, fun ζ Φ γ hΦ Ψ T hΨ hT => ?_⟩
  obtain ⟨β, hβ, hp, hy⟩ := h (γ 0) ζ
  obtain ⟨u, hu, hspan⟩ := finrank_eq_one_iff'.1 (hinv.1.1.1 (γ 0)).1
  have hc : ∀ t, ∃ c : ℂ, Ψ t u = c • T t u := fun t => by
    obtain ⟨T', -, hT', hbij, -⟩ := hinv.1.exists_transport (hT 0).1 0 t
    rw [← hT' _ (hT t)] at hbij
    obtain ⟨s, hs⟩ := hbij.2 (Ψ t u)
    obtain ⟨c, rfl⟩ := hspan s
    exact ⟨c, hs.symm.trans (map_smul _ _ _)⟩
  choose c hc using hc
  refine ⟨c, fun t => LinearMap.ext fun s => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := hspan s
    rw [map_smul, hc, LinearMap.smul_apply, map_smul, smul_comm]
  · rw [hy y]
    exact hΦ.hasDerivAt_liftPhase hp y hΨ hT hu hc

/-- Over a set of connections on which the gauge group acts freely and whose flat members are open
among all flat connections with the smallest stabiliser, the symplectic quotient for
`2 ∫ ⟨Ω(A) ∧ ζ⟩` is a symplectic manifold. -/
theorem IsCurvatureMomentMap.isSymplecticManifold [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] (hξ : IsUniversalPrincipalBundle G ξ) (h : IsCurvatureMomentMap P pol μ)
    (hnd : IsNondegenerateForm pol) {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P pol w) {S : Set P.Connection} (hS : ActsFreelyOn P S)
    (hopen : ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → P.Connection), P.IsSmoothFamily γ →
      (∀ v, μ (γ v) = 0) → (∀ v, P.HasSmallestStabiliser (γ v)) → IsOpen (γ ⁻¹' S)) :
    IsSymplecticManifold w μ S := by
  obtain ⟨n, top, ht2, hsc, hch, hman, wbar, hwbar, hsec, hmk⟩ :=
    ClassicalChernSimons.exists_symplecticQuotient hξ P hw hnd (T := {A ∈ S | μ A = 0})
      (fun A hA => ⟨(h.eq_zero_iff hnd A).1 hA.2, hS.2 A hA.1⟩)
      (fun φ A' A hφ hA => ⟨hS.1 φ A' A hφ hA.1, (h.eq_zero_iff hnd A').2
        (SurfaceBundle.IsPullback.mem_flatConnections hφ ((h.eq_zero_iff hnd A).1 hA.2))⟩)
      fun V _ _ _ γ hγ hflat => by
        have hz : ∀ v, μ (γ v) = 0 := fun v => (h.eq_zero_iff hnd _).2 (hflat v).1
        have e : γ ⁻¹' {A ∈ S | μ A = 0} =
            toEuclidean ⁻¹' ((fun v => γ (toEuclidean.symm v)) ⁻¹' S) := Set.ext fun v => by
          simp [hz v]
        rw [e]
        exact (hopen _ _ (hγ.comp toEuclidean.symm.contDiff) (fun v => hz _) fun v =>
          (hflat _).2).preimage toEuclidean.continuous
  exact isSymplecticManifold_of_representatives rfl hsec (fun k γ hγ => (hmk _ γ hγ).1) hwbar
    fun k γ hγ => (hmk _ γ hγ).2

end FurtherTheorems.ChernSimonsMomentMap
