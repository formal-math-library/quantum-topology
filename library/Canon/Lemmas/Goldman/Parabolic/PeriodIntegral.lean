/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.PeriodCup
import Canon.Lemmas.Goldman.Parabolic.EdgePairing
import Canon.Lemmas.Manifold.DifferentialForm.LocallyEqual
import Canon.Lemmas.StatementNotions.CurveBound.SmoothFundamentalChain

/-!
# The integral of the product of two closed one-forms on a surface with boundary

For two closed one-forms with values in a flat bundle, the first with vanishing periods along the
boundary, the integral of their product is the parabolic pairing of the periods along loops.

## Main results

* `Manifold.IsPeriodPairing.isSmoothForm`: the two-form is smooth.
* `Manifold.IsPeriodPairing.exists_integral_eq`: the integral.
-/

open AlgebraicTopology Goldman
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Smooth

variable {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace HM S] [IsManifold IM ∞ S] {G : Type} [Group G] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {τ : PathTransport S G} {ρ : G →* V →L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {β : (x : S) → TangentSpace IM x [⋀^Fin 2]→L[ℝ] ℝ} {z z' : ∀ {x y : S}, Path x y → V}

/-- The two-form of two periods is smooth. -/
theorem IsPeriodPairing.isSmoothForm (h : IsPeriodPairing τ ρ B β z z') : IsSmoothForm IM β := by
  refine isSmoothForm_of_eventually_eq fun x => ?_
  obtain ⟨U, -, f, f', hU, hxU, hf, hf', -, hβ⟩ := h.exists_local x
  obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IM) x).mem_iff.1
    (hU.mem_nhds hxU) |>.imp fun χ hχ => hχ.2
  let d (F : S → V) : (y : S) → TangentSpace IM y [⋀^Fin 1]→L[ℝ] V := extDeriv IM
    fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace IM y) (Fin 0) (χ y • F y)
  have hF : ∀ {F : S → V}, ContMDiffOn IM 𝓘(ℝ, V) ∞ F U →
      ContMDiff IM 𝓘(ℝ, V) ∞ fun y => χ y • F y := fun hF => contMDiff_of_tsupport fun y hy =>
    χ.contMDiff.contMDiffAt.smul
      (hF.contMDiffAt (hU.mem_nhds (hχ (tsupport_smul_subset_left _ _ hy))))
  have hd : ∀ {F : S → V}, ContMDiffOn IM 𝓘(ℝ, V) ∞ F U → IsSmoothForm IM (d F) := fun h =>
    ((isSmoothForm_constOfIsEmpty_iff _).2 (hF h)).extDeriv
  refine ⟨wedgeOne IM B (d f) (d f'), ((hd hf).wedgeOne B (hd hf')).contDiffWithinAt x, ?_⟩
  filter_upwards [χ.eventuallyEq_one.eventuallyEq_nhds, hU.mem_nhds hxU] with y hy hyU
  have hd1 : ∀ {F : S → V}, ContMDiffOn IM 𝓘(ℝ, V) ∞ F U → ∀ v, d F y ![v] =
      mfderiv IM 𝓘(ℝ, V) F y v := fun {F} h v => by
    refine (extDeriv_constOfIsEmpty_apply _ y ((hF h y).mdifferentiableAt (by simp)) v).trans ?_
    have e : (fun y => χ y • F y) =ᶠ[𝓝 y] F := hy.mono fun w hw => by simp [hw]
    rw [e.mfderiv_eq]
    rfl
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [hβ y hyU, show u = ![u 0, u 1] from funext fun i => by fin_cases i <;> rfl,
    wedgeOne_apply_one, hd1 hf, hd1 hf, hd1 hf', hd1 hf']
  rfl

end Smooth

variable {G V : Type} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Orientation (𝓡∂ 2) S} {x : S} {r : ℕ}
  {ℓ : Fin r → FundamentalGroup.Concat S x}
  {c : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ}
  {τ : PathTransport S G} {ρ : G →* V →L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {β : (x : S) → TangentSpace (𝓡∂ 2) x [⋀^Fin 2]→L[ℝ] ℝ} {z z' : ∀ {x y : S}, Path x y → V}

/-- **The integral of the product of two closed one-forms** with values in a flat bundle over a
surface with boundary is the parabolic pairing of their periods `u` and `v` along loops, if the
first has no periods along the boundary. -/
theorem IsPeriodPairing.exists_integral_eq
    (h : IsPeriodPairing τ ρ B β (fun {_ _} p => z p) (fun {_ _} p => z' p))
    (hc : IsRelativeFundamentalGroupCycle o x ℓ c)
    (h0 : ∀ {a b : S} (p : Path a b), (∀ t, p t ∈ (𝓡∂ 2).boundary S) → z p = 0)
    {φ : FundamentalGroup.Concat S x →* G} {u v : FundamentalGroup.Concat S x → V}
    (hφ : ∀ p, φ (FundamentalGroup.Concat.mk p) = τ.toFun p)
    (hu : ∀ p, u (FundamentalGroup.Concat.mk p) = z p)
    (hv : ∀ p, v (FundamentalGroup.Concat.mk p) = z' p) :
    ∃ ξ : Fin r → V, (∀ j, u (ℓ j) = ξ j - ρ (φ (ℓ j)) (ξ j)) ∧
      integral (𝓡∂ 2) o β =
        Finsupp.linearCombination ℤ (fun ab => B (u ab.1) (ρ (φ ab.1) (v ab.2))) c +
          ∑ j, B (ξ j) (v (ℓ j)) := by
  let ρ' : Representation ℝ G V := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ
  let B' : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ (fun a b => B a b) (by simp) (by simp)
    (by simp) (by simp)
  have hz : IsTwistedCocycle ρ' τ fun _ _ p => z p :=
    ⟨fun _ _ _ _ hp => (h.homotopic hp).1, fun _ _ _ p p' => (h.trans p p').1⟩
  have hz' : IsTwistedCocycle ρ' τ fun _ _ p => z' p :=
    ⟨fun _ _ _ _ hp => (h.homotopic hp).2, fun _ _ _ p p' => (h.trans p p').2⟩
  obtain ⟨w, ξ, hw, hξ, he⟩ := hc.exists_edgePairing_eq (B := B') (fun g a b => h.invariant g a b)
    hz hz' fun a b p => h0 p
  obtain ⟨C, hC, hint⟩ := StatementNotions.exists_smooth_homologousRel_boundary (m := 1) hw
  have hcup : SmoothSimplex.periodCup τ ρ B (fun {_ _} p => z p) (fun {_ _} p => z' p) =
      fun σ : SmoothSimplex (𝓡∂ 2) S 2 =>
        edgePairing ρ' τ B' (fun _ _ p => z p) (fun _ _ p => z' p) σ.toSingular := funext fun σ =>
    σ.periodCup_eq_vertexPath τ ρ B (fun {_ _} p => z p) (fun {_ _} p => z' p)
  -- the value on the smooth chain
  have h1 : Finsupp.linearCombination ℤ
      (SmoothSimplex.periodCup τ ρ B (fun {_ _} p => z p) (fun {_ _} p => z' p)) C =
      Finsupp.linearCombination ℤ (edgePairing ρ' τ B' (fun _ _ p => z p) fun _ _ p => z' p) w := by
    obtain ⟨d, b, hb, hd⟩ := hC
    have hE : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ (𝓡∂ 2).boundary S) →
        edgePairing ρ' τ B' (fun _ _ p => z p) (fun _ _ p => z' p) σ = 0 := fun σ hσ => by
      have h0σ : z (SingularSimplex.vertexPath σ 0 1) = 0 := h0 _ fun t => hσ _
      rw [edgePairing, h0σ, map_zero, LinearMap.zero_apply]
    have hb0 : Finsupp.linearCombination ℤ
        (edgePairing ρ' τ B' (fun _ _ p => z p) fun _ _ p => z' p) b = 0 := by
      rw [Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      exact (congrArg (b σ • ·) (hE σ ((mem_singularChainsIn_iff b).1 hb σ hσ))).trans (smul_zero _)
    have hd' := congrArg (Finsupp.linearCombination ℤ
      (edgePairing ρ' τ B' (fun _ _ p => z p) fun _ _ p => z' p)) hd
    rw [← linearCombination_singularCoboundary_eq (R := ℝ), singularCoboundary_edgePairing
      (fun g a b => h.invariant g a b) hz hz', map_sub, map_sub, hb0, sub_zero,
      Finsupp.linearCombination_zero, LinearMap.zero_apply, eq_comm, sub_eq_zero] at hd'
    rw [hcup, ← hd', toSingularChain, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    rfl
  have h2 : Finsupp.linearCombination ℤ (fun e : SmoothSimplex (𝓡∂ 2) S 1 =>
      iteratedPeriod B (fun {_ _} p => z p) (fun {_ _} p => z' p) e.path) (chainBoundary 1 C) =
        0 := by
    have hb := boundary_mem_of_homologousRel hC hw.2.1
    rw [singularChainBoundary_toSingularChain, mem_singularChainsIn_iff] at hb
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun e he => ?_
    have hinj : Function.Injective (SmoothSimplex.toSingular (I := 𝓡∂ 2) (M := S) (k := 1)) :=
      fun σ σ' h => Subtype.ext (funext fun x => by
        rw [← σ.toSingular_apply, ← σ'.toSingular_apply, h])
    have he' : ∀ t, e.path t ∈ (𝓡∂ 2).boundary S := fun t => hb e.toSingular (by
      rw [toSingularChain, Finsupp.lmapDomain_apply, Finsupp.mem_support_iff,
        Finsupp.mapDomain_apply hinj]
      exact Finsupp.mem_support_iff.1 he) _
    have hp : partialPeriod (fun {_ _} p => z p) e.path = fun _ => 0 := funext fun t =>
      h0 _ fun s => he' _
    have h2 : iteratedPeriod B (fun {_ _} p => z p) (fun {_ _} p => z' p) e.path = 0 := by
      rw [iteratedPeriod, hp, CubeTriangulation.iteratedIntegral]
      simp
    exact (congrArg (chainBoundary 1 C e • ·) h2).trans (smul_zero _)
  have hloop : ∀ δ, u δ = hz.loopValue x δ ∧ v δ = hz'.loopValue x δ ∧
      φ δ = transportHom τ x δ := fun δ => by
    obtain ⟨p, rfl⟩ := exists_classElem_mk_eq δ
    exact ⟨hu p, hv p, hφ p⟩
  refine ⟨ξ, fun j => ?_, ?_⟩
  · rw [(hloop _).1, (hloop _).2.2]
    exact hξ j
  · rw [hint β h.isSmoothForm, h.chainIntegral_eq, h1, h2, add_zero, he]
    simp only [hloop]
    rfl

end Manifold
