/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusCharts
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush

/-!
# The push-forward from a product of tori, in a chart

The push-forward of a class that is constant on a product of tori is a multiple of the push-forward
from the unit, along any chart there.  The factor is the determinant of the type of the theta
functions, up to a sign that only depends on the chart and the spinors.

## Main definition

* `KTheory.IsTorusSign`: the sign.

## Main result

* `KTheory.exists_isTorusSign`: charts at the unit have a sign.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

variable {K κ : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Fintype κ] [DecidableEq κ]

/-- The push-forwards of functions that are constant on a product of tori are those from the chart
`c`, times the determinant of the theta functions and the sign `ε`. -/
def IsTorusSign {q₀ : TorusPlane K κ → ℝ} (S₀ : SpinorModule K (TorusPlane K κ) q₀)
    {c : EquivariantMap K (TorusPlane K κ) (TorusPair K κ)} (hc : IsOpenEmbedding c.1) (ε : ℤˣ) :
    Prop :=
  ∀ (W V B H P : Type) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    [DistribMulAction K W] [SMulCommClass K ℝ W] [ContinuousSMul K W] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] [DistribMulAction K V] [SMulCommClass K ℝ V] [ContinuousSMul K V]
    [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [MulAction K B] [ContinuousSMul K B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction K P] (τ : CompactOperatorBundle K B H P)
    (D : τ.TorusFrames κ W V) (v₀ : H) (ν : K → ℂ)
    (φ : (trivialTwisting K (TorusPair K κ × W) ℂ).sectionAlgebra →ₙₐ[ℂ]
      (τ.prodSpace V).sectionAlgebra)
    (hφ : (τ.prodSpace V).IsLineMap D.J.1 (fun q => (D.F q, (D.J.1 q).2)) v₀ φ)
    (x : ScalarK K W) (y : ScalarK K (TorusPlane K κ × W)),
    (∀ (k : K) (b : B), k • b = b) → ‖v₀‖ = 1 → (∀ k, (D.π k : H →L[ℂ] H) v₀ = ν k • v₀) →
    x ∈ (trivialTwisting K W ℂ).twistedK →
    (trivialPairing K (TorusPlane K κ) W).IsProduct S₀.thomClass x y →
    hφ.push (scalarPull (ψ := MonoidHom.id K) continuous_id (v := Prod.snd)
        isProperMap_snd_of_compactSpace (fun _ _ => rfl) x) =
      (ε * D.M.det : ℤ) • hφ.push (scalarPush (c.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
        (hc.prodMap IsOpenEmbedding.id) y)

/-- **The push-forward from a torus**, with any chart at the unit. -/
theorem exists_isTorusSign [IsMulCommutative K] [ConnectedSpace K]
    {q₀ : TorusPlane K κ → ℝ} (S₀ : SpinorModule K (TorusPlane K κ) q₀) (hS₀ : ∀ k, S₀.rep k = 1)
    {c : EquivariantMap K (TorusPlane K κ) (TorusPair K κ)} (hc : IsOpenEmbedding c.1)
    (hc₀ : c.1 0 = torusPoint K κ 0 0) : ∃ ε, IsTorusSign S₀ hc ε := by
  obtain ⟨ε, hε⟩ := exists_push_torus_eq S₀ hS₀
  have hr : Continuous Real.arctan := Real.continuous_arctan
  have hπ (t : ℝ) : |Real.arctan t| < Real.pi := abs_lt.2
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]⟩
  have hc' : IsOpenEmbedding (torusChart K κ hr).1 :=
    isOpenEmbedding_torusChart_self hr Real.arctan_strictMono hπ
  have h : Circle.exp (Real.arctan 0) = Circle.exp (2 * Real.pi * 0) := by simp
  have h0 : (torusChart K κ hr).1 0 = torusPoint K κ 0 0 :=
    congrArg WithTrivialAction.mk (Prod.ext (funext fun _ => h) (funext fun _ => h))
  obtain ⟨σ, hσ⟩ := exists_scalarPush_chart S₀ hS₀ hc' hc (h0.trans hc₀.symm)
  refine ⟨ε * σ, ?_⟩
  intro W V B H P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ D v₀ ν φ hφ x y
    hB hv₀ hν hx hxy
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ W
  have h1 := hε W V B H P τ D v₀ ν φ hφ x y hr Real.arctan_strictMono hπ hB hv₀ hν hx hxy
  have h2 := hσ W x y hxy
  refine h1.trans ((congrArg (fun u => (ε * D.M.det : ℤ) • hφ.push u) h2).trans ?_)
  rw [map_zsmul, smul_smul, Units.val_mul, mul_right_comm]

end KTheory
