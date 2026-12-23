/-
The cokernel of an operator on a punctured surface is spanned by functions with support in any open
set.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.BanachIndex
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareCokernel
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareSolutions

/-!
# The cokernel

An operator of Cauchy-Riemann type on a connected punctured surface has a cokernel of finite
dimension, which by unique continuation is represented by smooth functions with support in any given
open set.

## Main result

* `FarFloer.Taubes.exists_forall_eq_add_sum`.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]

/-- **The cokernel is represented by functions with support in an open set.** -/
theorem exists_forall_eq_add_sum [ConnectedSpace v.Domain] (hX : IsSurfaceField v σ l X)
    (hT : IsSurfacePotential v σ l T A) (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
    {U : Set v.Domain} (hU : IsOpen U) (hU0 : U.Nonempty) (hUv : U ⊆ v.interior) :
    ∃ (q : ℕ) (Y : Fin q → v.Domain → ℂ),
      (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Y i) ∧ tsupport (Y i) ⊆ U) ∧
      ∀ g ∈ surfaceFields v σ, ∃ f ∈ surfaceFields v σ, ∃ c : Fin q → ℝ,
        ∀ z, surfaceOperator v X T f z + ∑ i, c i • Y i z = g z := by
  obtain ⟨q, Y, hY, h⟩ := hT.exists_forall_surfaceMap_add hX hA hU hU0 hUv
  refine ⟨q, Y, hY, fun g hg => ?_⟩
  obtain ⟨f₀, hf₀, h0⟩ := exists_sub_mem_surfaceTests hX hT (g := g) hg
  set g₀ := g - surfaceOperator v X T f₀
  have hY' (i : Fin q) : Y i ∈ surfaceTests v :=
    ⟨(hY i).1.contMDiffOn, fun p hp => notMem_tsupport_iff_eventuallyEq.1 fun h =>
      hUv ((hY i).2 h) hp⟩
  have h1 := memLp_of_mem_surfaceTests hX h0
  obtain ⟨K, c, hK⟩ := h h1.toLp
  have h2 : g₀ - ∑ i, c i • Y i ∈ surfaceTests v :=
    sub_mem h0 (sum_mem fun i _ => (surfaceTests v).smul_mem _ (hY' i))
  obtain ⟨f₁, hf₁, h3, -⟩ := hT.exists_mem_surfaceFields hX hA
    (surfaceTests_le_surfaceSpace σ h2) (K := K) (by
      filter_upwards [hK, h1.coeFn_toLp] with z h3 h4
      rw [Pi.sub_apply, ← h4, ← h3]
      simp)
  refine ⟨f₀ + f₁, (surfaceSpace v σ).add_mem hf₀ hf₁, c, fun z => ?_⟩
  have h4 := (isLinearMap_surfaceOperator (X := X) (T := T) (W := surfaceSpace v σ)
    fun _ hf => hf.2.1).map_add ⟨f₀, hf₀⟩ ⟨f₁, hf₁⟩
  refine (congrArg (· + _) (congrFun (h4.trans (congrArg _ h3)) z)).trans ?_
  simp [g₀]
  ring

end FarFloer.Taubes
