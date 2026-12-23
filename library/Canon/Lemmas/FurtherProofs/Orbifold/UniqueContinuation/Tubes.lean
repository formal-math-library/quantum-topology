/-
Unique continuation along tubes in an orbifold for equations whose terms are not local.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Leaves
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Levels

/-!
# Unique continuation along tubes

On an open set with a time the terms of an equation only see a tube, and there they only see the
part of the tube at the same time.  The part between two times is compact.  A solution which
vanishes off the tube vanishes everywhere if it vanishes at some times.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsSolutionAlong.ae_eq_zero_of_tube`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {n : ℕ} [NeZero n] {T : MetricFrame I X n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {S : X → Set X} {f : X → V}
  {g : X → PiLp 2 fun _ : Fin n => V}

/-- **Unique continuation along a tube** `K` in the open set `N` with the time `t`.  The solution
vanishes off the tube, and the equation only sees the part of the tube at the same time. -/
theorem IsSolutionAlong.ae_eq_zero_of_tube (h : F.IsSolutionAlong F' γ S f g)
    (hF : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) {N K : Set X} {t : X → ℝ} {J : Set ℝ}
    (hN : IsOpen N) (ht : ContMDiffOn I 𝓘(ℝ) ∞ (t ∘ (proj : Cover I X → X)) (proj ⁻¹' N))
    (hdt : ∀ x ∈ N, ∃ i, T.frameDeriv i t x ≠ 0) (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hNJ : MapsTo t N J) (hKN : K ⊆ N)
    (hK : ∀ C ⊆ J, IsCompact C → IsCompact (K ∩ t ⁻¹' C))
    (hS : ∀ x, ∀ y ∈ S x, x ∈ N ∨ y ∈ N → x ∈ K ∧ y ∈ K ∧ t y = t x)
    (hf : ∀ᵐ x ∂T.volume, x ∈ N → x ∉ K → f x = 0) {O : Set ℝ} (hO : IsOpen O)
    (hne : (J ∩ O).Nonempty) (h0 : ∀ᵐ x ∂T.volume, x ∈ N → t x ∈ O → f x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ N → f x = 0 := by
  have := locallyCompactSpace_quotient I X
  obtain ⟨B, hB⟩ := h.exists_integral_le
  refine h.isLocalJet.ae_eq_zero_of_levels hF hγ hN ht hdt hJ hJc hNJ (fun C hCJ hC => ?_) hO hne h0
  have h1 := hK C hCJ hC
  obtain ⟨L, hL, hCL, hLN⟩ := exists_compact_between h1 hN (inter_subset_left.trans hKN)
  obtain ⟨ψ, hψ, hψ1, hψ0, -⟩ := exists_isSmoothFunction_one_nhds I h1.isClosed hCL
  have h2 : tsupport ψ ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (hψ0 x h)) hL.isClosed
  have h3 : HasCompactSupport ψ := .intro hL hψ0
  have h4 (x) (hx : x ∈ K) (hxC : t x ∈ C) : ψ =ᶠ[𝓝 x] fun _ => 1 :=
    hψ1.filter_mono (nhds_le_nhdsSet (mem_inter hx hxC))
  refine ⟨ψ, B, hψ, h3, h2.trans hLN, hf.mono fun x hx hxN hxC hfx =>
    h4 x (by_contra fun h => hfx (hx hxN h)) hxC, fun χ hχ hχC => hB _ ?_ fun x y hy => ?_⟩
  · refine isBoundedCutoff_of_hasCompactSupport T ?_ h3.mul_right
    exact InstantonKnot.MetricBundle.contMDiff_mul_comp (hN.preimage continuous_proj) ht hψ
      ((tsupport_comp_subset_preimage ψ continuous_proj).trans (preimage_mono (h2.trans hLN))) hχ
  · have h5 {x} (hx : x ∉ N) : ψ x = 0 := hψ0 x fun h => hx (hLN h)
    by_cases hxy : x ∈ N ∨ y ∈ N
    · obtain ⟨hx, hy, e⟩ := hS x y hy hxy
      by_cases hxC : t x ∈ C
      · rw [(h4 x hx hxC).self_of_nhds, (h4 y hy (e ▸ hxC)).self_of_nhds, e]
      · rw [e, image_eq_zero_of_notMem_tsupport fun h => hxC (hχC h), mul_zero, mul_zero]
    · rw [not_or] at hxy
      rw [h5 hxy.1, h5 hxy.2, zero_mul, zero_mul]

end FurtherProofs.Orbifold.MetricBundle
