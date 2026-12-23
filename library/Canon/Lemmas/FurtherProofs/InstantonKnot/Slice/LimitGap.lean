/-
Connections with irreducible limits have a gap.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Laplacian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClassGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.EndGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Connections with irreducible limits

Let all components of a four-manifold have ends.  The covariant derivative of a connection with
irreducible limits bounds test sections in `L²`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_hasGap`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **Connections with irreducible limits have a gap.** -/
theorem exists_hasGap (W : F.Ends N ε)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {x : ∀ k, (N k).CriticalClass}
    (hx : ∀ k B, (⟦B⟧ : (N k).CriticalClass) = x k → (N k).bundle.IsIrreducible B.1)
    {A : M → FormSpace} (hA : F.IsConnection A) (hAx : A ∈ W.withLimits x) : ∃ C, F.HasGap A C := by
  obtain ⟨A₀, R, hA₀, ⟨u, hu, huA⟩, hc⟩ := hAx
  choose B hB hAB using hc
  have h := W.isEndSystem
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ
  obtain ⟨δ, hδ, h1⟩ := h.exists_hasGap_of_near (fun t U hU hne => h.exists_lt hU (hW U hU hne) t)
    (fun k => (W.endAt k).isIdentification) (𝓧 := fun k => {(B k).1}) (fun k => finite_singleton _)
    fun k y hy => by
      rw [mem_singleton_iff.1 hy]
      exact ⟨(B k).2.1, fun φ hφ => hx k _ (hB k) φ hφ.isSmooth hφ.re_eq_zero⟩
  obtain ⟨C, hC⟩ := h1 R
  have h2 : F.HasGap A₀ C := hC A₀ hA₀ fun k s hs => by
    refine ⟨_, rfl, 1, one_mem _, fun y => (le_of_eq (norm_eq_zero.2 (sub_eq_zero.2 ?_))).trans
      δ.coe_nonneg⟩
    exact (congrFun (gaugeTransform_one _) y).trans (PiLp.ext fun j =>
      congrArg (fun a : FormSpace => a j.succ) (hAB k s y hs))
  obtain ⟨C', hC'⟩ := h2.exists_hasGap hS h.isExhaustion (fun U hU hne =>
    h.volume_eq_top hU (hW U hU hne)) hA₀ (hA.gaugeTransform hu) huA.memLp_four
  obtain ⟨v, hv, hvA⟩ := IsGaugeEquivalent.symm (F := F) (A := A) ⟨u, hu, rfl⟩
  exact ⟨C', hvA ▸ hC'.gaugeTransform hv⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
