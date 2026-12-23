/-
The first Chern class of the structure of a generator on a periodic domain.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.FloerAnalysis.SpinClass.BallIndependence
import Canon.Lemmas.FloerAnalysis.SpinPairing.TuplePairing
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The first Chern class of the structure of a generator

On a diagram with analytic data the first Chern class of the structure `s_z(x)` pairs with a
periodic domain to its Euler measure plus twice its point measure at `x` (Ozsváth and Szabó,
*Holomorphic disks and three-manifold invariants: properties and applications*,
Proposition 7.5).  The numbering of the points of `x` is free, and the manifold is given with a
positive frame.

## Main results

* `FurtherNotions.GeneratorPairing.exists_hasChernPairing`
-/

open scoped Manifold ContDiff
open Set Function Module HeegaardFloer FloerAnalysis

namespace FurtherNotions.GeneratorPairing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (q : M) → TangentSpace (𝓡 3) q}

/-- **The first Chern class of the structure of a generator** on a periodic domain is the Euler
measure of the domain plus twice its point measure at the generator. -/
theorem exists_hasChernPairing (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ q, ((he.toBasisAt (mem_univ q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun q)
    (D : AnalyticDiagram o) {x : D.Generator} {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hpx : SymmetricProductSpace.mk p = x.1) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hp : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ p) s)
    {P : D.Surface → ℤ} (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} P) :
    ∃ k : ℤ, HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s k ∧
      (k : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) P +
        2 * pointMeasure (range ∘ D.lower) (range ∘ D.upper) P x.1 := by
  have hι := D.isDiagram.complexStructure
  obtain ⟨ha, hb, hab⟩ :=
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
      fun _ _ => ⟨rfl, rfl⟩
  have hsm : ∀ {c : Circle → D.Surface},
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ c) →
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun h =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hι.isEmbedding
      hι.contMDiff hι.injective_mfderiv (fun _ => rfl) h).1
  obtain ⟨⟨q, hq, hqx⟩, r, hr, hrx⟩ := x.2
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqx.trans hpx.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r q).1 (hrx.trans hqx.symm)
  obtain ⟨w, hw, v, hv, ⟨B₀, B, γ₀, γ, hB₀, hB, hd, hd', hγ₀, hγ, hvw⟩, hvs⟩ :=
    SpinBalls.isGeneratorSpinClass_iff.1 hp
  have hball : SpinBalls.IsBallChange w (D.inclusion D.basepoint) (D.inclusion ∘ q) v := by
    rw [show q = p ∘ π.symm from funext fun k => by simp [hπ]]
    exact ⟨B₀, B ∘ π.symm, γ₀, γ ∘ π.symm, hB₀, fun k => hB _, fun k => hd _,
      fun k l hkl => hd' (π.symm.injective.ne hkl), hγ₀, fun k => hγ _, fun y hy => hvw y (by
        simpa only [comp_apply, π.symm.surjective.iUnion_comp fun k => B k] using hy)⟩
  obtain ⟨k, hk, hke⟩ := SpinPairing.exists_hasChernPairing_tuple (n := D.genus)
    D.isDiagram.isPointed he ho hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb
    hab (fun i => hsm (D.isDiagram.lower_isSmoothEmbedding i))
    (fun i => hsm (D.isDiagram.upper_isSmoothEmbedding i)) hw τ hq
    (fun k => by simpa [hτ] using hr (τ k)) hv hball hP
  exact ⟨k, hvs ▸ hk, by rw [hke, ← hqx, IND.pointMeasure_mk]⟩

end FurtherNotions.GeneratorPairing
