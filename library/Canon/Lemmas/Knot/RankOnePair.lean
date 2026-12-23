/-
A compact 4-manifold with a relative second cohomology of rank one.
-/
import Canon.Lemmas.Manifold3.Quadric.Signature
import Canon.Lemmas.Manifold3.Quadric.Bordism
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.Bordism.Lagrangian
import Mathlib.Analysis.Complex.Basic

/-!
# A pair whose relative second cohomology has rank one

* `Knot.RankOnePair.exists_manifold`: a compact oriented 4-manifold, the disc bundle of the
  quadric, with a cycle `g` that rationally spans the relative 2-cycles and a relative real
  cocycle of cup square `-2` on a fundamental cycle.
* `Knot.RankOnePair.exists_coboundary_eq`: in such a pair, a relative cocycle with values in a
  complex vector space which vanishes on `g` is the coboundary of a relative cochain.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Knot

namespace RankOnePair

/-- There is a compact oriented 4-manifold with a fundamental cycle, a 2-cycle that rationally
spans the relative 2-cycles and a relative cocycle whose cup square is `-2`. -/
theorem exists_manifold :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W 4)
      (g : singularChain W 2) (κ : singularCochain W ℝ 2),
      T2Space W ∧ CompactSpace W ∧ Manifold.IsFundamentalCycle oW z ∧
      singularChainBoundary W 2 g = 0 ∧
      (∀ c : singularChain W 2,
        singularChainBoundary W 2 c ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 1 →
          ∃ n k : ℤ, n ≠ 0 ∧ HomologousRel ((𝓡∂ 4).boundary W) (n • c) (k • g)) ∧
      κ ∈ relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2 ∧
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 κ κ) z = -2 := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Manifold3.Quadric.exists_bordism
  obtain ⟨g, hg, hgen⟩ := Manifold3.Quadric.exists_zsmul_homologousRel W j hj.continuous hinj hr
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨κ, hκ⟩ := Manifold3.Quadric.exists_relativeCocycle_cup_eq W j hj hinj hr ho hint
    (z := z) hz
  exact ⟨W.carrier, inferInstance, inferInstance, inferInstance, W.orientation, z, g, κ.1,
    inferInstance, inferInstance, hz, hg, hgen, κ.2, hκ⟩

variable {X : Type} [TopologicalSpace X] {S : Set X} {A : Type} [AddCommGroup A] [Module ℂ A]

/-- A relative 2-cocycle with values in a complex vector space which vanishes on a cycle that
rationally spans the relative 2-cycles is the coboundary of a relative cochain. -/
theorem exists_coboundary_eq {g : singularChain X 2}
    (hgen : ∀ c : singularChain X 2, singularChainBoundary X 2 c ∈ singularChainsIn X S 1 →
      ∃ n k : ℤ, n ≠ 0 ∧ HomologousRel S (n • c) (k • g))
    {θ : singularCochain X A 2} (hθ : θ ∈ relativeCocycles ℤ X A S 2)
    (h0 : Finsupp.linearCombination ℤ θ g = 0) :
    ∃ η ∈ relativeCochains ℤ X A S 1, singularCoboundary ℤ X A 1 η = θ := by
  let hdiv : DivisibleBy A ℤ :=
    { div := fun a n => (n : ℂ)⁻¹ • a
      div_zero := fun a => by simp
      div_cancel := fun {n} a hn => by
        rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hn),
          one_smul] }
  have hA : Module.Baer ℤ A := Module.Baer.of_divisible A
  obtain ⟨hθ1, hθ2⟩ := Submodule.mem_inf.1 hθ
  have hθ1' : IsVanishingOn θ S := fun σ hσ => (mem_relativeCochains_iff_forall.1 hθ1) σ hσ
  obtain ⟨η, hη, hδ⟩ := exists_isVanishingOn_coboundary_eq (R := ℤ) hA (m := 1) (φ := θ)
    (S := S) fun c hc => by
      have hc' : singularChainBoundary X 2 c ∈ singularChainsIn X S 1 := hc
      obtain ⟨n, k, hn, w, u, hu, hw⟩ := hgen c hc'
      have h := linearCombination_singularCoboundary_eq (R := ℤ) 2 θ w
      rw [LinearMap.mem_ker.1 hθ2, hw, map_sub, map_sub, map_zsmul, map_zsmul, h0,
        hθ1'.linearCombination_eq_zero hu, smul_zero, sub_zero, zero_sub] at h
      simp only [Finsupp.linearCombination_apply, Pi.zero_apply, smul_zero, Finsupp.sum,
        Finset.sum_const_zero] at h
      have h' : n • Finsupp.linearCombination ℤ θ c = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact neg_eq_zero.1 h.symm
      rw [← Int.cast_smul_eq_zsmul ℂ] at h'
      exact (smul_eq_zero.1 h').resolve_left (Int.cast_ne_zero.2 hn)
  exact ⟨η, mem_relativeCochains_iff_forall.2 hη, hδ⟩

end RankOnePair

end Knot
