/-
Pairs of vectors on the meridian discs of the new solid tori in a 4-manifold.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Frame
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SlicePair

/-!
# Pairs of vectors on the meridian discs

Let a manifold obtained by surgery be mapped to the boundary of a 4-manifold, and let `v` be a
positive normal of an almost complex structure.  On a meridian disc of a new solid torus the images
of `v` and of an independent field are independent over the structure.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_discPairs`
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module FloerAnalysis Canon Canon.Link.IsSurgeryGluing
  FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {S : AlmostComplexPair oW}
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {j : M → W}

/-- The image of a positive normal and that of an independent vector are independent over the
structure. -/
theorem linearIndependent_of_isPositiveNormal (hj : ∀ y, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j y))
    {v : ∀ y : M, TangentSpace (𝓡 3) y} (hv : IsPositiveNormal o j S.J v) {y : M}
    (hy : j y ∉ S.punctures) {w : TangentSpace (𝓡 3) y} (hw : LinearIndependent ℝ ![v y, w]) :
    LinearIndependent ℝ ![mfderiv (𝓡 3) (𝓡∂ 4) j y (v y),
      S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (v y)), mfderiv (𝓡 3) (𝓡∂ 4) j y w,
      S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y w)] := by
  refine linearIndependent_quadruple
    (J := (S.J (j y) : TangentSpace (𝓡∂ 4) (j y) →ₗ[ℝ] TangentSpace (𝓡∂ 4) (j y)))
    (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ hy).1 (fun h => ?_) fun a b h => ?_
  · exact hw.ne_zero 0 (hj y (h.trans (map_zero _).symm))
  · rcases eq_or_ne b 0 with rfl | hb
    · refine absurd (LinearIndependent.pair_iff.1 hw a (-1) ?_).2 (by norm_num)
      refine hj y ?_
      rw [map_add, map_smul, map_smul, map_zero, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
      simpa using h
    · refine (hv y).1 (b⁻¹ • (w - a • v y)) ?_
      rw [map_smul, map_sub, map_smul, eq_inv_smul_iff₀ hb, eq_sub_iff_add_eq']
      exact h

variable {oM : ManifoldOrientation (𝓡 3) M} {L : Canon.Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- **Pairs of vectors on the meridian discs.** -/
theorem exists_discPairs (g : L.IsSurgeryGluing oM τ ψ σ) (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    (hj : ∀ y, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j y)) (hS : ∀ y, j y ∉ S.punctures)
    {v : ∀ y : M, TangentSpace (𝓡 3) y}
    (hvc : Continuous fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) M))
    (hv : IsPositiveNormal o j S.J v) (l : Fin L.numComponents) (r : ℝ)
    (e : C(closedBall (0 : ℂ) 1, E3))
    (he : ∀ z : closedBall (0 : ℂ) 1,
      LinearIndependent ℝ ![coordField (σ l) v (0, (r : ℂ) * z), e z]) :
    ∃ s : C(closedBall (0 : ℂ) 1, S.Pairs), (∀ z, s z ∈ S.independentPairs) ∧
      ∀ z : closedBall (0 : ℂ) 1, (s z).1 = ⟨j (σ l (0, (r : ℂ) * z)),
        (mfderiv (𝓡 3) (𝓡∂ 4) j (σ l (0, (r : ℂ) * z)) (v (σ l (0, (r : ℂ) * z))),
          mfderiv (𝓡 3) (𝓡∂ 4) j (σ l (0, (r : ℂ) * z)) (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ l)
            (0, (r : ℂ) * z) (UnknotTube.splitEquiv (e z))))⟩ := by
  let q : closedBall (0 : ℂ) 1 → ℝ × ℂ := fun z => (0, (r : ℂ) * z)
  have hq : Continuous q := by fun_prop
  have hσ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ l) := fun p =>
    (g.solid_localDiffeomorph l p).contMDiffAt
  have h1 := (hjs.continuous_tangentMap (by simp)).comp (hvc.comp (hσ.continuous.comp hq))
  have h2 := (hjs.continuous_tangentMap (by simp)).comp ((hσ.continuous_tangentMap (by simp)).comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
      (hq.prodMk (UnknotTube.splitEquiv.continuous.comp e.continuous))))
  refine ⟨pairSection S (p := fun z => j (σ l (q z)))
    (u := fun z => mfderiv (𝓡 3) (𝓡∂ 4) j (σ l (q z)) (v (σ l (q z))))
    (w := fun z => mfderiv (𝓡 3) (𝓡∂ 4) j (σ l (q z))
      (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ l) (q z) (UnknotTube.splitEquiv (e z))))
    h1 h2 fun z => hS _, fun z => ?_, fun z => rfl⟩
  refine linearIndependent_of_isPositiveNormal hj hv (hS _) (LinearIndependent.pair_iff.2
    fun a b h => LinearIndependent.pair_iff.1 (he z) a b ?_)
  have h3 : differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ l) (q z)
      (UnknotTube.splitEquiv (coordField (σ l) v (q z))) = (v (σ l (q z)) : E3) := by
    rw [coordField, ContinuousLinearEquiv.apply_symm_apply]
    exact g.differential_solid_inverse l (q z) _
  show a • coordField (σ l) v (q z) + b • e z = 0
  refine UnknotTube.splitEquiv.injective ((g.differential_solid_bijective l (q z)).1 ?_)
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h3, map_zero, map_zero]
  exact h

end FurtherNotions.QuadraticCorrection

end
