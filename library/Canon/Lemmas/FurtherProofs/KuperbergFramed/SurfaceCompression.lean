/-
A homotopy which compresses a ball of a chart to the disc in a surface.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The compression of a ball to a disc

In a chart which straightens a surface, the unit ball is compressed to the disc in which it meets
the surface. The points of the surface rest, and so do the points far from the ball.

## Main results

* `FurtherProofs.KuperbergFramed.exists_compression`: the homotopy.
-/

open Set Kuperberg Manifold
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The unit ball of a chart is compressed to the disc** in which it meets the surface. -/
theorem exists_compression (hχ : IsSurfaceChart o h χ) :
    ∃ c : ℝ × M → M, Continuous c ∧ (∀ p, c (0, p) = p) ∧ (∀ s p, h p = 0 → c (s, p) = p) ∧
      ∀ s v, ‖v‖ ≤ 1 → c (s, χ v) = χ (v - (s * v 2) • EuclideanSpace.single 2 1) := by
  obtain ⟨hs, hi, ho, hh⟩ := hχ
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := ho.isLocalDiffeomorph hs
  have hinv := Function.leftInverse_invFun hi
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    z.2 - (z.1 * b z.2 * z.2 2) • EuclideanSpace.single 2 1
  have hf : ContDiff ℝ ∞ f := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => b z.2 :=
      b.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
    exact contDiff_snd.sub (((contDiff_fst.mul h1).mul h2).smul contDiff_const)
  have hc := contMDiff_implant (V := ℝ) hs hloc.isOpen_range hinv
    (fun x hx => contMDiffAt_invFun_of_isLocalDiffeomorph hloc hi hx)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) hf fun s v hv => by
      have : b v = 0 := b.zero_of_le_dist (not_le.1 hv).le
      simp [f, this]
  have hcχ (s v) : implant χ (Function.invFun χ) (fun q => f (s, q)) (χ v) = χ (f (s, v)) :=
    implant_apply hinv _ v
  refine ⟨_, hc.continuous, fun p => ?_, fun s p hp => ?_, fun s v hv => ?_⟩
  · by_cases hp : p ∈ range χ
    · obtain ⟨v, rfl⟩ := hp
      rw [hcχ]
      simp [f]
    · exact implant_of_notMem _ hp
  · by_cases hp' : p ∈ range χ
    · obtain ⟨v, rfl⟩ := hp'
      have : v 2 = 0 := by rwa [← sign_eq_zero_iff, ← hh, sign_eq_zero_iff]
      rw [hcχ]
      simp [f, this]
    · exact implant_of_notMem _ hp'
  · have : b v = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv)
    rw [hcχ]
    simp [f, this]

end FurtherProofs.KuperbergFramed
