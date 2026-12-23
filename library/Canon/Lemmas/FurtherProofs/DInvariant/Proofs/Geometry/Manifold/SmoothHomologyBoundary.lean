import Canon.Lemmas.Manifold.InwardSpeed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Smooth homology of compact manifolds with boundary

A compact manifold with boundary is pushed by a smooth homotopy into its interior, which is a
smooth retract of an open set of a Euclidean space.  So every singular cycle is homologous to a
smooth one, and a smooth cycle of degree two or three that bounds a singular chain bounds a
smooth one.

## Main results

* `FurtherProofs.DInvariant.Manifold.exists_homotopy_interior`: the homotopy into the interior.
-/

open scoped Manifold ContDiff Topology

open Set TopologicalSpace

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]

variable (n X) in
/-- The interior of a manifold with boundary, as an open set. -/
def interiorOpens : Opens X :=
  ⟨(𝓡∂ n).interior X, (𝓡∂ n).isOpen_interior (n := ∞) (by simp)⟩

/-- A compact manifold with boundary has a smooth homotopy from the identity to a map into the
interior. -/
theorem exists_homotopy_interior [T2Space X] [CompactSpace X] :
    ∃ (G : ℝ × X → X) (φ : X → interiorOpens n X),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ G ∧ ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ φ ∧
      (∀ x, G (0, x) = x) ∧ ∀ x, G (1, x) = φ x := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨi, -⟩ := exists_contMDiff_normalSpeed_pos (n := n) (M := X)
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ 1) ∞ fun p : ℝ × X => halfLineMk (p.1 * p.1) :=
    contMDiff_halfLineMk_comp ((contDiff_id.mul contDiff_id).contMDiff.comp contMDiff_fst)
      fun p => mul_self_nonneg p.1
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞
      fun p : ℝ × X => Ψ (halfLineMk (p.1 * p.1), p.2) := hΨ.comp (ht.prodMk contMDiff_snd)
  have h1 : ∀ x, Ψ (halfLineMk ((1 : ℝ) * 1), x) ∈ interiorOpens n X := fun x =>
    hΨi _ x (by rw [halfLineCoord_mk_of_nonneg (by norm_num)]; norm_num)
  refine ⟨_, fun x => ⟨_, h1 x⟩, hG, fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 ?_,
    fun x => ?_, fun x => rfl⟩
  · exact hG.contMDiffAt.comp x (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  · show Ψ (halfLineMk ((0 : ℝ) * 0), x) = x
    rw [mul_zero, hΨ0]

end FurtherProofs.DInvariant.Manifold
