/-
Stable diffeomorphism is an equivalence relation on connected bordisms.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Neck
import Canon.Bordism.StablyDiffeomorphic.Proofs.DiscTheorem
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryMap
import Canon.Lemmas.Bordism.SphereProductSum
import Canon.Lemmas.Bordism.StableInvariance.SumUnique
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Stabilisation by copies of `S² × S²`

On connected bordisms with an interior point, stabilisations exist and add up.

## Main results

* `HandleCalculus.exists_stabilisation`, `HandleCalculus.stabilisation_add`: existence and
  additivity.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open BordismB

variable {A B : ClosedOrientedManifold 3} {W W' W'' U V V' : BordismB A B} {m n : ℕ}

/-- A closed manifold diffeomorphic to `S² × S²` is connected. -/
theorem connectedSpace_of_sphereProduct
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ConnectedSpace S.carrier := by
  have := connectedSpace_sphereTwo
  exact ψ.toHomeomorph.symm.surjective.connectedSpace ψ.toHomeomorph.symm.continuous

/-- Stabilisations add up. -/
theorem stabilisation_add :
    ∀ {n : ℕ} {W U V : BordismB A B}, IsStabilisation m W U → IsStabilisation n U V →
      IsStabilisation (m + n) W V
  | 0, _, _, _, h, h' => h.of_equiv_right h'
  | _ + 1, _, _, _, h, ⟨X, hX, hs⟩ => ⟨X, stabilisation_add h hX, hs⟩

/-- An interior point of a bordism with an interior sum: the centre of the first ball goes to
one. -/
theorem exists_isInteriorPoint_of_sphereProductSum (h : IsSphereProductSum W W') :
    ∃ x : W'.carrier, (𝓡∂ 4).IsInteriorPoint x := by
  obtain ⟨S, ψ, -, hs⟩ := h
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
  have hne := fun e => hv (hd.left_inj e)
  exact ⟨j₁ (i₁ (EuclideanSpace.single 0 1)), ((hd.smooth₁ ⟨_, hne⟩).isInteriorPoint_iff
    (by simp)).1 (((hd.left _).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint)⟩

/-- **Stabilisations exist.** -/
theorem exists_stabilisation {x : W.carrier} (hx : (𝓡∂ 4).IsInteriorPoint x) :
    ∀ n, ∃ V, IsStabilisation n W V ∧ ∃ y : V.carrier, (𝓡∂ 4).IsInteriorPoint y
  | 0 => ⟨W, BordismB.Equiv.refl W, x, hx⟩
  | n + 1 => by
    obtain ⟨V, hV, y, hy⟩ := exists_stabilisation hx n
    obtain ⟨U, hU⟩ := exists_isSphereProductSum V hy
    exact ⟨U, ⟨V, hV, hU⟩, exists_isInteriorPoint_of_sphereProductSum hU⟩

/-- A nonempty bordism has an interior point. -/
theorem exists_isInteriorPoint (W : BordismB A B) [Nonempty W.carrier] :
    ∃ x : W.carrier, (𝓡∂ 4).IsInteriorPoint x :=
  ((𝓡∂ 4).dense_interior (M := W.carrier)).nonempty

end HandleCalculus
