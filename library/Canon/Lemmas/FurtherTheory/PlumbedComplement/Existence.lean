import Canon.GukovManolescu.PlumbedComplement
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Presentation
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Reparam

/-!
# Existence of plumbed knot complements

A weighted tree has a plumbed knot complement at each of its vertices, in the manifold that the
surgery along the other components gives.  If that is the 3-sphere, every parametrisation of the
knot has a tube that cuts it out.

## Main results

* `FurtherTheory.isPlumbedKnotComplement_iff`: the presentations of the plumbed knot.
* `FurtherTheory.exists_isPlumbedKnotComplement`: the tube of a plumbed knot of the 3-sphere.
* `FurtherTheory.exists_isPlumbedKnotComplement_of_isTree`: the knot complement of a tree.
-/

open Metric Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {s : ℕ} {Γ : Plumbing.Graph (s + 1)} {v₀ : Fin (s + 1)}

/-- The tubes of a plumbed knot complement are those of the presentations of the plumbed knot. -/
theorem isPlumbedKnotComplement_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {K : Link (𝓡 3) M 1} {U : Tube K} :
    IsPlumbedKnotComplement Γ v₀ o U ↔
      ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)) (T : Tube L)
        (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        Γ.IsKnotPresentation v₀ T o φ ∧ ∀ t w, ‖w‖ ≤ 1 → U 0 (t, w) = φ (T v₀ (t, w)) := by
  refine ⟨fun ⟨L, T, φ, hL, hT, hφ, hU⟩ => ?_,
    fun ⟨L, T, φ, h, hU⟩ => ⟨L, T, φ, h.1, h.2.1, h.2.2.2, hU⟩⟩
  obtain ⟨L', T', h, hT'⟩ := exists_isKnotPresentation_of_isSurgeryMap hL hT hφ
  exact ⟨L', T', φ, h, fun t w hw => by rw [hT', hU t w hw]⟩

/-- **Every plumbed knot has a tube that cuts out the plumbed knot complement.** -/
theorem exists_isPlumbedKnotComplement
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Plumbing.IsPlumbedKnot Γ v₀ K) :
    ∃ U : Tube K, IsPlumbedKnotComplement Γ v₀ (Manifold.sphereOrientation 3) U := by
  obtain ⟨L, T, φ, hp, hK⟩ := h
  obtain ⟨K₁, U₁, -, hU₁⟩ := hp.2.2.2.exists_pushedTube hp.2.1 (Fin.succAbove_ne v₀)
  have hK₁ : ∀ t, K₁ 0 t = φ (L v₀ t) := fun t => by rw [← U₁.core, hU₁, T.core]
  obtain ⟨b, θ, hθ, hpos, hper, hKθ⟩ := exists_reparam_of_carrier_eq (K := K) (K' := K₁) (by
    rw [hK, carrier_knot, carrier_knot, ← Set.range_comp]
    exact congrArg Set.range (funext hK₁))
  obtain ⟨L₂, T₂, hp₂, hT₂⟩ := exists_isKnotPresentation_flip hp b
  obtain ⟨L₃, T₃, hp₃, hT₃⟩ := exists_isKnotPresentation_reparam hp₂ hθ hpos hper
  obtain ⟨K₃, U₃, -, hU₃⟩ := hp₃.2.2.2.exists_pushedTube hp₃.2.1 (Fin.succAbove_ne v₀)
  refine ⟨U₃.copy K fun i t => ?_,
    isPlumbedKnotComplement_iff.2 ⟨L₃, T₃, φ, hp₃, fun t w _ => hU₃ 0 (t, w)⟩⟩
  rw [Fin.fin_one_eq_zero i, hKθ, hK₁, ← U₃.core, hU₃, hT₃, hT₂, ← T.core]
  cases b
  · rfl
  · simp [Link.flip]

/-- **Every plumbing tree has a knot complement at every vertex**, in a closed oriented manifold. -/
theorem exists_isPlumbedKnotComplement_of_isTree (hΓ : Γ.graph.IsTree) (v₀ : Fin (s + 1)) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (K : Link (𝓡 3) N.carrier 1) (U : Tube K),
      IsPlumbedKnotComplement Γ v₀ N.orientation U := by
  obtain ⟨N, L, T, φ, h⟩ := exists_isKnotPresentation hΓ v₀
  obtain ⟨K, U, -, hU⟩ := h.2.2.2.exists_pushedTube h.2.1 (Fin.succAbove_ne v₀)
  exact ⟨N, K, U, isPlumbedKnotComplement_iff.2 ⟨L, T, φ, h, fun t w _ => hU 0 (t, w)⟩⟩

end FurtherTheory

end
