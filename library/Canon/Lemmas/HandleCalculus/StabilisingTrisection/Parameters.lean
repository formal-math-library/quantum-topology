/-
A trisection diagram of genus one whose parameters are not all equal.
-/
import Canon.Lemmas.HandleCalculus.CrossingSplitting
import Canon.Lemmas.HandleCalculus.KirbyDiagram.BoundaryModel
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Diagram

/-!
# Parameters of genus-one trisection diagrams

Two curves that are the two coordinate circles of the torus are a Heegaard diagram of a simply
connected space, so their parameter is zero.  Thus the parameters `(0, 1, 0)` of the diagram with
two parallel curves cannot be permuted.

## Main results

* `HandleCalculus.Stabilising.k_eq_zero_of_crossing`.
* `HandleCalculus.Stabilising.coord_diagram_curve`: the curves that are coordinate circles.
-/

open Set Metric Trisection
open Manifold (FlatTorus)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Stabilising

/-- A pair of colours whose curves are the coordinate circles of the torus has parameter zero. -/
theorem k_eq_zero_of_crossing {k : ℕ} {α β : Fin 1 → Circle → FlatTorus 2}
    (h : IsDiagramOfSums 1 k α β) {f : FlatTorus 2 → Circle × Circle} (hf : Continuous f)
    (hb : Function.Bijective f) {a b : Circle} (ha : ∀ u, f (α 0 u) = (u, a))
    (hb' : ∀ u, f (β 0 u) = (b, u)) : k = 0 := by
  by_contra hk
  obtain ⟨x, hx⟩ := Model.infinite_fundamentalGroup_frontier (Nat.pos_of_ne_zero hk)
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := h
  let F : FlatTorus 2 ≃ₜ Circle × Circle :=
    hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
  have key : ∀ p q, f p = q → F.symm q = p := fun p q hpq => F.symm_apply_eq.2 hpq.symm
  have : Subsingleton (FundamentalGroup (frontier (model k)) x) :=
    subsingleton_fundamentalGroup_of_crossing hd ⟨j ∘ F.symm, hj.continuous.comp F.symm.continuous⟩
      (by rw [ContinuousMap.coe_mk, range_comp, F.symm.surjective.range_eq, image_univ, hr])
      (hj.injective.comp F.symm.injective) (fun u => congrArg j (key _ _ (ha u)))
      (fun u => congrArg j (key _ _ (hb' u))) x
  exact not_finite (FundamentalGroup (frontier (model k)) x)

/-- The first two curves of the diagram with the parameters `(0, 1, 0)` are the coordinate circles
of the torus. -/
theorem coord_diagram_curve (u : Circle) :
    TorusCurves.coord (diagram.curve 0 (0 : Fin 1) u) = (u, 1) ∧
      TorusCurves.coord (diagram.curve 1 (0 : Fin 1) u) = (1, u) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  simp [diagram, coord_diagramCurve, diagramAngles]

end HandleCalculus.Stabilising

end
