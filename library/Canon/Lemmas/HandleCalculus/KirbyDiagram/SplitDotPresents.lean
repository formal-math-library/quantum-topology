/-
Diagrams with a split dotted circle do not present simply connected manifolds.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.SplitDot
import Canon.HandleCalculus.KirbyDiagram
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Diagrams with a dotted circle split from the framed ones

* `HandleCalculus.KirbyDiagram.Presents.not_simplyConnectedSpace`: if each framed circle bounds a
  disc off a dotted one, a presented manifold is not simply connected.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.KirbyDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W}

/-- If every circle without a dot bounds a disc that misses the dotted circle `i₀`, a manifold
that the diagram presents is not simply connected. -/
theorem Presents.not_simplyConnectedSpace {D : KirbyDiagram} (h : D.Presents W o)
    [LocallyPathConnectedSpace W] {i₀ : Fin D.numComponents} (hi₀ : i₀ ∈ D.dotted)
    (hdisc : ∀ j ∉ D.dotted, ∃ δ : C(closedBall (0 : ℂ) 1,
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ θ : ℝ, δ ⟨Circle.exp θ, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ =
        D.link.toLink j θ) ∧ ∀ z t, δ z ≠ D.link.toLink i₀ t) :
    ¬ SimplyConnectedSpace W := by
  obtain ⟨D', ⟨e, ε, hiso, -, hdot⟩, hD'⟩ := h
  obtain ⟨ψ, -, -, hψ⟩ := hiso.exists_diffeomorph_family_sphere
  refine hD'.not_simplyConnectedSpace (i₀ := e.symm i₀)
    ((hdot _).2 (by rwa [e.apply_symm_apply])) fun j hj => ?_
  obtain ⟨δ, hδ, hmiss⟩ := hdisc (e j) (fun h' => hj ((hdot j).2 h'))
  have hψj : ∀ i t, D'.link.toLink i t = ψ 1 (D.link.toLink (e i) (Knot.Link.flip (ε i) t)) :=
    fun i t => (hψ i t).symm
  have hτ : ∀ z : closedBall (0 : ℂ) 1,
      (bif ε j then (starRingEnd ℂ) z else (z : ℂ)) ∈ closedBall (0 : ℂ) 1 := fun z => by
    refine mem_closedBall_zero_iff.2 ?_
    cases ε j <;> simp [mem_closedBall_zero_iff.1 z.2]
  let τ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨_, hτ z⟩, Continuous.subtype_mk (by cases ε j <;> simp <;> fun_prop) hτ⟩
  refine ⟨(⟨ψ 1, (ψ 1).continuous⟩ : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, _)).comp (δ.comp τ),
    fun θ => ?_, fun z t ht => ?_⟩
  · rw [hψj, ← hδ (Knot.Link.flip (ε j) θ)]
    refine congrArg (ψ 1) (congrArg δ (Subtype.ext ?_))
    show (bif ε j then (starRingEnd ℂ) (Circle.exp θ : ℂ) else (Circle.exp θ : ℂ)) = _
    cases ε j
    · rfl
    · rw [Knot.Link.flip_true, Circle.exp_neg, Circle.coe_inv_eq_conj]
      rfl
  · rw [hψj, e.apply_symm_apply] at ht
    exact hmiss _ _ ((ψ 1).injective ht)

end HandleCalculus.KirbyDiagram
