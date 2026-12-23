/-
Stages at sides have analytic diagrams over them.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.SideDiagrams

/-!
# Analytic diagrams over stages

A stage at a side is a smooth diagram on the middle surface of the side, carried to the surface of
the stage.  So it has a diagram with analytic data over it.  When the stage is admissible and
strongly admissible for a class, so is this diagram.

## Main results

* `FloerAnalysis.MOV.Stage.exists_isSmoothDiagram`: the smooth diagram.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3}

/-- The number of circles of a stage. -/
theorem d_eq_genus_add_one_sub_one (A : Stage M) : A.diagram.d = A.diagram.genus + 1 - 1 := by
  rw [← A.diagram.genus_add_k_sub_one, A.k_eq_one]

/-- A pointed diagram with one basepoint is one over `Fin 1`. -/
private theorem isPointed_one {X : Type} [TopologicalSpace X] [T2Space X] {H H' : Set X} {g k : ℕ}
    (hk : k = 1) {a b : Fin (g + k - 1) → Circle → X} {w : Fin k → X}
    (h : Manifold3.IsPointedHeegaardDiagram g k H H' a b w) :
    Manifold3.IsPointedHeegaardDiagram g 1 H H' (fun i => a (Fin.cast (by rw [hk]) i))
      (fun i => b (Fin.cast (by rw [hk]) i)) (fun m => w (Fin.cast hk.symm m)) := by
  subst hk
  exact h

/-- **A stage at a side is a smooth diagram** with the closure of the side as lower handlebody. -/
theorem exists_isSmoothDiagram (A : Stage M) (hA : IsSide A.side) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (oX : _root_.Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M.carrier)
      (d : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X),
      (∀ x, C (d x, 0) = A.map x) ∧
      Diag.IsSmoothDiagram (_root_.Manifold.Orientation.ofOther M.orientation) A.diagram.genus 1 oX
        C
        (closure A.side) A.sideᶜ
        (fun i => d ∘ A.diagram.lower (Fin.cast A.d_eq_genus_add_one_sub_one.symm i))
        (fun i => d ∘ A.diagram.upper (Fin.cast A.d_eq_genus_add_one_sub_one.symm i))
        (fun _ => d (A.diagram.w (Fin.cast A.k_eq_one.symm 0))) := by
  have hc := A.isComplexHeegaardDiagram hA
  obtain ⟨N, hN⟩ := hA
  obtain ⟨d, C, hC, hinj, hlow, hclosed, hlev⟩ := A.placed.exists_sideCollar hN
  have : ConnectedSpace N.middle.surface.carrier := N.middle.connectedSpace
  obtain ⟨oX, hoX⟩ := Diag.exists_orientation_preserves_collar
    (_root_.Manifold.Orientation.ofOther N.middle.surface.orientation)
    (_root_.Manifold.Orientation.ofOther M.orientation) hC
  have hle : ∀ γ : Circle → A.diagram.Surface, (Diag.level C ∘ (d ∘ γ)) = A.map ∘ γ :=
    fun γ => funext fun u => hlev _
  refine ⟨N.middle.surface.carrier, inferInstance, inferInstance, inferInstance, oX, C, d, hlev,
    { isOfType := _root_.Surface.IsOfType.of_homeomorph A.diagram.isOfType d.toHomeomorph
      isLocalDiffeomorph := hC
      injective := hinj
      preserves := hoX
      mem_fst_iff := hclosed
      mem_snd_iff := fun p t => (not_congr (hlow p t)).trans not_lt
      range_eq := ?_
      lower_isSmoothEmbedding := fun i =>
        Surgery.isSmoothEmbedding_symm_comp d (A.diagram.lower_isSmoothEmbedding _)
      upper_isSmoothEmbedding := fun i =>
        Surgery.isSmoothEmbedding_symm_comp d (A.diagram.upper_isSmoothEmbedding _)
      exists_chart := fun i j s t hst => ?_
      isPointed := ?_ }⟩
  · rw [show Diag.level C = (A.map ∘ d.symm) from funext fun p =>
        (congrArg (Diag.level C) (d.apply_symm_apply p).symm).trans (hlev _),
      range_comp, (show Surjective d.symm from d.symm.surjective).range_eq, image_univ,
        A.placed.range_eq,
      A.isOpen_side.frontier_eq]
    rfl
  · have hback : ∀ γ : Circle → A.diagram.Surface, d.symm ∘ d ∘ γ = γ := fun γ =>
      funext fun u => d.symm_apply_apply _
    exact Surgery.exists_axesChart_of_velocity d
      (Surgery.isSmoothEmbedding_symm_comp d (A.diagram.lower_isSmoothEmbedding _))
      (Surgery.isSmoothEmbedding_symm_comp d (A.diagram.upper_isSmoothEmbedding _)) hst
      (by rw [hback, hback]; exact A.diagram.crosses _ _ _ _ (d.injective hst))
  · have h := isPointed_one A.k_eq_one hc.isPointed
    simp only [hle]
    have hw : (Diag.level C ∘ fun _ : Fin 1 => d (A.diagram.w (Fin.cast A.k_eq_one.symm 0))) =
        fun m => (A.map ∘ A.diagram.w) (Fin.cast A.k_eq_one.symm m) := funext fun m => by
      rw [Subsingleton.elim m 0]
      exact hlev _
    rw [hw]
    exact h

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

end
