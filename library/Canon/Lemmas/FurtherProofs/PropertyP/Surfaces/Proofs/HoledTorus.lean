/-
A torus with a hole in every closed surface of positive genus.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Surface.SmoothClassification

/-!
# A torus in a surface

A closed oriented surface of positive genus is diffeomorphic to a Riemann surface which is a sewing
of flat tori, so it contains a torus with a hole.

## Main results

* `FurtherProofs.PropertyP.exists_isHoledTorus`
-/

open Metric BoundaryCoordinates HeegaardFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- There is a closed Riemann surface with a torus with a hole, of every positive genus. -/
theorem exists_riemannSurface_isHoledTorus (k : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (p : ℂ → X), Surface.IsOfType X (k + 1) 0 0 ∧ IsHoledTorus 𝓘(ℝ, ℂ) p := by
  have hT : Surface.IsOfType AngleTorus 1 0 0 := Surface.isOfType_torus
  induction k with
  | zero =>
    exact ⟨AngleTorus, _, _, inferInstance, torusMap, hT, fun z _ =>
      isLocalDiffeomorphAt_symm_torusMap (L := .refl AngleTorus) (fun p => by simp) (by simp),
      fun _ _ _ _ => torusMap_eq_iff⟩
  | succ k ih =>
    obtain ⟨Y, _, _, _, p, hY, -⟩ := ih
    obtain ⟨d, -, hd, -⟩ := FloerAnalysis.Stab.exists_coordinates isOpen_univ (Set.mem_univ (p 0))
    refine ⟨ConformalSewing originCoordinates 0 d 0, _, _, inferInstance, _, ?_,
      isHoledTorus_toLeft_symm (hd.symm ▸ ball_subset_ball (by norm_num))⟩
    rw [add_comm]
    exact FloerAnalysis.Stab.isOfType_conformalSewing hT hY originCoordinates 0 d 0

/-- **A closed surface of positive genus contains a torus with a hole.** -/
theorem exists_isHoledTorus {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {k : ℕ} (hS : Surface.IsOfType S (k + 1) 0 0) :
    ∃ p : ℂ → S, IsHoledTorus (𝓡 2) p := by
  obtain ⟨X, _, _, _, p, hX, hp⟩ := exists_riemannSurface_isHoledTorus k
  have := hX.compactSpace
  obtain ⟨oX⟩ := StableMappingClass.Moduli.exists_orientation_real X
  obtain ⟨Y, _, _, _, oY, Ψ, -⟩ := oX.exists_overEuclidean Complex.finrank_real_complex
  obtain ⟨e, -⟩ := Surface.exists_diffeomorph_of_isOfType oY o (hX.of_homeomorph Ψ.toHomeomorph) hS
  exact ⟨_, hp.comp_diffeomorph (Ψ.trans e)⟩

end FurtherProofs.PropertyP
