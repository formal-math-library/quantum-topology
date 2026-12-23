/-
Every linked ball has a chart off its link.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartPaths

/-!
# Charts exist

Finitely many smooth closed curves do not fill the boundary sphere, and the rotated projection
from a point off them is a chart of the linked ball.

## Main results

* `FloerLinks.Ball.nonempty_linkChart`: every linked ball has a chart.
-/

open scoped Manifold ContDiff Topology
open Module Metric Set Manifold Function

noncomputable section

namespace FloerLinks.Ball

open FoamCat

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Finitely many smooth closed curves leave a point of the sphere free. -/
theorem nonempty_compl_curves {n : ℕ}
    (γ : Fin n → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i)) {c : ℝ} (hc : 0 < c)
    (hp : ∀ i, Function.Periodic (γ i) c) : (⋃ i, range (γ i))ᶜ.Nonempty := by
  induction n with
  | zero => exact ⟨⟨EuclideanSpace.single 3 1, by simp⟩, by simp⟩
  | succ n ih =>
    obtain ⟨hUo, hU⟩ := isPreconnected_compl_curves (fun i => γ i.succ) (fun i => hγ i.succ) hc
      fun i => hp i.succ
    refine ((Manifold.isPreconnected_sdiff_of_image (J := 𝓘(ℝ)) (I := 𝓡 3) (by simp) hUo hU
      (fun x _ => BoundarylessManifold.isInteriorPoint) ((hγ 0).of_le (by simp))
      fun y hy => hy.1).2 (ih (fun i => γ i.succ) (fun i => hγ i.succ) fun i => hp i.succ)).mono ?_
    rintro y ⟨hy, hy0⟩ hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact i.cases (fun h => hy0 h) (fun j h => hy (mem_iUnion.2 ⟨j, h⟩)) hi

/-- **Every linked ball has a chart.** -/
theorem nonempty_linkChart (X : BallLink) : Nonempty (LinkChart X) := by
  obtain ⟨φ, h⟩ := X.exists_parametrization'
  have hlink : ∀ i, ∀ t, X.link i t ∈ (𝓡∂ 4).boundary X.space := fun i t =>
    X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)
  choose γ hγ hγe using fun i => exists_lift h (X.link.contMDiff i) (hlink i)
  have hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi) := fun i t =>
    (sphereEmbedding h).2.1.injective (by
      show φ (γ i (t + 2 * Real.pi) : EuclideanSpace ℝ (Fin 4)) =
        φ (γ i t : EuclideanSpace ℝ (Fin 4))
      rw [hγe, hγe, X.link.periodic i t])
  obtain ⟨v, hv⟩ := nonempty_compl_curves γ hγ Real.two_pi_pos hper
  have hoff : φ (poleRot v (EuclideanSpace.single 3 1)) ∉ X.link.carrier := fun hm => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
    refine hv (mem_iUnion.2 ⟨i, s, (sphereEmbedding h).2.1.injective ?_⟩)
    show φ (γ i s : EuclideanSpace ℝ (Fin 4)) = φ (v : EuclideanSpace ℝ (Fin 4))
    rw [hγe, hs, poleRot_pole]
  obtain ⟨c, -, -⟩ := exists_linkChart X _ _ (isChart_rotatedChart h (det_poleRot v) hoff)
  exact ⟨c⟩

end FloerLinks.Ball

end
