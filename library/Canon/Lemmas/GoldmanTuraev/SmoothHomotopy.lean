import Canon.Lemmas.GoldmanTuraev.Geometry.Interior
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smooth homotopies of curves in a planar surface

Two smooth closed curves in the interior of a planar surface that are freely homotopic in the
surface are joined by a smooth homotopy in the interior: a continuous homotopy, made constant near
its ends, is approximated by a smooth map that agrees with it there.

## Main results

* `GoldmanTuraev.exists_contMDiff_homotopy`: the smooth homotopy.
-/

open Metric Set Topology
open scoped Manifold ContDiff

namespace GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n}

/-- **Freely homotopic smooth curves are smoothly homotopic** in the interior of the surface. -/
theorem exists_contMDiff_homotopy (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯)
    (h : interiorClass ⟨α, α.contMDiff.continuous⟩ = interiorClass ⟨β, β.contMDiff.continuous⟩) :
    ∃ F : ℝ × Circle → P.openPart, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ F ∧
      (∀ u ≤ 0, ∀ z, F (u, z) = α z) ∧ ∀ u, 1 ≤ u → ∀ z, F (u, z) = β z := by
  obtain ⟨H⟩ := interiorClass_eq_iff.1 h
  let G : ℝ × Circle → P.openPart := fun p => H (projIcc 0 1 zero_le_one (3 * p.1 - 1), p.2)
  have hG : Continuous G := H.continuous.comp ((continuous_projIcc.comp
    ((continuous_const.mul continuous_fst).sub continuous_const)).prodMk continuous_snd)
  have hα : ∀ u < (1 / 3 : ℝ), ∀ z, G (u, z) = α z := fun u hu z => by
    simp only [G]
    rw [projIcc_of_le_left _ (by linarith)]
    exact H.apply_zero z
  have hβ : ∀ u > (2 / 3 : ℝ), ∀ z, G (u, z) = β z := fun u hu z => by
    simp only [G]
    rw [projIcc_of_right_le _ (by linarith)]
    exact H.apply_one z
  -- the distance to the complement of the interior
  let K : Set (EuclideanSpace ℝ (Fin 2)) := (P.openPart : Set _)ᶜ
  have hK : IsClosed K := P.openPart.isOpen.isClosed_compl
  have hK' : K.Nonempty := ⟨PlanarSurface.circlePoint P.centre P.radius 0, fun h =>
    (mem_ball.1 h.1).ne (PlanarSurface.dist_circlePoint _ _ _ P.radius_pos.le)⟩
  obtain ⟨g, hg, hgS, -⟩ := (continuous_subtype_val.comp hG).exists_contMDiff_approx_and_eqOn
    (𝓘(ℝ, ℝ).prod (𝓡 1)) ⊤ (ε := fun p => infDist (G p).1 K)
    (S := {p | p.1 ≤ 0} ∪ {p | 1 ≤ p.1}) (U := {p | p.1 < 1 / 3} ∪ {p | 2 / 3 < p.1})
    ((continuous_infDist_pt K).comp (continuous_subtype_val.comp hG))
    (fun p => (hK.notMem_iff_infDist_pos hK').1 fun h => h (G p).2)
    ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst))
    (((isOpen_lt continuous_fst continuous_const).union
      (isOpen_lt continuous_const continuous_fst)).mem_nhdsSet.2 (union_subset_union
        (fun p (hp : p.1 ≤ 0) => show p.1 < 1 / 3 by linarith)
        fun p (hp : 1 ≤ p.1) => show 2 / 3 < p.1 by linarith))
    (by
      have key : ∀ γ : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞
          fun p : ℝ × Circle => (γ p.2).1 := fun γ =>
        Manifold.contMDiff_opens_iff.1 (γ.contMDiff.comp contMDiff_snd)
      refine ContMDiffOn.union_of_isOpen ((key α).contMDiffOn.congr ?_)
        ((key β).contMDiffOn.congr ?_) (isOpen_lt continuous_fst continuous_const)
        (isOpen_lt continuous_const continuous_fst)
      · exact fun p hp => congrArg Subtype.val (hα p.1 hp p.2)
      · exact fun p hp => congrArg Subtype.val (hβ p.1 hp p.2))
  have hgP : ∀ p, g p ∈ P.openPart := fun p => by
    by_contra hp
    exact (infDist_le_dist_of_mem (x := (G p).1) (show g p ∈ K from hp)).not_gt
      (dist_comm (G p).1 (g p) ▸ hg p)
  refine ⟨fun p => ⟨g p, hgP p⟩, Manifold.contMDiff_opens_iff.2 g.contMDiff, fun u hu z =>
    Subtype.ext ((hgS (Or.inl hu)).trans (congrArg Subtype.val (hα u (by linarith) z))),
    fun u hu z => Subtype.ext ((hgS (Or.inr hu)).trans
      (congrArg Subtype.val (hβ u (by linarith) z)))⟩

end GoldmanTuraev
