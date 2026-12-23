/-
Bases of the product of an oriented surface and the line.
-/
import Canon.DefectTQFT.FRS.Double

/-!
# Bases of `X × ℝ`

## Main results

* `FurtherTheory.ConnectingGraph.exists_spaceBasis`: a positive pair of the oriented surface `X`,
  followed by the upward vector, is a basis of `X × ℝ`, and the positive bases are those whose
  determinant in it is positive.
-/

open Set Module DefectTQFT.FRS
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.ConnectingGraph

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {p : X × ℝ}

theorem linearIndependent_of_isPositivePair {x : X} {u v : EuclideanSpace ℝ (Fin 2)}
    (h : IsPositivePair o x u v) : LinearIndependent ℝ ![u, v] := by
  obtain ⟨b, hb, -⟩ := h
  have h1 := b.linearIndependent.comp _
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm.injective
  rwa [show ⇑b ∘ _ = ![u, v] from funext fun i => hb _] at h1

theorem finrank_space : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp

/-- A positive pair of the surface, followed by the upward vector, is a basis of `X × ℝ` in which
positive bases are recognised by their determinant. -/
theorem exists_spaceBasis {u v : EuclideanSpace ℝ (Fin 2)} (h : IsPositivePair o p.1 u v) :
    ∃ c : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ), ⇑c = ![(u, 0), (v, 0), (0, 1)] ∧
      ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) ℝ
          (EuclideanSpace ℝ (Fin 2) × ℝ),
        b.orientation = (o.prod realLine).toFun p ↔
          0 < c.det fun i => b (Fin.cast finrank_space.symm i) := by
  obtain ⟨b, hb, ho⟩ := h
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  let l : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let d := (b'.prod l).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _)
  have hd : d.orientation = (o.prod realLine).toFun p :=
    (_root_.Orientation.prod_basis_orientation b' l).symm.trans
      (congrArg₂ _root_.Orientation.prod ho rfl)
  refine ⟨d.reindex (finCongr finrank_space), ?_, fun b₁ => ?_⟩
  · have hl (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (j : Fin 3) (hij : (i : ℕ) = j) :
        d ((finCongr finrank_space).symm j) = (b' i, 0) := by
      rw [show (finCongr finrank_space).symm j =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inl i) from
          Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv, hij])]
      simp [d]
    funext i
    rw [Basis.reindex_apply]
    fin_cases i
    · exact (hl ⟨0, by simp⟩ 0 rfl).trans (Prod.ext (hb _) rfl)
    · exact (hl ⟨1, by simp⟩ 1 rfl).trans (Prod.ext (hb _) rfl)
    · show d ((finCongr finrank_space).symm 2) = _
      rw [show (finCongr finrank_space).symm 2 =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
          (Sum.inr ⟨0, by simp⟩) from
          Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])]
      simp [d, l]
  · rw [Basis.det_reindex, ← hd, eq_comm]
    exact Basis.orientation_eq_iff_det_pos d b₁

end FurtherTheory.ConnectingGraph
