/-
The three regions of the projective plane as round balls with corners along the torus.
-/
import Canon.Lemmas.HandleCalculus.Corner.PieceClause
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Moment
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Radial
import Canon.Lemmas.Trisection.TorusDiagram

/-!
# The regions of the projective plane as models

With its corner opened a region is, up to a diffeomorphism of the plane, the smoothed bidisc of
an affine chart, so the round ball.

* `HandleCalculus.ProjectiveTrisection.exists_piece_clause`: the clause of a diagram.
-/

open Set Metric Function Topology
open scoped Real ContDiff Manifold
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane (mk chartInv chartFun vec)

noncomputable section

namespace HandleCalculus.ProjectiveTrisection

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The weights in an affine chart. -/
theorem weight_chartInv (i : Fin 3) (x : E4) :
    weight i (chartInv i x) = 1 / (1 + (modSq x).1 + (modSq x).2) ∧
      weight (i.succAbove 0) (chartInv i x) = (modSq x).1 / (1 + (modSq x).1 + (modSq x).2) ∧
      weight (i.succAbove 1) (chartInv i x) = (modSq x).2 / (1 + (modSq x).1 + (modSq x).2) := by
  have hs : ∑ m, Complex.normSq (vec i (toR4.symm x) m) =
      1 + (modSq x).1 + (modSq x).2 := by
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_two]
    simp [Kirby.ProjectivePlane.vec_self, Kirby.ProjectivePlane.vec_succAbove,
      Kirby.toR4_symm_apply, Complex.normSq_apply, modSq, ← sq]
    ring
  simp only [chartInv, weight_mk, hs]
  simp [Kirby.ProjectivePlane.vec_self, Kirby.ProjectivePlane.vec_succAbove,
    Kirby.toR4_symm_apply, Complex.normSq_apply, modSq, ← sq]

theorem softMax_comm (ε x y : ℝ) : softMax ε x y = softMax ε y x := by
  rw [softMax, softMax, ← softAbs_neg ε ((y - x) / 2)]
  ring_nf

/-- In its chart the smoothed region is the smoothed bidisc. -/
theorem softMax_weight_chartInv (c : Fin 3) (ε : ℝ) (x : E4) :
    softMax ε (weight (-c + 1) (chartInv (-c) x) - weight (-c) (chartInv (-c) x))
      (weight (-c + 2) (chartInv (-c) x) - weight (-c) (chartInv (-c) x)) = level ε x := by
  obtain ⟨h0, h1, h2⟩ := weight_chartInv (-c) x
  rcases (by decide : ∀ i : Fin 3,
      i + 1 = i.succAbove 0 ∧ i + 2 = i.succAbove 1 ∨
        i + 1 = i.succAbove 1 ∧ i + 2 = i.succAbove 0) (-c) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2, h0, h1, h2, level, ← sub_div, ← sub_div]
  · rw [e1, e2, h0, h1, h2, level, ← sub_div, ← sub_div, softMax_comm]

/-- The smoothed region is in its chart. -/
theorem softened_eq_image (c : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    {p | softMax ε (weight (-c + 1) p - weight (-c) p) (weight (-c + 2) p - weight (-c) p) ≤ 0} =
      chartInv (-c) '' {x | level ε x ≤ 0} := by
  refine Subset.antisymm (fun p hp => ?_) ?_
  · have hp' : p ∈ piece c :=
      (mem_piece_iff c p).2 (max_le_iff.1 ((max_le_softMax hε _ _).trans hp))
    have hpos : 0 < weight (-c) p := by
      have h3 := sum_weight p
      rw [Fin.sum_univ_three] at h3
      linarith [hp' 0, hp' 1, hp' 2]
    have he := Kirby.ProjectivePlane.chartInv_chartFun ((mem_affine_iff _ p).2 hpos)
    refine ⟨chartFun (-c) p, ?_, he⟩
    rw [mem_ofPred_eq, ← softMax_weight_chartInv c, he]
    exact hp
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, softMax_weight_chartInv]
    exact hx

/-- A map of the ball onto the opened region. -/
theorem exists_ball_openedPiece (c : Fin 3) :
    ∃ g : E4 → ProjectivePlane, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model 0) ∧
      InjOn g (Trisection.model 0) ∧ g '' Trisection.model 0 = openedPiece tube piece c := by
  obtain ⟨ε₀, hε₀, hsoft⟩ := isSectorTube_tube.exists_setOf_softMax_eq (c := c)
    (F := fun p => weight (-c + 1) p - weight (-c) p)
    (G := fun p => weight (-c + 2) p - weight (-c) p)
    ((continuous_weight _).sub (continuous_weight _))
    ((continuous_weight _).sub (continuous_weight _)) (Set.ext (mem_piece_iff c))
    (fun p h1 h2 => by
      rw [iInter_piece, image_tube_zero]
      intro l
      have h3 := sum_weight p
      rw [Fin.sum_univ_three] at h3
      have hall : ∀ m : Fin 3, weight m p = weight (-c) p := fun m => by
        obtain rfl | rfl | rfl :=
          (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) (-c) m
        exacts [rfl, sub_eq_zero.1 h1, sub_eq_zero.1 h2]
      linarith [hall 0, hall 1, hall 2, hall l])
    (by norm_num : (0 : ℝ) < 1 / 10) fun y w => tube_sub c (y, w)
  set ε := min ε₀ (1 / 20) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  obtain ⟨r, hr, hri, hrimg⟩ := exists_ball_level hε (min_le_right _ _)
  obtain ⟨d, hd⟩ := isSectorTube_tube.exists_diffeomorph_softenedPiece c
    (div_pos hε (by norm_num : (0 : ℝ) < 1 / 10))
  rw [← hsoft ε ⟨hε, min_le_left _ _⟩, softened_eq_image c hε, ← hrimg, ← image_comp,
    ← image_comp] at hd
  rw [Trisection.TorusDiagram.model_zero]
  refine ⟨d ∘ chartInv (-c) ∘ r, fun x => IsLocalDiffeomorphAt.comp (𝓡 4) ProjectivePlane
    (IsLocalDiffeomorphAt.comp (𝓡 4) ProjectivePlane (hr x) (isLocalDiffeomorph_chartInv _ _))
    (d.isLocalDiffeomorph _), ?_, hd⟩
  exact (d.injective.comp (LeftInverse.injective
    (Kirby.ProjectivePlane.chartFun_chartInv (-c)))).comp_injOn hri

/-- **The corner clause of the three regions.** -/
theorem exists_piece_clause (c : Fin 3) :
    ∃ (f : E4 → ProjectivePlane) (e : Manifold.FlatTorus 2 × E2 → E4),
      ContinuousOn f (Trisection.model 0) ∧ InjOn f (Trisection.model 0) ∧
      f '' Trisection.model 0 = piece c ∧
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model 0 \ e '' (univ ×ˢ {0})) ∧
      IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ Trisection.halfDisc) ∧
      InjOn e (univ ×ˢ Trisection.halfDisc) ∧
      (∀ x w, w ∈ Trisection.halfDisc → e (x, w) ∈ Trisection.model 0 ∧
        (e (x, w) ∈ frontier (Trisection.model 0) ↔ w 1 = 0)) ∧
      ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π →
        f (e (x, Trisection.polar r θ)) =
          tube (x, Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) := by
  obtain ⟨g, hg, hgi, hgD⟩ := exists_ball_openedPiece c
  exact isSectorTube_tube.exists_piece_clause c
    (by rw [Trisection.TorusDiagram.model_zero]; exact isCompact_closedBall _ _) hg hgi hgD

end HandleCalculus.ProjectiveTrisection

end
