import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.ConnectedLinks
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Coordinates
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Star

/-!
# Charts at the centres of the three-cells

In the space of a cellulation the points with positive three-cell coordinate fall into open
three-spaces, one for each three-cell, centred at its barycentre and radial in that coordinate.

## Main results

* `LatticeConjectures.PlaquetteCurves.exists_centreChart`: the chart at one centre.
* `LatticeConjectures.PlaquetteCurves.exists_centreCharts`: all of them, disjoint, cover the
  points off the two-skeleton.
-/

namespace LatticeConjectures.PlaquetteCurves

open Set SimplexGluing Topology

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Finite V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)

include hL

/-- The open star of the centre of a three-cell is a chart, radial in the last coordinate: the
point at distance `r` in the direction of a point of the link lies over that point with last
coordinate `1 / (1 + r)`. -/
theorem exists_centreChart (K : Quotient (changeSetoid L.change {i | i ≠ 3})) :
    ∃ (b : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace)
      (e : Link L.change K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsOpenEmbedding b ∧
      range b = {y | ∃ f t, Quotient.mk _ f = K ∧ 0 < (t : stdSimplex ℝ (Fin 4)).1 3 ∧
        L.toCellulatedSpace f t = y} ∧
      ∀ (f : ClassFlag L.change {i | i ≠ 3} K) (u : stdSimplex ℝ (Fin 3)) (r : ℝ) (hr : 0 ≤ r),
        b (r • (e (SimplexGluing.mk _ f u) : EuclideanSpace ℝ (Fin 3))) =
          L.toCellulatedSpace f.1 (coneSimplex u (1 / (1 + r))
            ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩) := by
  obtain ⟨e⟩ : Nonempty (Link L.change K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    nonempty_homeomorph_link_sphere (L.hasConnectedLinks hL.1) (L.mid_ne_zero_of_hasPassage hL.1)
      hL.2 K
  obtain ⟨b, hb⟩ := exists_coneChart e
  exact ⟨b, e, hb⟩

/-- The charts at all centres are disjoint and cover the points off the two-skeleton. -/
theorem exists_centreCharts :
    ∃ b : Quotient (changeSetoid L.change {i | i ≠ 3}) → EuclideanSpace ℝ (Fin 3) →
        L.cellulatedSpace,
      (∀ K, IsOpenEmbedding (b K)) ∧ (Pairwise fun K K' => Disjoint (range (b K)) (range (b K'))) ∧
      (∀ K x, ∃ f t, Quotient.mk _ f = K ∧ (t : stdSimplex ℝ (Fin 4)).1 3 = 1 / (1 + ‖x‖) ∧
        b K x = L.toCellulatedSpace f t) ∧
      ∀ f t, 0 < (t : stdSimplex ℝ (Fin 4)).1 3 →
        L.toCellulatedSpace f t ∈ range (b (Quotient.mk _ f)) := by
  choose b e hopen hrange hcone using L.exists_centreChart hL
  refine ⟨b, hopen, fun K K' hne => Set.disjoint_left.2 ?_, fun K x => ?_, fun f t ht => ?_⟩
  · rintro y hy hy'
    rw [hrange] at hy hy'
    obtain ⟨f, t, hf, ht, rfl⟩ := hy
    obtain ⟨f', t', hf', -, heq⟩ := hy'
    exact hne (hf.symm.trans ((class_eq_of_mk_eq L.change heq.symm ht.ne').trans hf'))
  · obtain ⟨q, hq⟩ := exists_sphere_norm_smul_eq x
    obtain ⟨f, u, hfu⟩ := SimplexGluing.exists_mk_eq _ ((e K).symm q)
    refine ⟨f.1, coneSimplex u (1 / (1 + ‖x‖))
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [norm_nonneg x])⟩, f.2,
      coneSimplex_last _ _ _, ?_⟩
    rw [← hcone K f u ‖x‖ (norm_nonneg x), hfu, Homeomorph.apply_symm_apply, hq]
  · rw [hrange]
    exact ⟨f, t, rfl, ht, rfl⟩

end LatticeConjectures.PlaquetteCurves
