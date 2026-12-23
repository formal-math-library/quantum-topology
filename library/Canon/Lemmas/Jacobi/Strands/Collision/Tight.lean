/-
Holonomy on lines that move together.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Cancel
import Canon.Lemmas.Jacobi.Strands.Collision.IteratedLimit
import Canon.Lemmas.Jacobi.Strands.Holonomy

/-!
# Holonomy on lines that move together

As `c` falls to zero the iterated weights of the feet `p + c r` on the interval `(A c, B c)` tend
to those of the feet `p` on `(a, b)`, on which lines of different velocity stay apart, provided
each end is separated too or is approached more slowly than `c`.

## Main results

* `Jacobi.Strands.tendsto_iterated_tight`
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ} (p r v : Feet n)

/-- The parameter of a piece on moved feet is affine in the rate. -/
theorem pieceParameter_add_smul (P : Piece n) (c : ℝ) (u : Coord P.t (P.s + 1)) :
    pieceParameter (p + c • r) v P u = pieceParameter p v P u +
      c * (system p v P.col 0 P.graph).drift (feetRate r P.col 0 P.graph) 0 u (Sum.inr 0) := by
  rw [pieceParameter, system_add_smul, SlopeSystem.solve_shift]
  rfl

/-- **Lines that move together.**  The iterated weights of the tight feet tend to those of the
feet on which they merge. -/
theorem tendsto_iterated_tight {A B : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hsep : ∀ c ∈ Ioo a b, Separated p v c)
    (hA : Tendsto A (𝓝[>] 0) (𝓝 a)) (hB : Tendsto B (𝓝[>] 0) (𝓝 b))
    (hleft : Separated p v a ∨ Tendsto (fun c => (A c - a) / c) (𝓝[>] 0) atTop)
    (hright : Separated p v b ∨ Tendsto (fun c => (b - B c) / c) (𝓝[>] 0) atTop)
    (L : List (Piece n)) :
    Tendsto (fun c : ℝ => iterated (pieceDensity (p + c • r) v) (pieceParameter (p + c • r) v) L
        (A c) (B c)) (𝓝[>] 0)
      (𝓝 (iterated (pieceDensity p v) (pieceParameter p v) L a b)) := by
  refine tendsto_iterated (g := fun c : ℝ => pieceDensity (p + c • r) v)
    (π := fun c : ℝ => pieceParameter (p + c • r) v)
    (g₀ := pieceDensity p v) (π₀ := pieceParameter p v)
    (G := fun P => limitIntegrand p r v P.col 0 P.graph)
    (bound := fun P u => ∏ h ∈ P.graph.edgeTails, hemisphereDensity (u h) (u (P.graph.pair h)))
    hab (fun c => isDensityFamily_piece (p + c • r) v) (isDensityFamily_piece p v) ?_ ?_ ?_ ?_
    hA hB ?_ ?_ ?_ ?_ L
  rotate_left
  · exact fun P u => eventually_slopeIntegrand p r v P.col 0 P.graph u
  · exact fun P => integrable_prod_hemisphereDensity P.graph.pair_pair
      (Invariance.isEdgeDirection_edgeTails P.graph)
  · exact fun c P u => abs_slopeIntegrand_le (p + c • r) v P.col 0 P.graph u
  · exact fun P c hc => limitIntegrand_level p r v P.col 0 P.graph (hsep c hc)
  rotate_right
  · intro P u
    simp only [pieceParameter_add_smul]
    set d := (system p v P.col 0 P.graph).drift (feetRate r P.col 0 P.graph) 0 u (Sum.inr 0)
    have : Tendsto (fun c : ℝ => pieceParameter p v P u + c * d) (𝓝[>] 0)
        (𝓝 (pieceParameter p v P u + 0 * d)) :=
      (tendsto_const_nhds.add (Filter.tendsto_id.mul_const d)).mono_left nhdsWithin_le_nhds
    simpa using this
  · intro P
    rcases hleft with h | h
    · filter_upwards [limitIntegrand_level p r v P.col 0 P.graph h] with u hu e hne
      exact absurd (hu e) hne
    · refine ae_of_all _ fun u e _ => ?_
      set d := (system p v P.col 0 P.graph).drift (feetRate r P.col 0 P.graph) 0 u (Sum.inr 0)
      filter_upwards [h.eventually_ge_atTop d, self_mem_nhdsWithin] with c hc hpos
      rw [pieceParameter_add_smul, e]
      rw [le_div_iff₀ (show (0 : ℝ) < c from hpos)] at hc
      linarith
  · intro P
    rcases hright with h | h
    · filter_upwards [limitIntegrand_level p r v P.col 0 P.graph h] with u hu e hne
      exact absurd (hu e) hne
    · refine ae_of_all _ fun u e _ => ?_
      set d := (system p v P.col 0 P.graph).drift (feetRate r P.col 0 P.graph) 0 u (Sum.inr 0)
      filter_upwards [h.eventually_ge_atTop (-d), self_mem_nhdsWithin] with c hc hpos
      rw [pieceParameter_add_smul, e]
      rw [le_div_iff₀ (show (0 : ℝ) < c from hpos)] at hc
      linarith
  · intro P ψ C hψ hC hsupp
    exact integral_limitIntegrand P.loopFree
      (fun x y => (P.connected x).trans (Diagram.Linked.symm (P.connected y))) ψ hψ hC
      fun c hc => hsep c (hsupp c hc)

end Jacobi.Strands

end
