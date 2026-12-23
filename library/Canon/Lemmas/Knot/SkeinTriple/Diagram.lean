/-
A skein triple of links in a ball of Euclidean 3-space has a skein triple of diagrams.
-/
import Canon.Lemmas.Knot.SkeinTriple.Column
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Diagram.Presents

/-!
# A skein triple in a ball of `ℝ³` is a skein triple of diagrams

Three links of `ℝ³` which form a skein triple in an oriented coordinate ball have oriented
diagrams which form a skein triple of diagrams: a code of the first link with a positive crossing,
the code with this crossing changed for the second link, and the code with this crossing replaced
by the smoothing that respects the orientation, with the induced directions, for the third.

The triple is moved to column position by a slide (`Knot.IsSkeinTriple.exists_isColumnTriple`).
There the crossing of the ball is a positive crossing of every code placed on the projection of
the first link, the second link has the same projection with the two heights over this crossing
exchanged, and the third link is the first with the cross over the box replaced by its smoothing
and has the direction of the first at their common points off the column.

## Main results

* `Knot.IsColumnTriple.exists_isSkeinTriple`: the three codes of a triple in column position.
* `Knot.IsSkeinTriple.exists_isSkeinTriple_diagram`: a skein triple in a ball of `ℝ³` has a skein
  triple of diagrams.
-/

open Set Function
open scoped ContDiff Manifold Topology

open Diagram Skein Skein.KauffmanSphere

open Skein.BallStandard hiding E3

noncomputable section

namespace Knot

variable {n m : ℕ} {Kp Km : Link 𝓘(ℝ, E3) E3 n} {K0 : Link 𝓘(ℝ, E3) E3 m} {i j : Fin n}
  {a b c d : ℝ} {D : PlaneDiagram n}

/-- **The three codes of a skein triple in column position.**  Let `Kp`, `Km`, `K0` be a skein
triple in column position and let `Kp` project onto the plane diagram `D`.  There are oriented
codes `P`, `M`, `Z` forming a skein triple of diagrams such that `P` is placed on `D`, `M` on a
projection of `Km` and `Z` on a projection of `K0`. -/
theorem IsColumnTriple.exists_isSkeinTriple (h : IsColumnTriple Kp Km K0 i j a b c d)
    (hD : D.IsProjectionOf Kp) :
    ∃ P M Z : Σ D : PD, D.Orientation, PD.IsSkeinTriple P M Z ∧ P.1.Presents P.2 D ∧
      (∃ D' : PlaneDiagram n, D'.IsProjectionOf Km ∧ M.1.Presents M.2 D') ∧
      ∃ E : PlaneDiagram m, E.IsProjectionOf K0 ∧ Z.1.Presents Z.2 E := by
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_marking D
  have hm' : P.IsMarking o D comp par := hm
  obtain ⟨x, hx, hsign⟩ := h.exists_crossing hD hm'
  obtain ⟨D', hD', hM⟩ := h.exists_presents_crossingChange hD hm' x hx
  obtain ⟨E, o₁, hE, ⟨comp', par', hZ⟩, hout⟩ := exists_presents_resolve_of_column_of_tan hD hm'
    x one_pos one_pos hx h.column_boxChart (Or.inl ⟨rfl, rfl⟩) h.smooth_boxChart
    fun x y hxy hx => h.tan x y hxy hx
  -- the directions of the new circles are those prescribed by the induced orientation
  let o' : (P.resolve x false).Orientation :=
    { out := o₁.out
      out_edge := o₁.out_edge
      out_opp := o₁.out_opp
      loopDir := fun l => if hl : (l : ℕ) < P.loops then o.loopDir ⟨l, hl⟩
        else o.out (P.resolveLoopDart x false (l - P.loops)) }
  have hind : o.IsInduced x false o' := by
    refine ⟨hout, fun l hl hl' => dif_pos hl, fun l hl' => ?_⟩
    show (if hl : P.loops + l < P.loops then o.loopDir ⟨P.loops + l, hl⟩
      else o.out (P.resolveLoopDart x false (P.loops + l - P.loops))) = _
    rw [dif_neg (by omega), Nat.add_sub_cancel_left]
  have hstate : P.orientedState o x = false := P.orientedState_of_sign_eq_one o x hsign
  have key : ∀ β : Bool, P.orientedState o x = β → ∀ o₂ : (P.resolve x β).Orientation,
      o.IsInduced x β o₂ → PD.IsSkeinTriple ⟨P, o⟩ ⟨P.crossingChange x, o.crossingChange x⟩
        ⟨P.resolve x β, o₂⟩ := by
    rintro β rfl o₂ ho₂
    exact ⟨x, hsign, rfl, o₂, ho₂, rfl⟩
  exact ⟨⟨P, o⟩, ⟨P.crossingChange x, o.crossingChange x⟩, ⟨P.resolve x false, o'⟩,
    key false hstate o' hind, ⟨comp, par, hm'⟩, ⟨D', hD', hM⟩, E, hE, comp', par', hZ⟩

/-- **A skein triple in a ball of `ℝ³` is a skein triple of diagrams**: three links of `ℝ³` which
form a skein triple in an oriented coordinate ball have oriented diagrams `P`, `M`, `Z` which
form a skein triple of diagrams. -/
theorem IsSkeinTriple.exists_isSkeinTriple_diagram
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp Km K0) :
    ∃ P M Z : Σ D : PD, D.Orientation, PD.IsSkeinTriple P M Z ∧ P.1.IsDiagramOf P.2 Kp ∧
      M.1.IsDiagramOf M.2 Km ∧ Z.1.IsDiagramOf Z.2 K0 := by
  obtain ⟨J, hJ, i, j, a, b, c, d, D, hD, hcol⟩ := h.exists_isColumnTriple
  obtain ⟨P, M, Z, hPMZ, hP, ⟨D', hD', hM⟩, E, hE, hZ⟩ := hcol.exists_isSkeinTriple hD
  exact ⟨P, M, Z, hPMZ, ⟨D, hP, _, hJ.isotopic_mapLink Kp, hD⟩,
    ⟨D', hM, _, hJ.isotopic_mapLink Km, hD'⟩, ⟨E, hZ, _, hJ.isotopic_mapLink K0, hE⟩⟩

end Knot
