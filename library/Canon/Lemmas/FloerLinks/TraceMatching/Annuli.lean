/-
The surfaces and the positive circles of one coloured trace.
-/
import Canon.Lemmas.FloerLinks.Interchange.Storeys
import Canon.Lemmas.FloerLinks.TraceMatching.Arcs
import Canon.Lemmas.FloerLinks.TraceMatching.Surfaces
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMapsCircles

/-!
# Annuli and columns of a trace

A surface that a curve selection cuts out of a coloured trace is homeomorphic to that of the
product foam and has Euler characteristic zero.  If both ends of the colouring can be filled, the
positive circles run along whole columns, from the vertex below to its image above.

## Main results

* `FloerLinks.TraceMatching.eulerChar_trace_eq_zero`: **annuli**.
* `FloerLinks.TraceMatching.exists_positiveColumn`: **columns**.
-/

open GlFoam GlFoam.Triangulation GlFoam.SlabFoam FoamCat FloerLinks.Trace Set

namespace FloerLinks.TraceMatching

set_option maxSynthPendingDepth 3

variable {Γ Γ' : PlaneWeb} {ψ : PlaneIsotopy} {W : FoamBetween Γ Γ'} {N : ℕ}

/-- The product foam is the trace of the isotopy that does not move. -/
theorem polyhedron_downFoam_refl (Γ : PlaneWeb) :
    polyhedron (IsSubdivision.refl Γ).downFoam.vertex =
      tracePoint PlaneIsotopy.refl '' (webSupport Γ ×ˢ Icc (0 : ℝ) 1) := by
  rw [show tracePoint PlaneIsotopy.refl = id from rfl, image_id]
  exact foamSupport_downFoam_refl Γ

open Classical in
/-- **Annuli.**  The surfaces over closed curves of a trace have Euler characteristic zero. -/
theorem eulerChar_trace_eq_zero (hW : IsTraceFoam ψ W) (y : Colouring N W.toFoam)
    {S : Finset (Fin N) → Prop} (hS : IsCurveSelection S) :
    eulerChar W.vertex (Finset.univ.filter fun t => S (y.pigments t)) = 0 := by
  let h := IsSubdivision.refl Γ
  have hD := polyhedron_downFoam_refl Γ
  set c := spreadColouring hD (W.isColouring_bottomPigments y)
  have hb : h.downFoam.bottomPigments c = W.bottomPigments y := bottomPigments_spreadColouring hD _
  refine ((eulerChar_surface_eq (polyhedron_of_isTraceFoam ψ hW) hD hb S).symm).trans ?_
  exact h.eulerChar_straight_select c (h.downFoam.isColouring_bottomPigments c)
    (h.downFoam_pigments c).1 hS

/-- **Columns.**  A point on a positive circle lies on a column over a vertex, and both ends of
the column are on that circle. -/
theorem exists_positiveColumn (hW : IsTraceFoam ψ W) {y : Colouring N W.toFoam}
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) {i j : Fin N} {w : (ℝ × ℝ) × ℝ}
    (hw : y.PositiveAt i j w) :
    ∃ p, Γ.IsVertex p ∧ w = tracePoint ψ (p, w.2) ∧ y.PositiveAt i j (p, 0) ∧
      y.PositiveAt i j (ψ.toFun 1 p, 1) ∧ (y.circleGraph i j).Reachable w (p, 0) ∧
      (y.circleGraph i j).Reachable w (ψ.toFun 1 p, 1) := by
  have P := polyhedron_of_isTraceFoam ψ hW
  have hR := hasArcs_columnArc (y := y) (i := i) (j := j) P
  have hloc := isArcLocal_of_fillable (W := W.toSlab) (y := y) (i := i) (j := j) hb ht
  obtain ⟨s, hs, hpos, hsw⟩ := hw
  obtain ⟨a, b, hab, he⟩ := hR.1 s hs
  obtain ⟨p, hp, ha, hb', -, -⟩ := exists_column_of_arc P hab
  have hwab : w = a ∨ w = b := by
    have : w ∈ edge W.vertex s := Sym2.mem_iff.2 (hsw.imp Eq.symm Eq.symm)
    exact Sym2.mem_iff.1 (show w ∈ s(a, b) from he ▸ this)
  have hcol : w = tracePoint ψ (p, w.2) := by rcases hwab with rfl | rfl <;> assumption
  obtain ⟨key, toBottom⟩ := eqvGen_columnArc P hp
  have hw0 : Relation.EqvGen (columnArc y i j) w ((p, 0) : Trace.Space) := by
    have h := (toBottom a b hab ha).symm _ _
    rcases hwab with rfl | rfl
    exacts [h, ((Relation.EqvGen.rel _ _ hab).symm _ _).trans _ _ _ h]
  have hw1 := hw0.trans _ _ _ key
  have start : IsPositivePoint (W := W.toSlab) y i j w := ⟨⟨s, hs, hpos⟩, hsw.symm⟩
  have join : ∀ {u v}, Relation.EqvGen (PositiveStep (W := W.toSlab) y i j) u v →
      (y.circleGraph i j).Reachable u v := fun {u v} huv => by
    induction huv with
    | rel u v h =>
      obtain ⟨x, e₁, e₂⟩ := h
      exact e₁ ▸ e₂ ▸ (y.circleGraph_adj x.2.1).reachable.symm
    | refl u => exact SimpleGraph.Reachable.refl _
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  have done : ∀ v, Relation.EqvGen (columnArc y i j) w v →
      y.PositiveAt i j v ∧ (y.circleGraph i j).Reachable w v := fun v hv => by
    obtain ⟨⟨x, hx⟩, hr⟩ := (positive_of_eqvGen hloc hR hv).1 start
    exact ⟨⟨x.1, x.2.1, x.2.2, hx.symm⟩, join hr⟩
  exact ⟨p, hp.1, hcol, (done _ hw0).1, (done _ hw1).1, (done _ hw0).2, (done _ hw1).2⟩

end FloerLinks.TraceMatching
