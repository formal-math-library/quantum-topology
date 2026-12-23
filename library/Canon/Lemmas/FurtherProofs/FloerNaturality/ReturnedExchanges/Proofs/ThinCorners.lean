/-
Triangles with torsion corners on the sum of a surface with a thin triple.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.CancelledHandles

/-!
# Torsion corners of thin triples

## Main results

* `FurtherProofs.FloerNaturality.mem_torsionGenerators_of_triClass_thinCircles`.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

/-- **Triangles with two torsion corners at the dual circle** have a torsion corner at the thin
pair, when the circles of the surface that come first and last are related. -/
theorem mem_torsionGenerators_of_triClass_thinCircles {D : MultiDiagram 3} {m : Fin D.k}
    (hk : D.k = 1) (hrel : AreEquivalentFamilies (D.w m) (D.curve 2) (D.curve 0))
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {h R : ℝ} {z : Fin 3 → ℂ}
    (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hz : IsThinMarking h z R) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
    ∀ x ∈ torsionGenerators M m 1 2, ∀ y ∈ torsionGenerators M m 2 0, ∀ v : M.Generator 1 0,
      Nonempty (M.TriClass x y v) → v ∈ torsionGenerators M m 1 0 := by
  intro M x' hx' y' hy' v' ⟨ψ⟩
  have hup := fun {i j : Fin 3} (hij : i < j) => areAbove_torsionGenerators (hc := hc)
    (hdis := hdis) (hasOldDiscs_thinCircles h0 h1 hz) hk hij
      (isCrossingDegree_thinCircles h0 h1 hz hij) (m := m)
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  obtain ⟨x, p, hp, rfl⟩ := exists_eq_overGenerator hc hdis _ x'
  obtain ⟨y, q, hq, rfl⟩ := exists_eq_overGenerator hc hdis _ y'
  obtain ⟨v, r, hr, rfl⟩ := exists_eq_overGenerator hc hdis _ v'
  obtain ⟨φ⟩ := MarkedCircles.HasOldTriangles.nonempty_triClass (T := thinCircles h0 h1 hz)
    (hasOldTriangles_thinCircles h0 h1 hz) hk (x := swapGenerator v) (y := x)
    (v := swapGenerator y) (hp := hr.symm) (hq := hp) (hr := hq.symm) (rotateClass ψ)
  refine (areAbove_torsionGenerators_reverse h10.symm (hup (by decide)) v r hr).2 ?_
  refine (mem_torsionGenerators_iff hk m h12 h20 h10 (T := {0, 2}) ?_ (by simp) (by simp)
    ((areAbove_torsionGenerators_reverse h20.symm (hup (by decide)) y q hq).1 hy')
    (rotateClass (rotateClass φ))).1 ((hup (by decide) x p hp).1 hx')
  have e := FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies hrel
  rintro _ (rfl | rfl) _ (rfl | rfl)
  exacts [rfl, e.symm, e, rfl]

end FloerNaturality

end FurtherProofs

end
