/-
Bordered diagrams with the names of the arcs changed.
-/
import Canon.BorderedFloer.AnalyticDiagram

/-!
# Diagrams with renamed arcs

If two pointed matched circles have the same pairs with different names, renaming the arcs carries
the diagrams of one to those of the other.  For the torus this turns a diagram for the circle into
one for the reversed circle.

## Main definitions

* `FloerTheory.BorderedUniqueness.renameArcs`: the diagram with the arcs renamed.
-/

open Set BorderedFloer

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z Z' : PointedMatchedCircle k} {σ : Equiv.Perm (Fin (2 * k))}
  (H : AnalyticBorderedDiagram Z)

/-- The diagram with the arc `i` renamed `σ i`. -/
def renameArcs (h : ∀ q, Z'.matching q = σ (Z.matching q)) : AnalyticBorderedDiagram Z' where
  Surface := H.Surface
  topology := H.topology
  chartedSpace := H.chartedSpace
  riemannSurface := H.riemannSurface
  compactSpace := H.compactSpace
  connectedSpace := H.connectedSpace
  alphaCount := H.alphaCount
  genus_spec := H.genus_spec
  puncture := H.puncture
  endChart := H.endChart
  endChart_spec := H.endChart_spec
  angle := H.angle
  angle_spec := H.angle_spec
  beta := H.beta
  alpha := H.alpha
  arc := fun i => H.arc (σ.symm i)
  circle_spec := H.circle_spec
  arc_spec := ⟨fun i => H.arc_spec.1 _, fun i i' hi => H.arc_spec.2 _ _ (σ.symm.injective.ne hi)⟩
  arc_rays := fun i z hz => by
    simpa only [h, ← σ.eq_symm_apply] using H.arc_rays (σ.symm i) z hz
  transverse := ⟨H.transverse.1, fun i => H.transverse.2 _⟩
  connected := by
    rw [σ.symm.surjective.iUnion_comp fun i => range (H.arc i)]
    exact H.connected

variable {H} (h : ∀ q, Z'.matching q = σ (Z.matching q))

/-- The curves are the same. -/
theorem alphaSet_renameArcs : (renameArcs H h).alphaSet = H.alphaSet :=
  congrArg (({H.puncture} ∪ ⋃ i, range (H.alpha i)) ∪ ·)
    (σ.symm.surjective.iUnion_comp fun i => range (H.arc i))

end FloerTheory.BorderedUniqueness
