/-
Orbits of critical connections over the orbifold as official generators.
-/
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnGroup
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WithForm

/-!
# Orbits as generators

The generators of the instanton complex on one marked bundle are the classes of critical connections
over the orbifold modulo the automorphisms of the marked bundle.

## Main results

* `FurtherProofs.Orbifold.Official.toClass_eq_mk`: the class of a critical connection.
* `FurtherProofs.Orbifold.Official.IsFree.orbit_eq_iff`: the orbits are the generators.
-/

open scoped Manifold ContDiff
open InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.Orbifold.Official

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {K U w : Set M}

local instance : BorelSpace M := ⟨rfl⟩

variable {a : FloerData (𝓡 3) K U w} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas U w}
  {S : SliceTerm (markedSlice a.metric a.isOriented hA c).quaternions}
  (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)

/-- The class of a critical connection on the marked bundle. -/
theorem toClass_eq_mk {α : {B // c.bundle.IsConnection B}}
    (hα : α.1 ∈ criticalForms a.metric a.perturbation c.spin) {X : {X // S.IsCritical X}}
    (hX : X.1 = toForm a.metric hA (α.1 - c.form)) :
    toClass hS ⟦X⟧ = Quot.mk _ ⟨c.withForm α, hα⟩ := by
  have h1 : c.form + ofForm a.metric hA c.bundle X.1 = α.1 := by
    rw [hX, ofForm_toForm a.metric hA (isOneForm_sub α.2 c.isConnection), add_sub_cancel]
  obtain ⟨α, hα'⟩ := α
  obtain rfl := h1
  exact toClass_mk hS X

/-- **The orbits of critical connections** are the generators. -/
theorem IsFree.orbit_eq_iff (hf : IsFree a) {s t : S.CriticalClass} :
    SliceDatum.orbit (N := (markedSlice a.metric a.isOriented hA c).datum S) (turnGroup
        (A := a.atlas) {τ | c.bundle.IsBundleIso c.bundle τ ∧
          c.spin.IsCompatible c.spin (U \ (K ∪ w)) τ}) s = SliceDatum.orbit _ t ↔
      toClass hS s = toClass hS t := by
  refine Quotient.inductionOn₂ s t fun X Y => ?_
  rw [toClass_mk, toClass_mk]
  refine ((hf.isSymmetryGroup (c := c)).orbit_eq_iff
    (N := markedSlice a.metric a.isOriented hA c)).trans (Iff.trans ?_
      (criticalClass_eq_iff a _ _).symm)
  exact exists_congr fun τ => ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

end FurtherProofs.Orbifold.Official
