import Canon.Surface.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Closed surfaces minus finitely many points, and the once-punctured torus

A closed surface of genus `g` minus a finite set of `n` points is a surface of genus `g` with `n`
punctures.  For a surface `S` with charts in the closed half-plane, the type of the interior and
the number of boundary components depend only on the topology of `S`, and a surface whose
interior has a type is connected.  The torus minus one point, as a surface with charts in the
half-plane, has no boundary, and its interior is a closed surface of genus one minus one point
and of no other genus and number of punctures.

## Main results

* `FurtherProofs.DInvariant.Surface.IsOfType.compl_of_closed`: a closed surface of genus `g` minus
  a finite set `P` has type `(g, 0, |P|)`. -/

open Set Metric Topology

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

/-- **A closed surface minus finitely many points.**  A closed surface of genus `g` minus a
finite set `P` of points is a surface of genus `g` without boundary and with as many punctures
as `P` has points. -/
theorem IsOfType.compl_of_closed {K : Type*} [TopologicalSpace K] {g : ℕ}
    (h : IsOfType K g 0 0) {P : Set K} (hP : P.Finite) : IsOfType ↥(Pᶜ) g 0 P.ncard := by
  classical
  obtain ⟨D, P₀, -, -, -, hcard, ⟨e⟩⟩ := h
  obtain rfl : P₀ = ∅ := Finset.card_eq_zero.1 hcard
  have huniv : ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ =
      univ := by
    simp
  let e' : K ≃ₜ standard g := e.trans ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _))
  refine ⟨D, hP.toFinset.image e', fun j => Fin.elim0 j, fun i => Fin.elim0 i,
    fun j => Fin.elim0 j, ?_, ⟨e'.subtype fun x => ?_⟩⟩
  · rw [Finset.card_image_of_injective _ e'.injective, ← ncard_eq_toFinset_card _ hP]
  · simp [e'.injective.eq_iff]

end FurtherProofs.DInvariant.Surface
