/-
The tetrahedra of the ideal triangulation of 5₂ and the H-triangulation without the knot.
-/
import Canon.Lemmas.FurtherTheory.FiveTwoCollapse.Collapse
import Canon.Lemmas.FurtherTheory.IdealExterior.FiveTwoTable
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Signs
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Tables
import Canon.Lemmas.SpineCalculus.Moves.CellMaps
import Canon.Lemmas.SpineCalculus.TruncatedSpace

/-!
# The space of the ideal triangulation of `5₂`

The whole tetrahedra of the ideal triangulation of the complement of `5₂` are glued by its table.
The edge that the H-triangulation has besides is the knot.

## Main results

* `FurtherTheory.tableGluing_fiveTwoPoint`
* `FurtherTheory.image_knotEdge`
-/

noncomputable section

open Set Topology TuraevViro SpineCalculus QuantisationTheory.FiveTwo
open FurtherTheory.TriangulationSigns FurtherTheory.IdealExterior FurtherTheory.FiveTwoCollapse

namespace FurtherTheory

/-- A gluing by a table, carried along a homeomorphism. -/
theorem TableGluing.map {n : ℕ} {p : Fin n → Fin 4 → Fin n × Fin 4} {S S' : Type*}
    [TopologicalSpace S] [TopologicalSpace S'] {π : Fin n × stdSimplex ℝ (Fin 4) → S}
    (h : TableGluing p π) (β : S ≃ₜ S') : TableGluing p (β ∘ π) where
  isQuotientMap := β.isQuotientMap.comp h.isQuotientMap
  eq_iff x y := β.injective.eq_iff.trans (h.eq_iff x y)

/-- The three tetrahedra without truncation. -/
abbrev fiveTwoWhole : GluedTetrahedra (GluedSpace fiveTwoSide fiveTwoPerm fun _ _ => False) :=
  { fiveTwoIdeal with
    ideal := fun _ _ => False
    ideal_perm := fun _ _ _ => Iff.rfl
    homeo := Homeomorph.refl _ }

/-- The whole tetrahedra in their glued space. -/
def fiveTwoPoint (x : Fin 3 × stdSimplex ℝ (Fin 4)) : (pairedGluing fiveTwoIdeal).space :=
  Quot.mk _ ⟨x.1, x.2⟩

/-- The whole tetrahedra are glued by the table of the ideal triangulation. -/
theorem tableGluing_fiveTwoPoint : TableGluing idealPartner fiveTwoPoint := by
  have hg := hasGluing_fiveTwoIdeal
  have h := tableGluing_gluedSpace (p := idealPartner) (ideal := fun _ _ => False)
    (side := fiveTwoSide) (perm := fiveTwoPerm) (fun _ _ => not_false) (Equiv.refl (Fin 3))
    (by decide) (by decide) (fun f => (hg f).1) fun f => (hg f).2
  have := compactSpace_gluedSpace fiveTwoSide fiveTwoPerm fun _ _ => False
  have := (pairedGluing fiveTwoWhole).t2Space_space
  have hs : Function.Surjective (wholeMap fiveTwoWhole) := fun z => by
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
    exact ⟨Quot.mk _ ⟨t, x.1, x.2, fun _ h => h.elim⟩, rfl⟩
  let β : GluedSpace fiveTwoSide fiveTwoPerm (fun _ _ => False) ≃ₜ
      (pairedGluing fiveTwoWhole).space :=
    (continuous_wholeMap fiveTwoWhole).homeoOfEquivCompactToT2
      (f := .ofBijective _ ⟨injective_wholeMap fiveTwoWhole, hs⟩)
  exact h.map β

/-- Any two tetrahedra of the ideal triangulation have a common face. -/
theorem isLinked_fiveTwoTriangulation : IsLinked fiveTwoTriangulation := fun t t' => by
  have h : ∀ t t' : Fin 3, t ≠ t' → ∃ i, (fiveTwoTriangulation.partner (t, i)).1 = t' := by
    unfold fiveTwoTriangulation
    decide
  by_cases e : t = t'
  · exact e ▸ .refl
  · exact .single (h t t' e)

/-- The edge that the collapse contracts is the edge of the knot in the H-triangulation. -/
theorem image_knotEdge {N : Type*} [TopologicalSpace N] (H : GluedTetrahedra N)
    (ψ : fiveTwoHTriangulation.Tet ≃ H.Tet) (hi : ∀ t a, ¬ H.ideal t a) :
    H.homeo '' knotEdge (fun x : Fin 4 × stdSimplex ℝ (Fin 4) =>
        (Quot.mk _ (tetrahedraHomeomorph hi ψ x) : GluedSpace H.side H.perm H.ideal)) =
      edgePoints fiveTwoHTriangulation H ψ
        (fiveTwoHTriangulation.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩) := by
  have h0 : IsAlone (X := fiveTwoHTriangulation) (0 : Fin 4) {2, 3} := by
    unfold IsAlone fiveTwoHTriangulation
    decide
  ext p
  constructor
  · rintro ⟨_, ⟨x, h2, h3, rfl⟩, rfl⟩
    refine ⟨(0 : Fin 4), ⟨{2, 3}, rfl⟩, ⟨x, x.2, fun a h => absurd h (hi _ a)⟩, rfl, ?_, rfl⟩
    intro a ha
    fin_cases a
    · exact h2
    · exact h3
    · simp at ha
    · simp at ha
  · rintro ⟨t, s, x, he, hx, rfl⟩
    obtain ⟨rfl, rfl⟩ := h0.edge_eq_iff.1 he
    exact ⟨_, ⟨⟨x.1, x.2.1⟩, hx 0 (by simp), hx 1 (by simp), rfl⟩, rfl⟩

end FurtherTheory

end
