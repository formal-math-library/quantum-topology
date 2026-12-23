/-
Vertices whose bend morphisms correspond under the identification of their complexes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendHoms

/-!
# Common bend morphisms

The bend morphisms of two vertices can correspond under the identification of their complexes. This
is a symmetric relation, and a transitive one as long as the vertex in the middle has a bend
morphism. So bend morphisms are compared in steps.

## Main definitions

* `FurtherProofs.FloerNaturality.HasCommonBend`: the bend morphisms correspond.

## Main results

* `FurtherProofs.FloerNaturality.HasCommonBend.symm`: the order does not matter.
* `FurtherProofs.FloerNaturality.HasCommonBend.trans`: one step after another.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour}
  {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ : IsSidedClass m S Q)
  (hR : HasReferences m Q a₀ b₀) (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀')

/-- The identification of the complexes of the two vertices carries the bend morphism of the first
to that of the second. -/
def HasCommonBend (u w : CircleVertex m f S Q a₀ b₀) : Prop :=
  ∀ (hu : u.IsGood N) (hw : w.IsGood N) g g', IsBendHom hB hQ' hR' hu v g →
    IsBendHom hB hQ' hR' hw v g' → (vertexIso hQ hR u w).hom ≫ g' = g

variable {hQ hR hB hQ' hR' v} {u w z : CircleVertex m f S Q a₀ b₀}

/-- The order of the two vertices does not matter. -/
theorem HasCommonBend.symm (h : HasCommonBend hQ hR hB hQ' hR' v u w) :
    HasCommonBend hQ hR hB hQ' hR' v w u := by
  intro hw hu g g' hg hg'
  rw [← h hu hw g' g hg' hg, ← Category.assoc, vertexIso_comp, vertexIso_self]
  exact Category.id_comp g

/-- **One step after another**, if the vertex in the middle has a bend morphism. -/
theorem HasCommonBend.trans (h : HasCommonBend hQ hR hB hQ' hR' v u w)
    (h' : HasCommonBend hQ hR hB hQ' hR' v w z) {hw : w.IsGood N}
    (hg : ∃ g, IsBendHom hB hQ' hR' hw v g) : HasCommonBend hQ hR hB hQ' hR' v u z := by
  intro hu hz g₁ g₂ h₁ h₂
  obtain ⟨g, hg⟩ := hg
  rw [← h hu hw g₁ g h₁ hg, ← h' hw hz g g₂ hg h₂, ← Category.assoc, vertexIso_comp]

end FurtherProofs.FloerNaturality
