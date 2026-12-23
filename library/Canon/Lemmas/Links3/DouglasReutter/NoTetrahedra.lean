import Canon.DouglasReutter.CanonicalState
import Canon.Lemmas.CraneYetter.TraceDual
import Canon.Lemmas.StateSum.ModelBasis

/-!
# The 10j action of a state without tetrahedra

On a triangulation without tetrahedra the canonical associated state of a state is the scalar one,
and its 10j action is an empty product.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- The 10j action of the canonical associated state is `1` when there are no tetrahedra. -/
theorem canonicalValue_of_card_le_three
    (Γ : State M T.complex.toPreAbstractSimplicialComplex) (oT : T.Orientation 4)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (h3 : ∀ s ∈ T.faces, s.card ≤ 3) : Γ.canonicalValue h S oT hT = 1 := by
  have := isEmpty_ordTetrahedron (K := T.complex.toPreAbstractSimplicialComplex)
    fun s hs h4 => absurd (h3 s hs) (by omega)
  have := CraneYetter.isEmpty_ordFourSimplex_of_isEmpty_ordTetrahedron
    (K := T.complex.toPreAbstractSimplicialComplex)
  rw [State.canonicalValue, finsum_unique, State.tenJProduct, finprod_of_isEmpty]

end DouglasReutter
