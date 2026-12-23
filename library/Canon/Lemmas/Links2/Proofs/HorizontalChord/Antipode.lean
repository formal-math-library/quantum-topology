import Canon.Lemmas.Links2.Proofs.ChordDiagram.Horizontal
import Canon.Lemmas.Links2.Proofs.GradedCompletion.Completions
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Antipode
import Canon.Published2.HorizontalAntipode

/-!
# The antipode of horizontal chord diagrams

The proofs on the universal invariant of braids define the antipode on their own algebra of
horizontal chord diagrams, `Canon.HorizontalChordAlgebra`, and on its series.  Along the isomorphism
with the official algebra, `Published2.Links.ChordDiagram.horizontalEquiv`, it is the official
antipode `Published2.HorizontalAntipode.antipode`, and likewise for series.

## Main statements

* `Published2.Links.HorizontalChord.horizontalEquiv_antipode`: the antipode of a diagram.
* `Published2.Links.HorizontalChord.seriesEquiv`: the algebras of series are isomorphic.
* `Published2.Links.HorizontalChord.seriesEquiv_antipodeSeries`: the antipode of a series.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open _root_.ChordDiagram Published2.Links.ChordDiagram

variable (R : Type*) [CommRing R] {m : ℕ}

/-- The antipode of the proofs is the official one, for all combinations of horizontal chord
diagrams. -/
theorem horizontalEquiv_antipode (x : Canon.HorizontalChordAlgebra R m) :
    horizontalEquiv R m (Canon.HorizontalChordAlgebra.antipode x) =
      HorizontalAntipode.antipode R m (horizontalEquiv R m x) := by
  let f : Canon.HorizontalChordAlgebra R m →ₐ[R] (HorizontalAlgebra R m)ᵐᵒᵖ :=
    (AlgHom.op (horizontalEquiv R m).toAlgHom).comp Canon.HorizontalChordAlgebra.antipodeHom
  let g : Canon.HorizontalChordAlgebra R m →ₐ[R] (HorizontalAlgebra R m)ᵐᵒᵖ :=
    AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ
        HorizontalAntipode.antipode R m ∘ₗ (horizontalEquiv R m).toLinearMap)
      (by simp [HorizontalAntipode.antipode])
      (fun x y => by simp [HorizontalAntipode.antipode])
  have h : f = g := by
    refine Canon.HorizontalChordAlgebra.algHom_ext fun i j => MulOpposite.unop_injective ?_
    change horizontalEquiv R m (Canon.HorizontalChordAlgebra.antipode (Canon.chord i j)) =
      HorizontalAntipode.antipode R m (horizontalEquiv R m (Canon.chord i j))
    rw [Canon.HorizontalChordAlgebra.antipode_chord, map_neg]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [horizontalEquiv_chord R hij]
      simp [HorizontalAntipode.antipode, HorizontalAlgebra.chord]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun h x)

variable (m) in
/-- The isomorphism of the algebras of horizontal chord diagrams keeps the number of chords. -/
theorem horizontalEquiv_mem_gradedPart (d : ℕ) (x : Canon.HorizontalChordAlgebra R m) :
    horizontalEquiv R m x ∈ HorizontalAlgebra.gradedPart R m d ↔
      x ∈ Canon.HorizontalChordAlgebra.degree R m d := by
  rw [← map_degree_horizontalEquiv]
  exact ⟨fun ⟨y, hy, h⟩ => (horizontalEquiv R m).injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

variable (m) in
/-- The algebra of series of horizontal chord diagrams of the proofs and the official one are
isomorphic. -/
def seriesEquiv : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m) ≃ₐ[R]
    GradedCompletion (HorizontalAlgebra.gradedPart R m) :=
  Completion.equiv (horizontalEquiv R m) (horizontalEquiv_mem_gradedPart R m)

/-- The antipode of the proofs on series of horizontal chord diagrams is the official one. -/
theorem seriesEquiv_antipodeSeries
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    seriesEquiv R m (Canon.HorizontalChordAlgebra.antipodeSeries x) =
      HorizontalAntipode.antipodeSeries R m (seriesEquiv R m x) := by
  refine GradedCompletion.ext fun d => ?_
  rw [HorizontalAntipode.antipodeSeries, GradedCompletion.component_mapL, seriesEquiv,
    Completion.component_equiv, Completion.component_equiv,
    Canon.HorizontalChordAlgebra.component_antipodeSeries, horizontalEquiv_antipode]

end Published2.Links.HorizontalChord
