import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CarriedCentralEnd
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CarriedFamily
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralContexts
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.TransparentFamily
import Canon.Lemmas.FurtherNotions.WittEquivalence.BraidedEquivalences

/-!
# The centre of a simplex of the Morita 4-category

A simplex of the 4-groupoid of objects of the Morita 4-category is a string of Witt equivalences
over its central endomorphisms.

## Main results

* `FurtherNotions.MugerFibre.IsMoritaSimplex.exists_context`: simplices are strings of Witt equivalences
  over a symmetric multifusion category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion TensorCat
open FurtherProofs.MultifusionClassification

namespace FurtherNotions.MugerFibre.IsMoritaSimplex

variable {k : Type w} [Field k] {n : ℕ} {D : LinearGrayCat.{w, u} k (Fin (n + 1))}
  (hD : IsMoritaSimplex D)
include hD

/-- The endomorphisms of the units are multifusion categories. -/
theorem isMultifusion (i : Fin (n + 1)) : IsMultifusion k (D.EndUnit i) :=
  isMultifusion_end (hD.isFiniteSemisimple (D.unit i) (D.unit i)) fun f => hD.hasAdjoints f

/-- Central endomorphisms are determined at each object. -/
theorem isDeterminedAt (o : Fin (n + 1)) : FurtherProofs.Cells.IsDeterminedAt D o where
  isFiniteSemisimple _ _ := hD.isFiniteSemisimple
  generates_unit := hD.generates_unit o
  exists_isCondensate i j := by
    obtain ⟨x⟩ := hD.nonempty i j
    obtain ⟨-, y, hyx⟩ := hD.hasDuals x
    obtain ⟨f, g, S, R, h⟩ := exists_condensation_unit (hD.isMultifusion j) hyx
      (fun f => hD.hasAdjoints f) fun e he => by
        have := (hD.two_dominant y).2.1
        exact (D.centralRight y).map_injective (DrinfeldCenter.hom_ext
          (he.trans ((D.actRight y).map_zero _ _).symm))
    exact ⟨x, y, 1, fun _ => PUnit.unit, fun _ => f, fun _ => g, fun _ => S, fun _ => R,
      (Fin.sum_univ_one _).trans h⟩

/-- Transparent endomorphisms of the units come from central endomorphisms. -/
theorem exists_centralEnd {o : Fin (n + 1)} {z : D.EndUnit o} (hz : mugerCenter (D.EndUnit o) z) :
    ∃ c : D.CentralEnd, Nonempty (c.app o ≅ z) := by
  have ho := hD.isDeterminedAt o
  choose b ψ hψ using exists_transparent_family hD ho hz
  choose θ hθ using fun (i j : Fin (n + 1)) (y : D.hom i j) =>
    exists_descended (fun {j} => ψ j) (fun {j} _ _ => hψ j) ho y
  exact FurtherProofs.Cells.exists_centralEnd_of_family ho (fun {j} => ψ j)
    (fun {j} _ _ => hψ j) (fun {i j} => θ i j) fun {i j} => hθ i j

/-- The endomorphisms of the units are nondegenerate over the central endomorphisms. -/
theorem isNondegenerateOver_eval (i : Fin (n + 1)) :
    IsNondegenerateOver k ((CentralEnd.ofFunctor (k := k) (𝟭 D.CentralEnd)).fn i) := by
  have hi := hD.isDeterminedAt i
  refine ⟨hD.isMultifusion i, (CentralEnd.ofFunctor (𝟭 D.CentralEnd)).linear i,
    ⟨⟨fun ν => hi.exists_hom_app ν⟩, ⟨fun h => hi.hom_eq_of_app h⟩⟩, ?_⟩
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨c, ⟨e⟩⟩
    exact (mugerCenter _).prop_of_iso e (LinearGrayCat.CentralEnd.mugerCenter_app c i)
  · obtain ⟨c, ⟨e⟩⟩ := hD.exists_centralEnd hz
    exact ⟨c, ⟨e⟩⟩

/-- A simplex is a string of Witt equivalences over its central endomorphisms. -/
theorem exists_context_centralEnd : ∃ X : ContextOver k D.CentralEnd n, X.1.toGrayCat = D :=
  let ⟨X, hX⟩ := (exists_contextOver_iff ⟨D, CentralEnd.ofFunctor (𝟭 _)⟩).2
    ⟨hD, hD.isNondegenerateOver_eval⟩
  ⟨X, congrArg CentralCat.toGrayCat hX⟩

omit hD in
/-- **Simplices of the Morita 4-category** are strings of Witt equivalences over a symmetric
multifusion category. -/
theorem exists_context {k : Type 1} [Field k] {D : LinearGrayCat.{1, 1} k (Fin (n + 1))}
    (hD : IsMoritaSimplex D) : ∃ (A : SymmetricMultifusion k) (X : ContextOver.{1, 1, 1, 1} k
      A.carrier n), X.1.toGrayCat = D :=
  ⟨{ carrier := D.CentralEnd
     isMultifusion := (hD.isNondegenerateOver_eval 0).isMultifusion_source
     symmetry := SymmetricCategory.symmetry }, hD.exists_context_centralEnd⟩

end FurtherNotions.MugerFibre.IsMoritaSimplex
