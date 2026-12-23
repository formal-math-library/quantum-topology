import Canon.Lemmas.InfinityCat.LocalObjects.LocalEquivalence
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations

/-!
# The infinity-category of spaces has small fillers

The vertices of a simplex of the coherent nerve of the Kan complexes determine its objects, and
between given small Kan complexes there is only a small set of maps in each dimension.  So the
fillers of a boundary form a small set (Lurie, *Higher topos theory*, Section 5.4.1).

## Main results

* `FoundationalLemmas.SigmaInfinity.hasSmallFillers_spaces`: spaces have small fillers.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace FoundationalLemmas.SigmaInfinity

open CoherentNerve.Subdiagram (objAt small_diagrams)

/-- **Spaces have small fillers.** -/
theorem hasSmallFillers_spaces :
    InfinityCat.HasSmallFillers.{u} infinityCategoryOfSpaces.{u} := by
  intro n σ
  let D : (Δ[n + 1] : SSet.{u + 1}).Subcomplex := ∂Δ[n + 1]
  let R : Set (Δ[n + 1] ⟶ infinityCategoryOfSpaces.{u}) := {f | D.ι ≫ f = σ}
  refine ⟨R, ?_, fun r hr => hr, fun f hf => ⟨f, hf, InfinityCat.RelHomotopic.refl _ f⟩⟩
  let σ' : (D : SSet.{u + 1}) ⟶ SimplicialNerve InfinityCat.Kan.{u} := σ
  have hD : ∀ a : (Δ[n + 1] : SSet.{u + 1}) _⦋0⦌, a ∈ D.obj (op ⦋0⦌) := fun a => by
    simp [D, boundary_obj_eq_univ]
  let V : Set InfinityCat.Kan.{u} := Set.range fun a : (D : SSet.{u + 1}) _⦋0⦌ => objAt σ' a
  have : Small.{u} ((Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :=
    InfinityCat.small_obj_stdSimplex (n + 1) _
  have : Small.{u} ((D : SSet.{u + 1}) _⦋0⦌) := inferInstanceAs
      (Small.{u} {a // a ∈ D.obj (op ⦋0⦌)})
  have : Small.{u} V := small_range _
  have := small_diagrams (K := (Δ[n + 1] : SSet.{u + 1}))
    (InfinityCat.small_obj_stdSimplex (n + 1)) V
  exact small_of_injective
    (β := {p : (Δ[n + 1] : SSet.{u + 1}) ⟶ SimplicialNerve InfinityCat.Kan.{u} //
      ∀ a, objAt p a ∈ V})
    (f := fun r : R => ⟨(r.1 :), fun a => ⟨⟨a, hD a⟩, by
      have h : D.ι ≫ r.1 = σ := r.2
      change objAt σ' ⟨a, hD a⟩ = objAt (D.ι ≫ r.1) ⟨a, hD a⟩
      exact congrArg (fun φ : (D : SSet.{u + 1}) ⟶ SimplicialNerve InfinityCat.Kan.{u} =>
        objAt φ ⟨a, hD a⟩) h.symm⟩⟩)
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

end FoundationalLemmas.SigmaInfinity
