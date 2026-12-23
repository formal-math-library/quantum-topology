import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.MonoidNerveEdges

/-!
# The monoidal functor of a monoid homomorphism

A homomorphism of monoids applied entry by entry is a monoidal functor between the monoidal
infinity-categories of the monoids.

## Main results

* `FurtherTheory.MonoidHomNerve.map`, `map_vertex`, `isMonoidalFunctor_map`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat InfinityCat.MonoidNerve

namespace FurtherTheory.MonoidHomNerve

variable {K M : Type u} [Monoid K] [Monoid M] (φ : K →* M)

/-- Ordered products commute with a homomorphism. -/
theorem barMap_comp_hom {m k : ℕ} (α : Fin (m + 1) →o Fin (k + 1)) (x : Fin k → K) :
    barMap α (φ ∘ x) = φ ∘ barMap α x := by
  funext j
  simp only [barMap, segProd, Function.comp_apply, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  by_cases h : i < k <;> simp [h]

/-- The natural transformation of bar constructions given by a homomorphism. -/
def barHom : barFunctor.{u} K ⟶ barFunctor.{u} M where
  app _ := ↾fun x => φ ∘ x
  naturality _ _ α := by
    ext x
    exact (barMap_comp_hom φ (α.unop 0).toOrderHom x).symm

/-- The map of a homomorphism: it applies the homomorphism to each entry. -/
def map : nerve (barFunctor.{u} K).Elements ⟶ nerve (barFunctor.{u} M).Elements :=
  nerveMap (CategoryOfElements.map (barHom φ))

/-- The map applies the homomorphism to each entry of a family. -/
theorem map_vertex {n : ℕ} (a : Fin n → K) :
    (map φ).app _ (vertex K a) = vertex M (φ ∘ a) :=
  nerveMap_app_mk₀ _ _

/-- It is a monoidal functor. -/
theorem isMonoidalFunctor_map : IsMonoidalFunctor (proj K) (proj M) (map φ) :=
  ⟨rfl, fun _ _ => isCoCartesianEdge_nerveMap_π _ _⟩

end FurtherTheory.MonoidHomNerve
