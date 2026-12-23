/-
A functor from a relative nerve to the strings of a preordered monoid is determined by its strings.
-/
import Canon.Lemmas.InfinityTwo.OrderedCells

/-!
# Functors to the strings of a preordered monoid are determined by their strings

The strings of elements of a preordered commutative monoid form a diagram of nerves of preorders on
`Δᵒᵖ`. A simplex of such a nerve is determined by its vertices. So a functor over `Δᵒᵖ` into the
relative nerve of this diagram is determined by its values on vertices, and a functor between
relative nerves by its strings.

## Main results

* `AdditionalLemmas.RelativeNerve.exists_valueIncl_eq`: every vertex of a relative nerve lies in a value.
* `AdditionalLemmas.eq_of_vertices`, `AdditionalLemmas.eq_of_valueString`: the two extensionality statements.
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

namespace AdditionalLemmas

open Export (RelativeNerveSimplex relativeNerve)

/-- Every vertex of a relative nerve is a vertex of the value at its object. -/
theorem RelativeNerve.exists_valueIncl_eq {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    (a : (relativeNerve F) _⦋0⦌) :
    ∃ (i : I) (x : (F.obj i) _⦋0⦌), (valueIncl F i).app _ x = a := by
  let s : RelativeNerveSimplex F ⦋0⦌ := a
  have ha : a ∈ (InfinityCat.fibre (Export.relativeNerve.proj F ≫ 𝟙 (nerve I))
      ((𝟙 (nerve I) : nerve I ⟶ _).app _ (objVertex (s.chain.obj 0)))).obj (op ⦋0⦌) :=
    (InfinityCat.vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)
  exact ⟨s.chain.obj 0, (fibreValueIso F (𝟙 (nerve I)) (s.chain.obj 0)).inv.app _ ⟨a, ha⟩,
    congrArg Subtype.val (congr($(NatTrans.congr_app
      (fibreValueIso F (𝟙 (nerve I)) (s.chain.obj 0)).inv_hom_id _)
      (⟨a, ha⟩ : (InfinityCat.fibre (Export.relativeNerve.proj F ≫ 𝟙 (nerve I))
        ((𝟙 (nerve I) : nerve I ⟶ _).app _ (objVertex (s.chain.obj 0))) : SSet.{u}) _⦋0⦌)))⟩

variable {M : Type u} [CommMonoid M] [Preorder M]

/-- Maps over `Δᵒᵖ` into the relative nerve of the strings that agree on vertices are equal. -/
theorem eq_of_vertices {K : SSet.{u}} {b : K ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ)}
    {σ τ : K ⟶ relativeNerve (AsSmall.down ⋙ monoidChainNerve M)}
    (hσ : σ ≫ Export.relativeNerve.proj _ = b) (hτ : τ ≫ Export.relativeNerve.proj _ = b)
    (h : ∀ a : K _⦋0⦌, σ.app _ a = τ.app _ a) : σ = τ := by
  refine hom_ext hσ hτ fun k a => nerve.ext_of_isThin (funext fun i => ?_)
  let ψ : ⦋0⦌ ⟶ k := SimplexCategory.const ⦋0⦌ k i
  have h₀ : (Family.ofHom σ hσ).val ⦋0⦌ (K.map ψ.op a) =
      (Family.ofHom τ hτ).val ⦋0⦌ (K.map ψ.op a) := lastValue_eq_of_eq (h _) _
  have h₁ := (((Family.ofHom σ hσ).compat ψ a).symm.trans (congrArg
    ((((AsSmall.down ⋙ monoidChainNerve M).map (lastTransition b ψ a)).app (op ⦋0⦌))) h₀)).trans
      ((Family.ofHom τ hτ).compat ψ a)
  exact congrArg (fun c : ComposableArrows (MonoidChain M _) 0 => c.obj 0) h₁

/-- Functors from a relative nerve to the strings with the same strings are equal. -/
theorem eq_of_valueString {P : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    {σ τ : relativeNerve P ⟶ relativeNerve (AsSmall.down ⋙ monoidChainNerve M)}
    (hσ : σ ≫ Export.relativeNerve.proj _ = Export.relativeNerve.proj P)
    (hτ : τ ≫ Export.relativeNerve.proj _ = Export.relativeNerve.proj P)
    (h : ∀ i x, valueString σ hσ i x = valueString τ hτ i x) : σ = τ := by
  refine eq_of_vertices hσ hτ fun a => ?_
  obtain ⟨i, x, rfl⟩ := RelativeNerve.exists_valueIncl_eq a
  have h₁ := congr($(NatTrans.congr_app (RelativeNerve.valueMap_valueIncl σ hσ i) (op ⦋0⦌)) x)
  have h₂ := congr($(NatTrans.congr_app (RelativeNerve.valueMap_valueIncl τ hτ i) (op ⦋0⦌)) x)
  refine h₁.symm.trans ((congrArg ((valueIncl _ i).app (op ⦋0⦌)) ?_).trans h₂)
  exact (nerveEquiv (C := MonoidChain M (AsSmall.down.obj i).unop.len)).injective (h i x)

end AdditionalLemmas
