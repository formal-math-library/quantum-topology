import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FurtherTheory.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.OrderedMonoidSections

/-!
# Morphisms of algebras in an ordered monoid

An inequality between two algebras in the monoidal category of an ordered monoid is a morphism
of algebras, and a morphism in the nerve of an order gives an inequality.

## Main results

* `FurtherTheory.OrderedAlgebraMorphisms.nonempty_edge`
* `FurtherTheory.OrderedAlgebraMorphisms.le_of_edge_scalar`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.OrderedAction InfinityCat.MonoidBar

namespace FurtherTheory.OrderedAlgebraMorphisms

variable {G : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  {a b : G} (ha₁ : 1 ≤ a) (ha₂ : a * a ≤ a) (hb₁ : 1 ≤ b) (hb₂ : b * b ≤ b)

/-- An inequality, as a transformation of constant families. -/
def algebraTransformation (h : a ≤ b) : algebraFunctor a ha₁ ha₂ ⟶ algebraFunctor b hb₁ hb₂ where
  app x := ⟨𝟙 x, le_of_eq_of_le
    (congrArg (fun φ : (orderedBarFunctor G).obj x ⟶ _ => φ fun _ => a)
      ((orderedBarFunctor G).map_id x)) fun _ => h⟩
  naturality _ _ f := Subtype.ext ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- The transformation lies over the identity. -/
theorem nerveHomotopy_comp_proj (h : a ≤ b) :
    nerveHomotopy (algebraTransformation ha₁ ha₂ hb₁ hb₂ h) ≫ orderedBarProj G =
      fst (NDelta.{u} 1) Δ[1] := by
  have he : transformationFunctor (algebraTransformation ha₁ ha₂ hb₁ hb₂ h) ⋙
        OrderedElements.π (orderedBarFunctor G) =
      CategoryTheory.Prod.snd (Fin 2) (DeltaN.{u} 1)ᵒᵖ := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, x⟩
      fin_cases i <;> rfl
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨g, f⟩
      fin_cases i <;> fin_cases j
      · exact heq_of_eq (Category.id_comp f)
      · exact heq_of_eq (Category.comp_id f)
      · exact absurd (leOfHom g) (not_le.2 Fin.zero_lt_one)
      · exact heq_of_eq (Category.id_comp f)
  ext Δ σ
  exact congrArg
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv σ.2)).toFunctor.prod' σ.1 ⋙ ·) he

/-- An inequality gives a morphism of algebras. -/
theorem nonempty_edge (h : a ≤ b)
    (α β : (DeltaAlg (𝟙 (NDelta.{u} 1)) (orderedBarProj G) : SSet.{u}) _⦋0⦌)
    (hα : α.1 = homVertexEquiv _ _ (algebraSection a ha₁ ha₂))
    (hβ : β.1 = homVertexEquiv _ _ (algebraSection b hb₁ hb₂)) : Nonempty (Edge α β) :=
  SectionEdges.nonempty_edge_of_cylinder (orderedBarProj G) (𝟙 _) _
    (nerveHomotopy (algebraTransformation ha₁ ha₂ hb₁ hb₂ h))
    ((nerveHomotopy_comp_proj ha₁ ha₂ hb₁ hb₂ h).trans (Category.comp_id _).symm) _ _
    ((congrArg (homVertexEquiv _ _) (ι₀_nerveHomotopy _)).trans hα.symm)
    ((congrArg (homVertexEquiv _ _) (ι₁_nerveHomotopy _)).trans hβ.symm)

/-- A morphism of underlying objects is an inequality. -/
theorem le_of_edge_scalar (e : Edge (scalar G a) (scalar G b)) : a ≤ b := by
  let i := (OrderedElements.fibreIso (orderedBarFunctor G) (level.{u} 1)).inv
  have hv : ∀ c : G, i.app _ (scalar G c) = nerveEquiv.symm ⟨fun _ => c⟩ := fun c =>
    congrFun (congrArg (fun φ : nerve (OrderedElements.Fibre (orderedBarFunctor G) (level.{u} 1)) ⟶
        _ => ⇑(φ.app (op ⦋0⦌)))
      (OrderedElements.fibreIso (orderedBarFunctor G) (level.{u} 1)).hom_inv_id)
      (nerveEquiv.symm ⟨fun _ => c⟩)
  exact (nerve.homEquiv ((e.map i).ofEq (hv a) (hv b))).down (0 : Fin 1)

end FurtherTheory.OrderedAlgebraMorphisms
