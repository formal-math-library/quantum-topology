import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.Quasicategory.NerveArrows
import Mathlib.CategoryTheory.Elements

/-!
# Maps into the nerve of a category of elements

A map into the nerve of the category of elements of a functor is determined by its projection
and its value at a strongly initial vertex of its source.

## Main results

* `InfinityCat.elementsNerve_hom_ext_of_isStronglyInitial`.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- An arrow of elements is determined by its source and its projection. -/
theorem composableArrows_elements_ext {C : Type u} [Category.{v} C] (G : C ⥤ Type w)
    {σ τ : ComposableArrows G.Elements 1}
    (h₀ : σ.obj 0 = τ.obj 0) (h : σ ⋙ CategoryOfElements.π G = τ ⋙ CategoryOfElements.π G) :
    σ = τ := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective σ
  obtain ⟨a', b', f', rfl⟩ := ComposableArrows.mk₁_surjective τ
  obtain rfl : a = a' := h₀
  obtain ⟨c, x⟩ := b
  obtain ⟨c', x'⟩ := b'
  obtain ⟨g, hg⟩ := f
  obtain ⟨g', hg'⟩ := f'
  obtain rfl : c = c' := congrArg (fun F : ComposableArrows C 1 => F.obj 1) h
  obtain rfl : g = g' := (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv h)
  obtain rfl : x = x' := hg.symm.trans hg'
  rfl

variable {K : SSet.{max u v}}

/-- **Extensionality.** Maps into the nerve of a category of elements over the same map to the
base agree when they agree at a strongly initial vertex. -/
theorem elementsNerve_hom_ext_of_isStronglyInitial {C : Type (max u v)} [Category.{v} C]
    (G : C ⥤ Type v) {a b : K ⟶ (nerve G.Elements : SSet.{max u v})}
    (h : a ≫ nerveMap (CategoryOfElements.π G) = b ≫ nerveMap (CategoryOfElements.π G))
    {x : K _⦋0⦌} (hx : IsStronglyInitial x) (hab : a.app _ x = b.app _ x) : a = b := by
  have hπ : ∀ (n : SimplexCategoryᵒᵖ) (z : K.obj n),
      (a.app n z : ComposableArrows G.Elements _) ⋙ CategoryOfElements.π G =
        (b.app n z : ComposableArrows G.Elements _) ⋙ CategoryOfElements.π G := fun n z =>
    congrArg (fun m : K ⟶ nerve C => m.app n z) h
  have h₀ : ∀ v : K _⦋0⦌, a.app _ v = b.app _ v := fun v => by
    obtain ⟨f⟩ := hx.nonempty_edge v
    have e : a.app _ f.edge = b.app _ f.edge := composableArrows_elements_ext G
      (congrArg (fun F : ComposableArrows G.Elements 0 => F.obj 0)
        ((f.map a).src_eq.trans (hab.trans (f.map b).src_eq.symm))) (hπ _ _)
    exact (f.map a).tgt_eq.symm.trans
      ((congrArg ((nerve G.Elements : SSet.{max u v}).δ 0) e).trans (f.map b).tgt_eq)
  refine nerve.hom_ext_of_edges h₀ fun e => composableArrows_elements_ext G ?_ (hπ _ _)
  exact congrArg (fun F : ComposableArrows G.Elements 0 => F.obj 0)
    (((δ_naturality_apply a 1 e).symm.trans (h₀ _)).trans (δ_naturality_apply b 1 e))

end InfinityCat
