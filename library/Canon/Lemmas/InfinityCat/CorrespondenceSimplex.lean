import Canon.InfinityCat.CorrespondenceFamily

/-!
# Simplices of the family on correspondences over one chain

Simplices over one chain of operators are equal when their maps out of the points are.  Stated for
the data of the simplices, so that no proof that they are simplices is compared.

## Main result

* `InfinityCat.CorrespondenceSimplex.mk_congr`
-/

universe w

open CategoryTheory MonoidalCategory

namespace InfinityCat

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- Simplices over one chain with the same map are equal. -/
theorem CorrespondenceSimplex.mk_congr {d : SimplexCategoryᵒᵖ} {σ : ComposableArrows O d.unop.len}
    {s t : partPoints ω σ ⟶ E} (h : s = t) (hs : IsCorrespondenceSection ω β p σ s)
    (ht : IsCorrespondenceSection ω β p σ t) :
    (⟨σ, ⟨s, hs⟩⟩ : CorrespondenceSimplex ω β p d) = ⟨σ, ⟨t, ht⟩⟩ := by
  subst h
  rfl

end InfinityCat
