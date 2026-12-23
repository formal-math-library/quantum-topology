import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InverseOverBase

/-!
# Natural equivalence over the base of an inner fibration

For maps into a quasicategory that is inner fibred over a base, natural equivalence over the base
is symmetric and transitive: the transformations compose over a prism of the base with constant
long side.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_trans`: transitivity.
* `LanglandsSpectral.areNaturallyEquivalentOver_symm`: symmetry.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace LanglandsSpectral

variable {K X S : SSet.{u}} [Quasicategory X] {q : X ⟶ S} {F G H : K ⟶ X}

/-- Natural equivalence over the base of an inner fibration is transitive. -/
theorem areNaturallyEquivalentOver_trans (h : AreNaturallyEquivalentOver q F G)
    (h' : AreNaturallyEquivalentOver q G H) : AreNaturallyEquivalentOver q F H := by
  have := h.innerFibration
  obtain ⟨a, a₀, a₁, aq, ha⟩ := h.exists_invertibleTransformation
  obtain ⟨b, b₀, b₁, bq, hb⟩ := h'.exists_invertibleTransformation
  have e : G ≫ q = F ≫ q := by rw [← a₁, Category.assoc, aq, ι₁_fst_assoc]
  obtain ⟨c, c₀, c₁, cq, hc⟩ := InfinityCat.exists_transformation_over_of_prism (r := q) a b
    (a₁.trans b₀.symm) (fst K Δ[2] ≫ F ≫ q) (by rw [whiskerLeft_fst_assoc, aq])
    (by rw [whiskerLeft_fst_assoc, bq, e]) (whiskerLeft_fst_assoc _ _ _) ha hb
  exact areNaturallyEquivalentOver_of_transformation c (c₀.trans a₀) (c₁.trans b₁) cq hc

/-- Natural equivalence over the base of an inner fibration is symmetric. -/
theorem areNaturallyEquivalentOver_symm (h : AreNaturallyEquivalentOver q F G) :
    AreNaturallyEquivalentOver q G F := by
  have := h.innerFibration
  obtain ⟨a, a₀, a₁, aq, ha⟩ := h.exists_invertibleTransformation
  obtain ⟨a', a'₀, a'₁, hcls, ha'⟩ := MapEdge.exists_cls_comp_eq_id a a₀ a₁ ha
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := (MapEdge.cls_comp_cls_iff a' a (fst K Δ[1] ≫ G) a'₀ a'₁ a₀ a₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [hcls, MapEdge.cls_fst])
  have e : G ≫ q = F ≫ q := by rw [← a₁, Category.assoc, aq, ι₁_fst_assoc]
  have hid : IsInvertibleTransformation (fst K Δ[1] ≫ F) := fun k =>
    isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ k)) (component_fst_comp F k).symm
      (isInvertibleEdge_id (F.app _ k))
  obtain ⟨c, c₀, c₁, cq, hc⟩ := InfinityCat.exists_transformation_over_of_prism (r := q) a'
    (fst K Δ[1] ≫ F) (by rw [a'₁, ι₀_fst_assoc]) (τ ≫ q) (t := F ≫ q)
    (by rw [← Category.assoc, τ₂])
    (by rw [← Category.assoc, τ₀, aq, Category.assoc])
    (by rw [← Category.assoc, τ₁, Category.assoc, e]) ha' hid
  exact areNaturallyEquivalentOver_of_transformation c (c₀.trans a'₀)
    (c₁.trans (ι₁_fst_assoc _ _)) (cq.trans (by rw [e])) hc

end LanglandsSpectral
