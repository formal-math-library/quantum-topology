import Canon.Lemmas.SharedLemmasB.Proofs.NegligibleTemperleyLieb
import Canon.Lemmas.TensorCat.NegligibleQuotient

/-!
# Negligible morphisms

`Canon.IsNegligible` is the notion of negligible morphism for any pivotal category: the trace of
the composite with each morphism in the opposite direction vanishes.
`TemperleyLiebB.IsNegligible` is the same notion for the Temperley–Lieb category, with the Markov
trace in place of the trace of a pivotal structure. The two agree on every morphism of the
Temperley–Lieb category, where each object is its own dual through the nested cups and caps. For
a linear spherical category, the members of the tensor ideal
`CategoryTheory.TensorIdeal.negligible` are the negligible morphisms too.

## Main results

* `Published.Links.NegligibleMorphism.isNegligible_iff`: the agreement in the Temperley–Lieb
  category.
* `Published.Links.NegligibleMorphism.mem_negligible_iff`: the agreement in spherical categories.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published.Links.NegligibleMorphism

/-- `Canon.IsNegligible` and `TemperleyLiebB.IsNegligible` agree on all morphisms of the
Temperley–Lieb category, over every commutative ring and for every loop value: a morphism is
negligible for the trace of the pivotal structure given by cups and caps exactly when it is
negligible for the Markov trace. -/
theorem isNegligible_iff {k : Type u} [CommRing k] {δ : k} {a b : TemperleyLiebB.TLCat k δ}
    (x : a ⟶ b) :
    letI := PivotalCategoryB.toOther (TemperleyLiebB.TLCat k δ)
    Canon.IsNegligible x ↔ TemperleyLiebB.IsNegligible k δ x :=
  SharedLemmasB.isNegligible_iff_temperleyLieb (m := a) (n := b) x

/-- In a spherical linear category, the morphisms in the tensor ideal
`CategoryTheory.TensorIdeal.negligible` are those that satisfy `Canon.IsNegligible`. -/
theorem mem_negligible_iff {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] {X Y : C} (f : X ⟶ Y) :
    letI := PivotalCategoryB.toOther C
    f ∈ (TensorIdeal.negligible k C).hom X Y ↔ Canon.IsNegligible f := by
  refine (TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f).trans
    (forall_congr' fun g => Eq.congr_left ?_)
  rw [PivotalCategoryB.leftTrace_comp_comm]
  exact IsSpherical.leftTrace_eq_rightTrace (g ≫ f)

end Published.Links.NegligibleMorphism
