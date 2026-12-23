import Canon.Lemmas.SharedLemmasB.Proofs.NegligibleTemperleyLieb
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Other.Proofs.Category.NegligibleQuotient
import Canon.TemperleyLieb.Negligible

/-!
# The relation modulo negligible morphisms

Two parallel morphisms of a pivotal category are related by `Canon.negligibleRel` when their
difference is negligible.  For the Temperley–Lieb category this is the official relation
`TemperleyLiebB.negligibleRel`, and for every spherical linear category over a field it is
congruence modulo the official ideal `CategoryTheory.TensorIdeal.negligible`.  The pivotal
structures are compared by `CategoryTheory.PivotalCategoryB.toOther`, which keeps the pivotal
isomorphisms.

## Main results

* `Published2.Links.Negligible.negligibleRel_temperleyLieb`
* `Published2.Links.Negligible.negligibleRel_iff_sub_mem_negligible`
-/

open CategoryTheory

universe w v u

namespace Published2.Links.Negligible

/-- Over every commutative ring and for every loop value, the relation modulo the negligible
morphisms of the pivotal Temperley–Lieb category is the official one, defined by the Markov
trace. -/
theorem negligibleRel_temperleyLieb (k : Type u) [CommRing k] (δ : k) :
    letI := PivotalCategoryB.toOther (TemperleyLiebB.TLCat k δ)
    Canon.negligibleRel (TemperleyLiebB.TLCat k δ) = TemperleyLiebB.negligibleRel k δ := by
  funext m n f g
  exact propext (SharedLemmasB.isNegligible_iff_temperleyLieb (m := m) (n := n) (f - g))

/-- In every spherical linear category over a field two parallel morphisms are related modulo the
negligible ones exactly when their difference lies in the official negligible tensor ideal. -/
theorem negligibleRel_iff_sub_mem_negligible (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] {X Y : C} (f g : X ⟶ Y) :
    letI := PivotalCategoryB.toOther C
    Canon.negligibleRel C f g ↔ f - g ∈ (TensorIdeal.negligible k C).hom X Y := by
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  refine forall_congr' fun h => ?_
  rw [PivotalCategoryB.leftTrace_comp_comm, IsSpherical.leftTrace_eq_rightTrace]
  rfl

end Published2.Links.Negligible
