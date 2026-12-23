import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.MultiplicativePoints
import Canon.Lemmas.RingTheory.Nilpotent.Log

/-!
# Unipotent points of the multiplicative group

A point of the multiplicative group with values in an algebra `T` is a unit of `T`; in
characteristic zero those that are `1` on the reduced algebra are the exponentials of the
nilpotent elements.

## Main definitions

* `AlgebraicGeometry.MultiplicativePoint.value`: the unit of a point.
* `AlgebraicGeometry.MultiplicativePoint.expPoint`: the point of an exponential.

## Main results

* `AlgebraicGeometry.MultiplicativePoint.expPoint_add`: exponentials of sums.
* `AlgebraicGeometry.MultiplicativePoint.expPoint_log`: unipotent points are exponentials.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AlgebraicGeometry.MultiplicativePoint

open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

variable {k : Type u} [CommRing k] {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T']
  [Algebra k T']

/-- The unit of `T` of a point with values in `T`. -/
def value (g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k) : T :=
  (Scheme.ΓSpecIso (CommRingCat.of T)).hom (coordinate g)

/-- A point is determined by its unit. -/
theorem value_injective {g g' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k}
    (h : value g = value g') : g = g' :=
  coordinate_injective
    ((Scheme.ΓSpecIso (CommRingCat.of T)).commRingCatIsoToRingEquiv.injective h)

/-- The unit of a product. -/
theorem value_mul (g g' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k) :
    value (g * g') = value g * value g' := by
  rw [value, coordinate_mul]
  exact map_mul _ _ _

/-- The unit of `1`. -/
theorem value_one :
    value (1 : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k) = 1 := by
  rw [value, coordinate_one]
  exact map_one _

/-- The unit of a point is natural. -/
theorem value_comp (φ : T →ₐ[k] T')
    (g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k) :
    value (algHomEquivSpec φ ≫ g) = φ (value g) := by
  rw [value, coordinate_comp]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom)) (coordinate g)

/-- Every unit is the unit of a point. -/
theorem exists_value_eq (v : Tˣ) :
    ∃ g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k, value g = (v : T) := by
  obtain ⟨g, hg⟩ := exists_coordinate_eq (k := k)
    (Z := (Spec (.of T)).asOver (Spec (.of k)))
    (Units.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom.toMonoidHom v)
  refine ⟨g, ?_⟩
  rw [value, hg]
  exact (Scheme.ΓSpecIso (CommRingCat.of T)).commRingCatIsoToRingEquiv.apply_symm_apply _

/-- A point that is `1` modulo an ideal has its unit `1` modulo the ideal. -/
theorem value_sub_one_mem {I : Ideal T}
    {g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k}
    (hg : algHomEquivSpec (Ideal.Quotient.mkₐ k I) ≫ g = 1) : value g - 1 ∈ I := by
  have e := congrArg value hg
  rw [value_comp, value_one, Ideal.Quotient.mkₐ_eq_mk] at e
  rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]

variable [Algebra ℚ T] [Algebra ℚ T']

open Classical in
/-- The point of the exponential of a nilpotent element, and `1` at other elements. -/
def expPoint (a : T) : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k :=
  if h : IsNilpotent a then (exists_value_eq (IsNilpotent.isUnit_exp h).unit).choose else 1

/-- The unit of the point of an exponential. -/
theorem value_expPoint {a : T} (ha : IsNilpotent a) :
    value (expPoint (k := k) a) = IsNilpotent.exp a := by
  rw [expPoint, dif_pos ha]
  exact (exists_value_eq (IsNilpotent.isUnit_exp ha).unit).choose_spec

/-- The point of the exponential of zero. -/
theorem expPoint_zero : expPoint (k := k) (0 : T) = 1 :=
  value_injective (by rw [value_expPoint .zero, value_one, IsNilpotent.exp_zero])

/-- **The exponential of a sum is the product of the exponentials.** -/
theorem expPoint_add {a b : T} (ha : IsNilpotent a) (hb : IsNilpotent b) :
    expPoint (k := k) (a + b) = expPoint a * expPoint b :=
  value_injective (by
    rw [value_mul, value_expPoint ha, value_expPoint hb,
      value_expPoint ((Commute.all a b).isNilpotent_add ha hb),
      IsNilpotent.exp_add_of_commute (Commute.all a b) ha hb])

/-- The point of an exponential is natural. -/
theorem comp_expPoint (φ : T →ₐ[k] T') {a : T} (ha : IsNilpotent a) :
    algHomEquivSpec φ ≫ expPoint a = expPoint (k := k) (φ a) :=
  value_injective (by
    rw [value_comp, value_expPoint ha, value_expPoint (ha.map φ)]
    exact IsNilpotent.map_exp ha φ.toRingHom)

/-- **A unipotent point is the exponential of the logarithm of its unit.** -/
theorem expPoint_log {g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k}
    (hg : IsNilpotent (value g - 1)) :
    expPoint (IsNilpotent.logUnipotent (value g)) = g :=
  value_injective (by
    rw [value_expPoint (IsNilpotent.isNilpotent_logUnipotent _),
      IsNilpotent.exp_logUnipotent hg])

end AlgebraicGeometry.MultiplicativePoint

end
