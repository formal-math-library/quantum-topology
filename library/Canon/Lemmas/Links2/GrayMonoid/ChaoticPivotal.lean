import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Links2.GrayMonoid.Chaotic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel

/-!
# Pivotal structures on Gray monoids with exactly one 2-morphism between any two 1-morphisms

For groups `Q` and `G` the Gray monoid `Published2.GrayMonoid.chaotic Q G` is a pivotal 2-category:
the adjoint of a 1-morphism and the dual of an object are the inverses. A homomorphism `i` from `Q`
to `G` with commuting values gives the folds.

## Main definitions

* `Published2.GrayMonoid.chaoticPlanar`: the monoidal planar pivotal structure.
* `Published2.GrayMonoid.chaoticPivotal`: the pivotal structure with the folds `i`.
-/

namespace Published2.GrayMonoid

open CategoryTheory Bicategory

universe u

section

variable {Q G : Type u} [Monoid G]

/-- The 1-morphism of an equality of objects is the unit element. -/
@[simp]
theorem chaotic_eqToHom_as {x y : Chaotic Q G} (h : x = y) : (eqToHom h : x ⟶ y).as = 1 := by
  subst h
  rfl

/-- 1-morphisms are equal if their elements are. -/
theorem chaotic_hom_ext {x y : Chaotic Q G} {f g : x ⟶ y} (h : f.as = g.as) : f = g :=
  Codiscrete.ext h

/-- The element of a composite is the product. -/
@[simp]
theorem chaotic_comp_as {x y z : Chaotic Q G} (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).as = f.as * g.as :=
  (rfl)

/-- The element of an identity 1-morphism is `1`. -/
@[simp]
theorem chaotic_id_as (x : Chaotic Q G) : (𝟙 x : x ⟶ x).as = 1 :=
  (rfl)

/-- The element of the unit object is `1`. -/
@[simp]
theorem chaotic_tensorUnit_as [Monoid Q] : (chaotic Q G).tensorUnit.as = 1 :=
  (rfl)

/-- The element of a tensor product of objects is the product. -/
@[simp]
theorem chaotic_tensorObj_as [Monoid Q] (x y : Chaotic Q G) :
    ((chaotic Q G).tensorObj x y).as = x.as * y.as :=
  (rfl)

/-- Tensoring with an object on the left keeps the element of a 1-morphism. -/
@[simp]
theorem chaotic_tensorLeft_as [Monoid Q] (x : Chaotic Q G) {y z : Chaotic Q G} (f : y ⟶ z) :
    (((chaotic Q G).tensorLeft x).obj f).as = f.as :=
  (rfl)

/-- Tensoring with an object on the right keeps the element of a 1-morphism. -/
@[simp]
theorem chaotic_tensorRight_as [Monoid Q] (x : Chaotic Q G) {y z : Chaotic Q G} (f : y ⟶ z) :
    (((chaotic Q G).tensorRight x).obj f).as = f.as :=
  (rfl)

end

variable (Q G : Type u) [Group Q] [CommGroup G]

/-- The monoidal planar pivotal structure on the Gray monoid of two groups: the adjoint of a
1-morphism is its inverse. -/
def chaoticPlanar : (chaotic Q G).PlanarPivotal where
  dual f := ⟨f.as⁻¹⟩
  adj f :=
    { unit := ()
      counit := () }
  dual_id _ := congrArg Codiscrete.mk inv_one
  dual_comp f g := congrArg Codiscrete.mk (mul_inv_rev f.as g.as)
  unit_id _ := rfl
  counit_id _ := rfl
  unit_comp _ _ := rfl
  counit_comp _ _ := rfl
  dual_dual f := congrArg Codiscrete.mk (inv_inv f.as)
  mate_eq _ := rfl
  dual_tensorLeft _ _ _ _ := rfl
  dual_tensorRight _ _ _ _ := rfl
  unit_tensorLeft _ _ _ _ := rfl
  counit_tensorLeft _ _ _ _ := rfl
  unit_tensorRight _ _ _ _ := rfl
  counit_tensorRight _ _ _ _ := rfl

variable {Q G}

/-- The element of the adjoint of a 1-morphism is the inverse. -/
@[simp]
theorem chaoticPlanar_dual_as {x y : Chaotic Q G} (f : x ⟶ y) : ((chaoticPlanar Q G).dual f).as = f.as⁻¹ :=
  (rfl)

/-- The pivotal structure of a homomorphism `i`: the dual of an object is its inverse, and both
folds of an object `x` are `i x`. -/
def chaoticPivotal (i : Q →* G) : SemistrictMonoidal.Pivotal (chaoticPlanar Q G) where
  dualObj x := ⟨x.as⁻¹⟩
  coev x := ⟨i x.as⟩
  ev x := ⟨i x.as⟩
  cuspC _ := Codiscrete.iso _ _
  cuspD _ := Codiscrete.iso _ _
  swallowtail_ev x := by
    refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> apply chaotic_hom_ext <;>
      simp [SemistrictMonoidal.snake, SemistrictMonoidal.dualSnake, mul_assoc]
  swallowtail_coev x := by
    refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> apply chaotic_hom_ext <;>
      simp [SemistrictMonoidal.snake, SemistrictMonoidal.dualSnake]
  dualObj_unit := Chaotic.ext (by simp)
  dualObj_tensorObj x y := Chaotic.ext (by simp)
  coev_unit := chaotic_hom_ext (by simp)
  ev_unit := chaotic_hom_ext (by simp)
  coev_tensorObj x y := chaotic_hom_ext (by simp [mul_comm])
  ev_tensorObj x y := chaotic_hom_ext (by simp [mul_comm])
  cuspC_unit := ⟨chaotic_hom_ext (by simp [SemistrictMonoidal.snake]), rfl⟩
  cuspD_unit := ⟨chaotic_hom_ext (by simp [SemistrictMonoidal.dualSnake]), rfl⟩
  cuspC_tensorObj x y := by
    refine ⟨?_, ?_, ?_, rfl⟩ <;> apply chaotic_hom_ext <;>
      simp [SemistrictMonoidal.snake, mul_comm, mul_left_comm]
  cuspD_tensorObj x y := by
    refine ⟨?_, ?_, ?_, rfl⟩ <;> apply chaotic_hom_ext <;>
      simp [SemistrictMonoidal.dualSnake, mul_comm, mul_left_comm]
  dualObj_dualObj x := Chaotic.ext (by simp)
  dual_ev x := chaotic_hom_ext (by simp)
  mate_cuspD x := by
    refine ⟨?_, ?_, rfl⟩ <;> apply chaotic_hom_ext <;>
      simp [SemistrictMonoidal.snake, SemistrictMonoidal.dualSnake]
  twist_eq {x y} f := by
    refine ⟨(), (), ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, rfl⟩ <;>
      apply chaotic_hom_ext <;>
      simp only [SemistrictMonoidal.leftMate, SemistrictMonoidal.rightMate, SemistrictMonoidal.dualSnake,
        SemistrictMonoidal.snake, chaotic_comp_as, chaotic_eqToHom_as, chaotic_id_as, chaotic_tensorLeft_as,
        chaotic_tensorRight_as, chaoticPlanar_dual_as, map_inv] <;>
      apply Additive.ofMul.injective <;> simp only [ofMul_mul, ofMul_inv, ofMul_one] <;> abel

end Published2.GrayMonoid
