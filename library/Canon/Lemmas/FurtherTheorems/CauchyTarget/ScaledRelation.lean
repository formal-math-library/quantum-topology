/-
Scalar multiples of the cells of a braided linear category make no braided category.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.EquivalenceLaws
import Canon.Lemmas.FurtherTheorems.CauchyTarget.OfBraided
import Canon.Lemmas.FurtherTheorems.CauchyTarget.ScaledCell

/-!
# Scaled cells

Let `K` be the cells of a braided linear category `A`.  The multiple of one of the 2-cells of `K` by
a scalar other than `1`, with the other cells of `K`, makes no braided monoidal category.

* `not_isBraidedEquivalenceOf_scaled_braiding`, `not_isBraidedEquivalenceOf_scaled_associator`,
  `not_isBraidedEquivalenceOf_scaled_leftUnitor`, `not_isBraidedEquivalenceOf_scaled_rightUnitor`.
-/

universe u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory HandleCalculus.CompletedTensor

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k) {A : TwoVect.{u, u, u + 1} k}
  {m : V.monoidal.tensorObj A A ⟶ A} {e : V.monoidal.tensorUnit.unit ⟶ A}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {E : C ≌ Ob A}

/-- The self-braiding of the unit object of `C` gives the identity: the braiding isomorphism of
the cells at the image of the unit object, twice, is the identity. -/
theorem braidObj_unit_of_isBraidedEquivalenceOf (h : IsBraidedEquivalenceOf V m e α l r c E) :
    (braidObj V m c (E.functor.obj (𝟙_ C)) (E.functor.obj (𝟙_ C))).hom = 𝟙 _ := by
  obtain ⟨_, _, τ, _, _, _, _, _, hbraid⟩ := h
  have h1 : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id]
  rw [← cancel_epi (τ (𝟙_ C) (𝟙_ C)).hom, Category.comp_id, ← hbraid, h1, E.functor.map_id,
    Category.id_comp]

/-- Cells which make a braided monoidal category satisfy the triangle equation. -/
theorem triangle_hom_of_isBraidedEquivalenceOf (h : IsBraidedEquivalenceOf V m e α l r c E)
    (x y : Ob A) :
    (assocObj V m α x ((linFunctor e).obj V.unitObj) y).hom ≫
        mulHom V m (𝟙 x) (leftUnitObj V m e l y).hom =
      mulHom V m (rightUnitObj V m e r x).hom (𝟙 y) :=
  congrArg Iso.hom
    ((triangleLaw_iff V generatesSummands_id).1 (laws_of_isBraidedEquivalenceOf V h).2.1 x y)

/-- The braiding isomorphism is linear in the braiding 2-cell. -/
theorem braidObj_scaleCell (a : kˣ) (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) (x y : Ob A) :
    (braidObj V m (scaleCell a c) x y).hom = (a : k) • (braidObj V m c x y).hom :=
  Linear.smul_comp _ _ _ _ _ _

variable {V} [MonoidalCategory (Ob A)] [BraidedCategory (Ob A)]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- An object isomorphic to one with trivial self-braiding has trivial self-braiding. -/
theorem braiding_self_of_iso {x y : Ob A} (i : x ≅ y) (h : (β_ y y).hom = 𝟙 _) :
    (β_ x x).hom = 𝟙 _ := by
  rw [← cancel_mono (i.hom ⊗ₘ i.hom), ← BraidedCategory.braiding_naturality, h,
    Category.comp_id, Category.id_comp]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- The braiding isomorphism which the cells of a braided category give is trivial exactly
where the self-braiding is. -/
theorem braidObj_self_eq_id_iff (K : BraidedCells V A) (x : Ob A) :
    (braidObj V K.m K.c x x).hom = 𝟙 _ ↔ (β_ x x).hom = 𝟙 _ := by
  rw [K.braid_eq]
  simp only [Iso.trans_hom, Iso.symm_hom]
  constructor <;> intro h
  · simpa using congrArg (fun t => (K.μ x x).hom ≫ t ≫ (K.μ x x).inv) h
  · simp [h]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- The product of two objects isomorphic to the unit object is not zero when the unit object is
not. -/
theorem id_mul_ne_zero (h1 : 𝟙 (𝟙_ (Ob A)) ≠ 0) (K : BraidedCells V A) {x y : Ob A}
    (i : x ≅ 𝟙_ (Ob A)) (j : y ≅ 𝟙_ (Ob A)) : 𝟙 (mulObj V K.m x y) ≠ 0 := fun h0 => by
  let f : mulObj V K.m x y ≅ 𝟙_ (Ob A) :=
    (K.μ x y).symm ≪≫ MonoidalCategory.tensorIso i j ≪≫ λ_ (𝟙_ (Ob A))
  apply h1
  rw [← f.inv_hom_id, ← Category.id_comp f.hom, h0, Limits.zero_comp, Limits.comp_zero]

/-- Cells which differ from those of a braided category by a scalar `a ≠ 1` on the braiding
2-cell alone give no braided monoidal category at all: no equivalence from any braided category
satisfies the relation. -/
theorem not_isBraidedEquivalenceOf_scaled_braiding (h1 : 𝟙 (𝟙_ (Ob A)) ≠ 0)
    (K : BraidedCells V A) {a : kˣ} (ha : a ≠ 1) (E : C ≌ Ob A) :
    ¬ IsBraidedEquivalenceOf V K.m K.e K.α K.l K.r (scaleCell a K.c) E := fun h => by
  have h2 := braidObj_unit_of_isBraidedEquivalenceOf V h
  obtain ⟨_, _, _, u₀, _⟩ := h
  let x := E.functor.obj (𝟙_ C)
  let i : x ≅ 𝟙_ (Ob A) := u₀ ≪≫ K.ν.symm
  rw [braidObj_scaleCell, (braidObj_self_eq_id_iff K x).2 (braiding_self_of_iso i
    (by rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id]))] at h2
  have h3 : ((a : k) - 1) • 𝟙 (mulObj V K.m x x) = 0 := by
    rw [sub_smul, one_smul, h2, sub_self]
  exact id_mul_ne_zero h1 K i i
    ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun e => ha (Units.ext e)))

/-- The triangle of the cells of a braided category, at two objects. -/
theorem triangle_braidedCells (K : BraidedCells V A) (x y : Ob A) :
    (assocObj V K.m K.α x ((linFunctor K.e).obj V.unitObj) y).hom ≫
        mulHom V K.m (𝟙 x) (leftUnitObj V K.m K.e K.l y).hom =
      mulHom V K.m (rightUnitObj V K.m K.e K.r x).hom (𝟙 y) :=
  triangle_hom_of_isBraidedEquivalenceOf V K.isBraidedEquivalenceOf_refl x y

/-- Only the scalar `1` fixes an isomorphism onto the product of two objects isomorphic to the unit
object. -/
theorem eq_one_of_smul_eq (h1 : 𝟙 (𝟙_ (Ob A)) ≠ 0) (K : BraidedCells V A) {x z : Ob A}
    (i : x ≅ 𝟙_ (Ob A)) (f : z ≅ mulObj V K.m x x) {a : kˣ} (h : (a : k) • f.hom = f.hom) :
    a = 1 := by
  have h4 : ((a : k) - 1) • f.hom = 0 := by rw [sub_smul, one_smul, h, sub_self]
  by_contra ha
  have h5 := (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 fun e => ha (Units.ext e))
  refine id_mul_ne_zero h1 K i i ?_
  rw [← f.inv_hom_id, h5, Limits.comp_zero]

/-- Cells which differ from those of a braided category by a scalar `a ≠ 1` on the associator
2-cell alone give no braided monoidal category at all: the triangle fails. -/
theorem not_isBraidedEquivalenceOf_scaled_associator (h1 : 𝟙 (𝟙_ (Ob A)) ≠ 0)
    (K : BraidedCells V A) {a : kˣ} (ha : a ≠ 1) (E : C ≌ Ob A) :
    ¬ IsBraidedEquivalenceOf V K.m K.e (scaleCell a K.α) K.l K.r K.c E := fun h => by
  have h2 := triangle_hom_of_isBraidedEquivalenceOf V h (E.functor.obj (𝟙_ C)) (E.functor.obj (𝟙_ C))
  obtain ⟨_, _, _, u₀, _⟩ := h
  let x := E.functor.obj (𝟙_ C)
  have hs : (assocObj V K.m (scaleCell a K.α) x ((linFunctor K.e).obj V.unitObj) x).hom =
      (a : k) • (assocObj V K.m K.α x ((linFunctor K.e).obj V.unitObj) x).hom := by
    simp only [assocObj, Iso.trans_hom, appIso_scaleCell_hom]
    erw [Linear.smul_comp, Linear.comp_smul]
  rw [hs, Linear.smul_comp, triangle_braidedCells] at h2
  exact ha (eq_one_of_smul_eq h1 K (u₀ ≪≫ K.ν.symm)
    (mulIso V K.m (rightUnitObj V K.m K.e K.r x) (Iso.refl x)) h2)

/-- Cells which differ from those of a braided category by a scalar `a ≠ 1` on the left unit
2-cell alone give no braided monoidal category at all: the triangle fails. -/
theorem not_isBraidedEquivalenceOf_scaled_leftUnitor (h1 : 𝟙 (𝟙_ (Ob A)) ≠ 0)
    (K : BraidedCells V A) {a : kˣ} (ha : a ≠ 1) (E : C ≌ Ob A) :
    ¬ IsBraidedEquivalenceOf V K.m K.e K.α (scaleCell a K.l) K.r K.c E := fun h => by
  have h2 := triangle_hom_of_isBraidedEquivalenceOf V h (E.functor.obj (𝟙_ C)) (E.functor.obj (𝟙_ C))
  obtain ⟨_, _, _, u₀, _⟩ := h
  let x := E.functor.obj (𝟙_ C)
  have hs : (leftUnitObj V K.m K.e (scaleCell a K.l) x).hom =
      (a : k) • (leftUnitObj V K.m K.e K.l x).hom := by
    simp only [leftUnitObj, Iso.trans_hom, appIso_scaleCell_hom]
    erw [Linear.smul_comp, Linear.comp_smul]
  have hm : mulHom V K.m (𝟙 x) ((a : k) • (leftUnitObj V K.m K.e K.l x).hom) =
      (a : k) • mulHom V K.m (𝟙 x) (leftUnitObj V K.m K.e K.l x).hom :=
    (congrArg (linFunctor K.m).map (pureHom_smul_right V.box _ _ _)).trans
      ((linFunctor K.m).map_smul _ _)
  rw [hs, hm, Linear.comp_smul, triangle_braidedCells] at h2
  exact ha (eq_one_of_smul_eq h1 K (u₀ ≪≫ K.ν.symm)
    (mulIso V K.m (rightUnitObj V K.m K.e K.r x) (Iso.refl x)) h2)

/-- Cells which differ from those of a braided category by a scalar `a ≠ 1` on the right unit
2-cell alone give no braided monoidal category at all: the triangle fails. -/
theorem not_isBraidedEquivalenceOf_scaled_rightUnitor (h1 : 𝟙 (𝟙_ (Ob A)) ≠ 0)
    (K : BraidedCells V A) {a : kˣ} (ha : a ≠ 1) (E : C ≌ Ob A) :
    ¬ IsBraidedEquivalenceOf V K.m K.e K.α K.l (scaleCell a K.r) K.c E := fun h => by
  have h2 := triangle_hom_of_isBraidedEquivalenceOf V h (E.functor.obj (𝟙_ C)) (E.functor.obj (𝟙_ C))
  obtain ⟨_, _, _, u₀, _⟩ := h
  let x := E.functor.obj (𝟙_ C)
  have hs : (rightUnitObj V K.m K.e (scaleCell a K.r) x).hom =
      (a : k) • (rightUnitObj V K.m K.e K.r x).hom := by
    simp only [rightUnitObj, Iso.trans_hom, appIso_scaleCell_hom]
    erw [Linear.smul_comp, Linear.comp_smul]
  have hm : mulHom V K.m ((a : k) • (rightUnitObj V K.m K.e K.r x).hom) (𝟙 x) =
      (a : k) • mulHom V K.m (rightUnitObj V K.m K.e K.r x).hom (𝟙 x) :=
    (congrArg (linFunctor K.m).map (pureHom_smul_left V.box _ _ _)).trans
      ((linFunctor K.m).map_smul _ _)
  rw [hs, hm, triangle_braidedCells] at h2
  exact ha (eq_one_of_smul_eq h1 K (u₀ ≪≫ K.ν.symm)
    (mulIso V K.m (rightUnitObj V K.m K.e K.r x) (Iso.refl x)) h2.symm)

end FurtherTheorems.CauchyTarget
