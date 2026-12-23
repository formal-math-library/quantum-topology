/-
The associativity of a split algebra with the products in the other order.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.ModuleHoms

/-!
# Linear 1-morphisms on the right

For the products in the other order the associativity of a split algebra is the inverse.  So the
1-morphisms that are linear on the right commute with the multiplications on the right.

## Main definitions

* `SplitAlgebra.Product.mulRight`: the multiplication on the right.
* `SplitAlgebra.Product.IsLinearRight f`: the 1-morphism `f` is linear on the right.

## Main results

* `SplitAlgebra.Product.cell_associator_reverse`: the associativity for the other order.
* `SplitAlgebra.Product.IsLinearRight.exists_commute`: 1-morphisms that are linear on the right
  commute with the multiplications.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.SplitAlgebra.Product

open Cells (left right tensorLeft tensorRight mapFun)
open Algebroid.ModuleHom (left_of_arr right_of_arr cell_of_cell component mem_maps)

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {S : SplitAlgebra D}
  (P : S.Product) (P' : S.reverse.Product) (h : P'.prod = P.prod)

omit h in
/-- Inverse interchange depends only on the first 1-morphism with its ends. -/
theorem crossInv_of_arr_left {a a' c c' b b' : D.hom 0 0} {f : a ⟶ a'} {f' : c ⟶ c'}
    (h : arr f = arr f') (g : b ⟶ b') : Cells.crossInv D f g = Cells.crossInv D f' g := by
  cases h
  rfl

include h in
/-- The multiplication on the unit, for the products in the other order. -/
theorem arr_mulAt_reverse : arr (P'.mulAt (D.unit 0)) = arr P.prod :=
  P'.arr_mulAt_unit.trans (congrArg arr h)

include h in
/-- With the products in the other order the inverse of the associativity is unital. -/
theorem isUnital_associator_inv :
    P'.multiplication.IsUnital (P'.mulAt (D.unit 0)) (Cells.cell P.associator.inv) := by
  let ρ : S.freeAfter S.obj ≫ P.prod ≅ 𝟙 S.obj :=
    castIso P'.unit (congrArg (fun p => arr (S.freeAfter S.obj ≫ p)) h) rfl
  have hρ : Cells.cell ρ.hom = Cells.cell P'.unit.hom := cell_of_cell (cell_castIso_hom _ _ _)
  have e := P.associator_rightUnit ρ
  have e₁ : Cells.cell P.associator.inv * Cells.cell P.associator.hom = 1 := by
    rw [← Cells.cell_comp, Iso.inv_hom_id, Cells.cell_id]
  have e₂ := congrArg (left (leftArr D S.obj (leftArr D S.obj (arr S.free))).hom) e₁
  rw [map_mul, map_one] at e₂
  have e₃ : left (leftArr D S.obj (leftArr D S.obj (arr S.free))).hom
      (Cells.cell P.associator.inv) * (right P.prod (Cells.crossInv D P.prod S.free) *
        left P.prod (Cells.cell ρ.hom)) = right P.prod (tensorLeft D S.obj (Cells.cell ρ.hom)) := by
    rw [← e, ← mul_assoc, e₂, one_mul]
  have e₄ := P.arr_mulAt_reverse P' h
  change left (S.reverse.freeAt _) (Cells.cell P.associator.inv) *
      right (P'.mulAt (D.unit 0)) (Cells.cell (freeAtSwap S.reverse (P'.mulAt (D.unit 0))).hom) *
        left (P'.mulAt (D.unit 0)) (Cells.cell (P'.unitAt (D.unit 0)).hom) =
    right (P'.mulAt (D.unit 0)) (Cells.cell (P'.unitAt _).hom) * 1
  refine (mul_assoc _ _ _).trans (Eq.trans (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_))
    (e₃.trans (Eq.trans ?_ (mul_one _).symm)))
  · refine DFunLike.congr_fun (left_of_arr ((S.arr_freeAfter _).trans
      (Eq.trans ?_ (leftArr_leftArr D _ _ _).symm))) _
    exact congrArg (fun x => leftArr D (D.tensor x S.obj) (arr S.free)) (D.unit_tensor S.obj)
  · exact (congrArg _ (cell_freeAtSwap _)).trans ((DFunLike.congr_fun (right_of_arr e₄) _).trans
      (congrArg _ ((cross_reverse _ _).trans (crossInv_of_arr_left (D := D) e₄ S.free))))
  · refine (congrArg _ (P'.cell_unitAt _)).trans ((DFunLike.congr_fun (left_of_arr e₄) _).trans
      (congrArg _ ?_))
    exact (Cells.tensorLeft_unit D _).trans hρ.symm
  · refine Eq.trans ?_ (congrArg _ (P'.cell_unitAt _)).symm
    refine Eq.trans ?_ (DFunLike.congr_fun (right_of_arr e₄) _).symm
    exact (congrArg _ (congrArg _ hρ)).trans (congrArg (fun x => right P.prod (tensorLeft D x _))
      (D.unit_tensor S.obj).symm)

include h in
/-- With the products in the other order the associativity is the inverse. -/
theorem cell_associator_reverse :
    Cells.cell P'.associator.hom = Cells.cell P.associator.inv := by
  refine Multiplication.IsUnital.unique P'.isUnital_associator ⟨_, rfl⟩
    (P.isUnital_associator_inv P' h)
      ⟨castCell P.associator.inv ?_ ?_, cell_of_cell (cell_castCell _ _ _)⟩
  · refine (arr_comp_eq _ _).trans (Eq.trans (congrArg₂ hcomp ?_ ?_) (arr_comp_eq _ _).symm)
    · refine (congrArg (leftArr D S.obj) P.arr_mulAt_unit).trans (Eq.trans ?_ (P'.arr_mulAt _).symm)
      exact (congrArg₂ (leftArr D) (D.unit_tensor S.obj) (congrArg arr h)).symm
    · exact P.arr_mulAt_unit.trans (P.arr_mulAt_reverse P' h).symm
  · refine (arr_comp_eq _ _).trans (Eq.trans (congrArg₂ hcomp ?_ ?_) (arr_comp_eq _ _).symm)
    · refine (P.arr_mulAt _).trans
        ((congrArg (rightArr D · (arr P.prod)) (D.tensor_unit _)).trans ?_)
      exact congrArg (rightArr D S.obj) (P.arr_mulAt_reverse P' h).symm
    · exact P.arr_mulAt_unit.trans (P.arr_mulAt_reverse P' h).symm

omit h in
/-- The multiplication on the right. -/
def mulRight (c : D.hom 0 0) : D.tensor (D.tensor c S.obj) S.obj ⟶ D.tensor c S.obj := P'.mulAt c

variable {c d : D.hom 0 0} {f : D.tensor c S.obj ⟶ D.tensor d S.obj}

omit h in
/-- A 1-morphism between free modules on the right is linear. -/
def IsLinearRight (f : D.tensor c S.obj ⟶ D.tensor d S.obj) : Prop := P'.scalars.IsLinear f

section

variable {x y : D.hom 0 0} {P'} (hx : x = D.tensor c S.obj) (hy : y = D.tensor d S.obj) {g : x ⟶ y}

omit h in
/-- A 1-morphism is linear on the right if it has jointly faithful 2-morphisms to linear ones. -/
theorem isLinearRight_of_forall {J : Type*} {b : J → (x ⟶ y)} (π : ∀ j, g ⟶ b j)
    (hπ : ∀ {p : x ⟶ y} (θ κ : p ⟶ g), (∀ j, θ ≫ π j = κ ≫ π j) → θ = κ)
    (hb : ∀ j, P'.IsLinearRight (castArr (b j) hx hy)) : P'.IsLinearRight (castArr g hx hy) := by
  subst hx hy
  exact Multiplication.Scalars.isLinear_of_forall π hπ hb

omit h in
/-- Right adjoints of 1-morphisms that are linear on the right are linear on the right. -/
theorem isLinearRight_rightAdjoint {g' : y ⟶ x} (adj : g ⊣ g')
    (hg : P'.IsLinearRight (castArr g hx hy)) : P'.IsLinearRight (castArr g' hy hx) := by
  subst hx hy
  exact Multiplication.Scalars.IsLinear.rightAdjoint hg adj

omit h in
/-- Left adjoints of 1-morphisms that are linear on the right are linear on the right. -/
theorem isLinearRight_leftAdjoint {g' : y ⟶ x} (adj : g' ⊣ g)
    (hg : P'.IsLinearRight (castArr g hx hy)) : P'.IsLinearRight (castArr g' hy hx) := by
  subst hx hy
  exact Multiplication.Scalars.IsLinear.leftAdjoint hg adj

end

omit h in
/-- Homomorphisms preserve inverses. -/
theorem map_mul_eq_one {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) {x y : M}
    (e : x * y = 1) : φ x * φ y = 1 := by
  rw [← map_mul, e, map_one]

omit h in
/-- The inverses of two equal products. -/
theorem inverse_law {M : Type*} [Monoid M] {a b c x y z a' b' c' x' y' z' : M}
    (h : a * (b * c) = x * (y * z)) (ha : a * a' = 1) (hb : b * b' = 1) (hc : c * c' = 1)
    (hx : x' * x = 1) (hy : y' * y = 1) (hz : z' * z = 1) : z' * y' * x' = c' * b' * a' := by
  refine left_inv_eq_right_inv (a := x * (y * z)) ?_ ?_
  · rw [mul_assoc, ← mul_assoc x', hx, one_mul, mul_assoc, ← mul_assoc y', hy, one_mul, hz]
  · rw [← h, mul_assoc, mul_assoc, ← mul_assoc c, ← mul_assoc c, hc, one_mul, ← mul_assoc b, hb,
      one_mul, ha]

include h in
/-- Linear 1-morphisms on the right commute with the multiplications. -/
theorem IsLinearRight.exists_commute (hf : P'.IsLinearRight f) :
    ∃ ν : P'.mulRight c ≫ f ≅ ((D.right S.obj).map _ _).obj f ≫ P'.mulRight d,
      right (P'.mulRight d) (tensorRight D S.obj (Cells.cell ν.inv)) *
          left (((D.right S.obj).map _ _).obj (P'.mulRight c)) (Cells.cell ν.inv) *
          right f (tensorLeft D c (Cells.cell P.associator.hom)) =
        left (((D.right S.obj).map _ _).obj (((D.right S.obj).map _ _).obj f))
            (tensorLeft D d (Cells.cell P.associator.hom)) *
          right (P'.mulRight d) (Cells.cross D f P.prod) *
          left (P'.mulRight (D.tensor c S.obj)) (Cells.cell ν.inv) := by
  obtain ⟨ν, hν⟩ := P'.exists_commute hf
  have e₁ : Cells.cell ν.hom * Cells.cell ν.inv = 1 := by
    rw [← Cells.cell_comp, Iso.hom_inv_id, Cells.cell_id]
  have e₂ : Cells.cell ν.inv * Cells.cell ν.hom = 1 := by
    rw [← Cells.cell_comp, Iso.inv_hom_id, Cells.cell_id]
  have e₃ : Cells.cell P.associator.hom * Cells.cell P.associator.inv = 1 := by
    rw [← Cells.cell_comp, Iso.hom_inv_id, Cells.cell_id]
  have e₄ : Cells.cell P.associator.inv * Cells.cell P.associator.hom = 1 := by
    rw [← Cells.cell_comp, Iso.inv_hom_id, Cells.cell_id]
  rw [P.cell_associator_reverse P' h] at hν
  have h₂ : Cells.crossInv D f P'.prod * Cells.cross D f P.prod = 1 :=
    (congrArg (fun p => Cells.crossInv D f p * _) h).trans (Cells.crossInv_mul_cross D f P.prod)
  exact ⟨ν, inverse_law hν (map_mul_eq_one _ e₁) (map_mul_eq_one (right (P'.mulRight d)) h₂)
    (map_mul_eq_one (_ : MonoidHom _ _) (map_mul_eq_one (tensorLeft D d) e₄))
      (map_mul_eq_one (right f) (map_mul_eq_one (tensorLeft D c) e₃)) (map_mul_eq_one _ e₂)
        (map_mul_eq_one (right (P'.mulRight d)) (map_mul_eq_one (tensorRight D S.obj) e₂))⟩

end FurtherProofs.MultifusionClassification.SplitAlgebra.Product
