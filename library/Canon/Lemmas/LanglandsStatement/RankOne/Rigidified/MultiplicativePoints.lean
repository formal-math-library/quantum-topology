import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Characters

/-!
# Points of the multiplicative group are invertible functions

A morphism from a scheme over `k` to `Spec k[ℤ]` is given by the inverse image of the coordinate,
an invertible global function; products of points give products of functions.

## Main definitions

* `AlgebraicGeometry.MultiplicativePoint.coordinate`: the function of a point.

## Main results

* `AlgebraicGeometry.MultiplicativePoint.coordinate_mul`, `coordinate_injective`,
  `exists_coordinate_eq`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv
open scoped MonObj

namespace AlgebraicGeometry.MultiplicativePoint

open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

variable {k : Type u} [CommRing k] {Z Z' : Over (Spec (CommRingCat.of k))}

attribute [local instance] SplitTorus.globalAlgebra

/-- The function of a point of the multiplicative group: the inverse image of the coordinate. -/
def coordinate (g : Z ⟶ multiplicativeGroup k) : Γ(Z.left, ⊤) :=
  g.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv
    (AddMonoidAlgebra.single (1 : ℤ) 1))

/-- The function of a point pulls back along morphisms. -/
theorem coordinate_comp (q : Z' ⟶ Z) (g : Z ⟶ multiplicativeGroup k) :
    coordinate (q ≫ g) = q.left.appTop (coordinate g) :=
  rfl

/-- The point of an algebra map. -/
def ofAlgHom (φ : WithConv (LaurentPolynomial k →ₐ[k] Γ(Z.left, ⊤))) :
    Z ⟶ multiplicativeGroup k :=
  SplitTorus.toSpecGlobal Z ≫ Spec.mapMulEquiv φ

/-- Points of algebra maps multiply by convolution. -/
theorem ofAlgHom_mul (φ ψ : WithConv (LaurentPolynomial k →ₐ[k] Γ(Z.left, ⊤))) :
    ofAlgHom (φ * ψ) = ofAlgHom φ * ofAlgHom ψ := by
  rw [ofAlgHom, map_mul, MonObj.comp_mul]
  rfl

/-- The function of the point of an algebra map is the value on the coordinate. -/
theorem coordinate_ofAlgHom (φ : WithConv (LaurentPolynomial k →ₐ[k] Γ(Z.left, ⊤))) :
    coordinate (ofAlgHom φ) = φ.ofConv (AddMonoidAlgebra.single (1 : ℤ) 1) :=
  congrArg (fun f => f.hom (AddMonoidAlgebra.single (1 : ℤ) (1 : k)))
    (SplitTorus.ΓSpecIso_inv_toSpecΓ_SpecMap (CommRingCat.ofHom φ.ofConv.toRingHom))

/-- Every point is the point of an algebra map. -/
theorem exists_ofAlgHom_eq (g : Z ⟶ multiplicativeGroup k) : ∃ φ, ofAlgHom φ = g := by
  let a : CommRingCat.of (LaurentPolynomial k) ⟶ Γ(Z.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv ≫ g.left.appTop
  have hg : Z.left.toSpecΓ ≫ Spec.map a = g.left :=
    SplitTorus.toSpecΓ_SpecMap_ΓSpecIso_inv_appTop g.left
  refine ⟨toConv { a.hom with commutes' := fun c => ?_ }, Over.OverMorphism.ext hg⟩
  have e : CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)) ≫ a =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Z.hom.appTop := by
    rw [← SplitTorus.ΓSpecIso_inv_toSpecΓ_SpecMap (X := Z.left)
      (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)) ≫ a), Spec.map_comp,
      ← Category.assoc Z.left.toSpecΓ, hg]
    exact congrArg (fun f ↦ _ ≫ Scheme.Hom.appTop f) (Over.w g)
  exact congrArg (fun f => f.hom c) e

/-- The function of a product is the product of the functions. -/
theorem coordinate_mul (g g' : Z ⟶ multiplicativeGroup k) :
    coordinate (g * g') = coordinate g * coordinate g' := by
  obtain ⟨φ, rfl⟩ := exists_ofAlgHom_eq g
  obtain ⟨ψ, rfl⟩ := exists_ofAlgHom_eq g'
  rw [← ofAlgHom_mul, coordinate_ofAlgHom, coordinate_ofAlgHom, coordinate_ofAlgHom]
  simp [-LaurentPolynomial.single_eq_C_mul_T]

/-- The function of the unit is `1`. -/
theorem coordinate_one : coordinate (1 : Z ⟶ multiplicativeGroup k) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_ofAlgHom_eq (1 : Z ⟶ multiplicativeGroup k)
  have h : ofAlgHom (1 : WithConv (LaurentPolynomial k →ₐ[k] Γ(Z.left, ⊤))) =
      (1 : Z ⟶ multiplicativeGroup k) := by
    rw [ofAlgHom, map_one, MonObj.comp_one]
  rw [← h, coordinate_ofAlgHom]
  simp

/-- The function of a point is invertible. -/
theorem isUnit_coordinate (g : Z ⟶ multiplicativeGroup k) : IsUnit (coordinate g) :=
  isUnit_iff_exists_inv.2 ⟨coordinate g⁻¹, by
    rw [← coordinate_mul, mul_inv_cancel, coordinate_one]⟩

/-- A point is determined by its function. -/
theorem coordinate_injective {g g' : Z ⟶ multiplicativeGroup k}
    (h : coordinate g = coordinate g') : g = g' := by
  obtain ⟨φ, rfl⟩ := exists_ofAlgHom_eq g
  obtain ⟨ψ, rfl⟩ := exists_ofAlgHom_eq g'
  rw [coordinate_ofAlgHom, coordinate_ofAlgHom] at h
  refine congrArg ofAlgHom (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  induction x using AddMonoidAlgebra.induction_on with
  | of n =>
    have e := MonoidHom.ext_mint
      (f := (φ.ofConv : LaurentPolynomial k →* Γ(Z.left, ⊤)).comp (AddMonoidAlgebra.of k ℤ))
      (g := (ψ.ofConv : LaurentPolynomial k →* Γ(Z.left, ⊤)).comp (AddMonoidAlgebra.of k ℤ)) h
    exact DFunLike.congr_fun e (Multiplicative.ofAdd n)
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, hx]

/-- Every invertible function is the function of a point. -/
theorem exists_coordinate_eq (v : Γ(Z.left, ⊤)ˣ) :
    ∃ g : Z ⟶ multiplicativeGroup k, coordinate g = (v : Γ(Z.left, ⊤)) :=
  ⟨ofAlgHom (toConv (AddMonoidAlgebra.lift k Γ(Z.left, ⊤) ℤ
      ((Units.coeHom _).comp (zpowersHom _ v)))), by
    rw [coordinate_ofAlgHom]
    simp [-LaurentPolynomial.single_eq_C_mul_T]⟩

end AlgebraicGeometry.MultiplicativePoint

end
