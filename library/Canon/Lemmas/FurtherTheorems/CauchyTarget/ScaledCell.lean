/-
Scalar multiples of invertible 2-cells of Cauchy complete linear categories.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Cells

/-!
# Scalar multiples of invertible 2-cells

* `FurtherTheorems.CauchyTarget.scaleCell`: the multiple of an invertible 2-cell of `2Vect_k` by an
  invertible scalar.
-/

universe u

open CategoryTheory Bicategory HandleCalculus.CompletedTensor

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] {C D : TwoVect.{u, u, u + 1} k} {F G : C ⟶ D}

/-- The multiple `a • e` of an isomorphism by an invertible scalar. -/
@[simps]
def scaleIso {A : Type*} [Category* A] [Preadditive A] [Linear k A] {x y : A} (a : kˣ) (e : x ≅ y) :
    x ≅ y where
  hom := (a : k) • e.hom
  inv := ((a⁻¹ : kˣ) : k) • e.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul, e.hom_inv_id]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.inv_mul, one_smul, e.inv_hom_id]

/-- The multiple `a • e` of an invertible 2-cell by an invertible scalar. -/
def scaleCell (a : kˣ) (e : F ≅ G) : F ≅ G :=
  homIsoMk (NatIso.ofComponents (fun x => scaleIso a (appIso e x)) fun {x y} f => by
    simp only [scaleIso_hom, Linear.comp_smul, Linear.smul_comp]
    exact congrArg ((a : k) • ·) (e.hom.hom.toNatTrans.naturality f))

/-- The components of `a • e` are the multiples of those of `e`. -/
theorem appIso_scaleCell_hom (a : kˣ) (e : F ≅ G) (x : Ob C) :
    (appIso (scaleCell a e) x).hom = (a : k) • (appIso e x).hom :=
  rfl

end FurtherTheorems.CauchyTarget
