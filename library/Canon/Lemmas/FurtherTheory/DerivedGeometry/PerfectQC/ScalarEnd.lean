import Canon.Lemmas.DerivedGeometry.DGModule.SingleTuples
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeTuples

/-!
# Multiplication by scalars on free tuples

An element of the ground ring multiplies the free modules over every simplicial algebra, naturally
in the algebra and multiplicatively in the element.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.scalarEnd ι c`, with `scalarEnd_comp`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {n : ℕ} (ι : Fin n → Type u)

/-- Multiplication of the coefficients by a scalar. -/
def scalarCoefficient (c : k) (A : CommAlgCat.{u} k) (σ : Type u) :
    (freeModule A σ).toDGModule.carrier →+ (freeModule A σ).toDGModule.carrier :=
  Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft (algebraMap k A c))

/-- The coefficients of a multiple. -/
theorem scalarCoefficient_apply (c : k) (A : CommAlgCat.{u} k) (σ : Type u)
    (x : (freeModule A σ).toDGModule.carrier) (i : σ) :
    DFunLike.coe (F := σ →₀ A) (scalarCoefficient c A σ x) i =
      algebraMap k A c * DFunLike.coe (F := σ →₀ A) x i :=
  rfl

/-- Multiplication by a scalar on the free modules over an algebra. -/
def scalarHom (c : k) (A : CommAlgCat.{u} k) :
    (freeModuleTuples ι).obj A ⟶ (freeModuleTuples ι).obj A where
  algHom := degreeZeroHom (𝟙 A)
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear (degreeZeroHom (𝟙 A)).hom
    (fun b : Fin n => (freeModule A (ι b)).toDGModule) a (ModuleTuple.fibre_id a)
    ((freeModule A (ι a)).toDGModule) (scalarCoefficient c A (ι a))
    (fun {m x} hx i => by
      have h := Submodule.smul_mem _ c (hx i)
      rw [Algebra.smul_def] at h
      exact h)
    (fun r x => Finsupp.ext fun i => by
      change algebraMap k A c * (r * DFunLike.coe (F := ι a →₀ A) x i) =
        r * (algebraMap k A c * DFunLike.coe (F := ι a →₀ A) x i)
      exact mul_left_comm _ _ _)
    (fun x => (congrArg (scalarCoefficient c A (ι a)) (freeModule_d A x)).trans
      ((map_zero _).trans (freeModule_d A _).symm))

/-- The value of the multiplication at a position. -/
theorem extend_scalarHom (c : k) (A : CommAlgCat.{u} k) (a : Fin n)
    (ha : a ∈ fibre (scalarHom ι c A).indexHom a) (x : (freeModule A (ι a)).toDGModule.carrier) :
    ((scalarHom ι c A).maps a).extend ha x = scalarCoefficient c A (ι a) x := by
  refine MultilinearMap.extend_ofSemilinear (φ := (degreeZeroHom (𝟙 A)).hom)
    (M := fun b : Fin n => (freeModule A (ι b)).toDGModule)
    (N := (freeModule A (ι a)).toDGModule) (ModuleTuple.fibre_id.{u} a) ha
    (scalarCoefficient c A (ι a)) (fun {m x} hx i => ?_) (fun r x => ?_) (fun x => ?_) x
  · have h := Submodule.smul_mem _ c (hx i)
    rw [Algebra.smul_def] at h
    exact h
  · exact Finsupp.ext fun i => mul_left_comm (algebraMap k A c) r
      (DFunLike.coe (F := ι a →₀ A) x i)
  · exact (congrArg (scalarCoefficient c A (ι a)) (freeModule_d A x)).trans
      ((map_zero _).trans (freeModule_d A _).symm)

/-- Multiplications compose by multiplying the scalars. -/
theorem scalarHom_comp (c d : k) (A : CommAlgCat.{u} k) :
    scalarHom ι c A ≫ scalarHom ι d A = scalarHom ι (c * d) A := by
  refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) (Category.comp_id _) fun a x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) • scalarCoefficient d A (ι a)
      (scalarCoefficient c A (ι a) (x a).val) = scalarCoefficient (c * d) A (ι a) (x a).val
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · refine Finsupp.ext fun i => ?_
    exact ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm).trans
      (congrArg (· * _) (map_mul (algebraMap k A) c d).symm)
  · rintro b - e - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : e = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

/-- Multiplication is natural in the algebra. -/
theorem scalarHom_naturality (c : k) {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (freeModuleTuples ι).map φ ≫ scalarHom ι c B =
      scalarHom ι c A ≫ (freeModuleTuples ι).map φ := by
  refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun a x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) • scalarCoefficient c B (ι a)
      (coefficientMap φ (ι a) (x a).val) =
    (Int.negOnePow (crossing _ _ _) : ℤ) • coefficientMap φ (ι a)
      (scalarCoefficient c A (ι a) (x a).val)
  refine congrArg _ (Finsupp.ext fun i => ?_)
  exact ((map_mul φ.hom _ _).trans (congrArg (· * _) (φ.hom.commutes c))).symm

/-- Multiplication by a scalar, as an endomorphism of free tuples. -/
def scalarEnd (c : k) : freeTuples (k := k) ι ⟶ freeTuples ι where
  app B := ObjectProperty.homMk
    { app := fun m => scalarHom ι c (B.obj m)
      naturality := fun _ _ f => scalarHom_naturality ι c (B.map f) }
  naturality _ _ φ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m =>
    scalarHom_naturality ι c (φ.app m)))

/-- Multiplications compose by multiplying the scalars, over every simplicial algebra. -/
theorem scalarEnd_comp (c d : k) :
    scalarEnd (k := k) ι c ≫ scalarEnd ι d = scalarEnd ι (c * d) :=
  NatTrans.ext (funext fun B => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m =>
    scalarHom_comp ι c d (B.obj m))))

end DerivedGeometry.SimplicialModuleTuple

end
