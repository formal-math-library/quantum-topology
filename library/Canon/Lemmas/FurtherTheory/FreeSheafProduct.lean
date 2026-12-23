import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeSheaves
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Products of free modules and of free sheaves

Over every simplicial algebra, multiplying coefficients takes a pair of free modules on two sets
to the free module on the product of the sets, naturally in the algebra and coCartesian over
the fold of two positions.  Hence the tensor product of two free sheaves on a prestack is the
free sheaf on the product.

## Main definitions and results

* `FurtherTheory.FreeSheafProduct.productHom`: the natural map.
* `FurtherTheory.FreeSheafProduct.exists_isCoCartesianEdge_freeSheaves_product`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open DerivedGeometry DerivedGeometry.Koszul DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace FurtherTheory.FreeSheafProduct

variable {k : Type u} [CommRing k] (σ τ : Type u)

/-- The fold of two positions. -/
def fold : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 := fun _ : Fin 2 => some (0 : Fin 1)

/-- The family of the two sets. -/
abbrev factors : Fin 2 → Type u := ![σ, τ]

/-- A pair of generators, one at each position. -/
def pair (p : σ × τ) : ∀ a : Fin 2, factors σ τ a :=
  Fin.cons (show factors σ τ 0 from p.1) (Fin.cons (show factors σ τ 1 from p.2) finZeroElim)

/-- The fibre of the fold is everything. -/
theorem fibre_fold (j : Fin 1) :
    fibre (fun _ : Fin 2 => some (0 : Fin 1)) j = Finset.univ :=
  Finset.ext fun _ => iff_of_true
    (mem_fibre.2 (congrArg some (Subsingleton.elim (α := Fin 1) _ j))) (Finset.mem_univ _)

variable (A : CommAlgCat.{u} k)

/-- The coefficients of the product of two elements of free modules. -/
def productCoeff (f : σ →₀ A) (g : τ →₀ A) : σ × τ →₀ A :=
  finsuppTensorFinsupp' A σ τ (TensorProduct.tmul A f g)

/-- The coefficient of a product of finitely supported families at a pair is the product of the
coefficients. -/
theorem productCoeff_apply (f : σ →₀ A) (g : τ →₀ A) (p : σ × τ) :
    productCoeff σ τ A f g p = f p.1 * g p.2 :=
  finsuppTensorFinsupp'_apply_apply A σ τ f g p.1 p.2

/-- The coefficients of an element of a free module. -/
abbrev coeff {ν : Type u} (x : (freeModule A ν).toDGModule.carrier) : ν →₀ A := x

/-- Multiplication of coefficients, as a map with two inputs. -/
def productMap (j : Fin 1) :
    DerivedGeometry.MultilinearMap (InducedCategory.Hom.hom
        (𝟙 (CommDGAlgCat.ofAlgebra k A) : CommDGAlgCat.ofAlgebra k A ⟶ CommDGAlgCat.ofAlgebra k A))
      (fun a : Fin 2 => (freeModule A (factors σ τ a)).toDGModule)
      (fibre (fun _ : Fin 2 => some (0 : Fin 1)) j)
      (freeModule A (σ × τ)).toDGModule where
  toFun x := productCoeff σ τ A (coeff A (x 0).val) (coeff A (x 1).val)
  mem' x := by
    rw [fibre_fold, Fin.sum_univ_two]
    intro p
    refine (congrArg (fun c => c ∈ (CommDGAlgCat.ofAlgebra k A).obj.deg _)
      (productCoeff_apply σ τ A _ _ p)).mpr ?_
    refine (congrArg (fun n => _ ∈ (CommDGAlgCat.ofAlgebra k A).obj.deg n) ?_).mp
      (SetLike.GradedMul.mul_mem ((x 0).mem p.1) ((x 1).mem p.2))
    change ((x 0).degree - 0) + ((x 1).degree - 0) = (x 0).degree + (x 1).degree - 0
    simp
  congr' h := by
    rw [h 0 (fibre_fold j ▸ Finset.mem_univ _), h 1 (fibre_fold j ▸ Finset.mem_univ _)]
  map_add' {a} _ x n u v hu hv := by
    refine Finsupp.ext fun p => ?_
    change productCoeff σ τ A _ _ p = productCoeff σ τ A _ _ p + productCoeff σ τ A _ _ p
    simp only [productCoeff_apply]
    fin_cases a
    · simp [DGModule.slot]; exact add_mul (R := A) _ _ _
    · simp [DGModule.slot]; exact mul_add (R := A) _ _ _
  map_smul' {a} _ x e r hr := by
    refine Finsupp.ext fun p => ?_
    change productCoeff σ τ A _ _ p =
      (((e * before _ a fun b => (x b).degree).negOnePow : ℤ) •
        ((r : A) • productCoeff σ τ A _ _ : σ × τ →₀ A)) p
    rw [Finsupp.smul_apply, Finsupp.smul_apply]
    simp only [productCoeff_apply, smul_eq_mul]
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      fin_cases a
      · simp [DGModule.slot]; exact mul_assoc (r : A) _ _
      · simp [DGModule.slot]; exact mul_left_comm _ (r : A) _
    · have h0 : (r : A) = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg he hr
      subst h0
      rw [zero_mul, smul_zero]
      fin_cases a
      · refine mul_eq_zero_of_left ?_ _
        simp [DGModule.slot]
        exact zero_mul _
      · refine mul_eq_zero_of_right _ ?_
        simp [DGModule.slot]
        exact zero_mul _
  d_apply' x := by
    refine (freeModule_d A _).trans (Finset.sum_eq_zero fun a _ => ?_).symm
    refine smul_eq_zero_of_right _ (Finsupp.ext fun p => ?_)
    change productCoeff σ τ A _ _ p = 0
    rw [productCoeff_apply]
    fin_cases a
    · refine mul_eq_zero_of_left ?_ _
      simp only [DGModule.slot]
      exact congrArg (fun y : σ →₀ A => y p.1) (freeModule_d A (x 0).val)
    · refine mul_eq_zero_of_right _ ?_
      simp only [DGModule.slot]
      exact congrArg (fun y : τ →₀ A => y p.2) (freeModule_d A (x 1).val)

/-- Multiplication, from the pair of free modules to the free module on the product. -/
def multiply :
    (freeModuleTuples (factors σ τ)).obj A ⟶
      (freeModuleTuples fun _ : Fin 1 => σ × τ).obj A where
  algHom := 𝟙 _
  indexHom := fun _ : Fin 2 => some (0 : Fin 1)
  maps := productMap σ τ A

variable {A}

/-- Multiplication commutes with a change of coefficients. -/
theorem coefficientMap_productCoeff {B : CommAlgCat.{u} k} (φ : A ⟶ B) (f : σ →₀ A)
    (g : τ →₀ A) :
    coeff B (coefficientMap φ (σ × τ) (productCoeff σ τ A f g)) =
      productCoeff σ τ B (coeff B (coefficientMap φ σ f)) (coeff B (coefficientMap φ τ g)) := by
  refine Finsupp.ext fun p => ?_
  rw [productCoeff_apply]
  refine (congrArg φ.hom (productCoeff_apply σ τ A f g p)).trans ?_
  exact map_mul φ.hom _ _

/-- Multiplication is natural in the algebra. -/
theorem multiply_naturality {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (freeModuleTuples (factors σ τ)).map φ ≫ multiply σ τ B =
      multiply σ τ A ≫ (freeModuleTuples fun _ : Fin 1 => σ × τ).map φ := by
  refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun j x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) •
      productCoeff σ τ B (coefficientMap φ σ (x (0 : Fin 2)).val)
        (coefficientMap φ τ (x (1 : Fin 2)).val) =
    (Int.negOnePow (crossing _ _ _) : ℤ) •
      coefficientMap φ (σ × τ)
        (productCoeff σ τ A (coeff A (x (0 : Fin 2)).val) (coeff A (x (1 : Fin 2)).val))
  rw [crossing_eq_zero, crossing_eq_zero]
  · exact congrArg _ (coefficientMap_productCoeff σ τ φ _ _).symm
  · rintro a - b - ⟨-, i, i', -, -, h⟩
    exact absurd h ((Subsingleton.elim (α := Fin 1) i' i) ▸ lt_irrefl _)
  · rintro a - b - ⟨hab, i, i', hi, hi', h⟩
    obtain rfl : a = i := Option.some_injective _ hi
    obtain rfl : b = i' := Option.some_injective _ hi'
    exact lt_asymm hab h

variable (k) in
/-- Multiplication, naturally in the simplicial algebra. -/
def productHom : freeTuples (k := k) (factors σ τ) ⟶ freeTuples fun _ : Fin 1 => σ × τ where
  app B := ObjectProperty.homMk
    { app := fun m => multiply σ τ (B.obj m)
      naturality := fun _ _ f => multiply_naturality σ τ (B.map f) }
  naturality _ _ φ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m =>
    multiply_naturality σ τ (φ.app m)))

/-- Multiplication is strongly coCartesian: pairs of generators are the generators of the
product. -/
theorem isStronglyCocartesian_productHom (B : SimplicialObject (CommAlgCat.{u} k)) :
    (base k).IsStronglyCocartesian ((base k).map ((productHom k σ τ).app B))
      ((productHom k σ τ).app B) :=
  isStronglyCocartesian_of_levelwise _ fun m => ModuleTuple.isLevelLift_of_generators
    (fun a : Fin 2 => freeModule (B.obj m) (factors σ τ a))
    (fun _ : Fin 1 => freeModule (B.obj m) (σ × τ)) _
    (fun j =>
      { toFun := fun p a => pair σ τ p a.1
        invFun := fun g => (g ⟨(0 : Fin 2), fibre_fold j ▸ Finset.mem_univ _⟩,
          g ⟨(1 : Fin 2), fibre_fold j ▸ Finset.mem_univ _⟩)
        left_inv := fun _ => rfl
        right_inv := fun g => funext fun ⟨a, ha⟩ => by fin_cases a <;> rfl })
    fun j b => by
      refine DGModule.Homog.ext ?_ ?_
      · change ∑ a ∈ fibre (fun _ : Fin 2 => some (0 : Fin 1)) j, DGModule.Homog.degree
          (genTuple (M := fun a : Fin 2 => freeModule (B.obj m) (factors σ τ a)) _ a) = (0 : ℤ)
        exact Finset.sum_eq_zero fun a ha => congrArg DGModule.Homog.degree
          (genTuple_of_mem (k := k)
            (M := fun a : Fin 2 => freeModule (B.obj m) (factors σ τ a)) _ ha)
      · have hg : ∀ a : Fin 2, a ∈ fibre (fun _ : Fin 2 => some (0 : Fin 1)) j := fun a =>
          fibre_fold j ▸ Finset.mem_univ a
        refine (congrArg₂ (fun p q => productCoeff σ τ (B.obj m) p q)
          (congrArg DGModule.Homog.val (genTuple_of_mem
            (M := fun a : Fin 2 => freeModule (B.obj m) (factors σ τ a)) _ (hg 0)))
          (congrArg DGModule.Homog.val (genTuple_of_mem
            (M := fun a : Fin 2 => freeModule (B.obj m) (factors σ τ a)) _ (hg 1)))).trans ?_
        refine (finsuppTensorFinsupp'_single_tmul_single (B.obj m) σ τ _ _ 1 1).trans ?_
        rw [one_mul]
        rfl

/-- **The tensor product of two free sheaves is the free sheaf on the product.** -/
theorem exists_isCoCartesianEdge_freeSheaves_product (Y : Prestack k) :
    ∃ e : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋1⦌,
      (Prestack.qcProj Y).app _ e = (nerve.edgeMk fold.{u}).edge ∧
      (Prestack.QCTensor Y : SSet.{u + 1}).δ 1 e =
        SSet.yonedaEquiv (freeSheaves (factors σ τ) Y) ∧
      (Prestack.QCTensor Y : SSet.{u + 1}).δ 0 e = (freeSheaf (σ × τ) Y).1 ∧
      IsCoCartesianEdge (Prestack.qcProj Y) e := by
  have : IsIso (nerveBase k) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have hq := isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)
  obtain ⟨e, he, he₁, he₀, hev⟩ := exists_edge_freeSheaves (productHom k σ τ) fold.{u}
    rfl (fun _ => rfl) Y
  refine ⟨e, he, he₁, he₀, (hq.isCoCartesianEdge_familiesProj_iff e).2 fun y => ?_⟩
  obtain ⟨B, hB⟩ := nerveEquiv.symm.surjective
    ((Prestack.simplicialPointsOf.algebra Y).app _ y)
  have hval := hev y B hB.symm
  refine (congrArg (IsCoCartesianEdge _)
    (Eq.trans ?_ ((coCartesianSectionsEval_app_one y e).symm.trans hval))).mpr
    (isCoCartesianEdge_unit_app _ (isStronglyCocartesian_productHom σ τ B))
  rfl

end FurtherTheory.FreeSheafProduct

end
