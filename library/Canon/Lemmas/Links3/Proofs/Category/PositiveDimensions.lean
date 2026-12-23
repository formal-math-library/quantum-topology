import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.Checks.SphericalDimension
import Canon.Lemmas.StandardForms.GlobalDimension.Cyclotomic
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.SphericalOfDim

/-!
# Fusion categories with positive dimensions

Some proofs ask of a pivotal category over `ℂ` that all simple objects have positive dimensions,
`Canon.HasPositiveDimensions`.  For a fusion category this is the official positivity of a spherical
structure, `TensorCat.IsPositiveSpherical`, for the inclusion of the real cyclotomic numbers into
the real numbers.  The official notion also asks that the structure is spherical and that the
dimensions are cyclotomic, and both follow: positive dimensions are Frobenius–Perron dimensions, so
an object and its dual have the same dimension, and the dimensions of a spherical fusion category
are cyclotomic.

## Main results

* `Published3.Links.PositiveDimensions.hasPositiveDimensions_iff`: the two notions agree on fusion
  categories.
-/

universe v u

open CategoryTheory
open MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (scalarDim dim leftTrace rightTrace)

namespace Published3.Links.PositiveDimensions

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- In a pivotal fusion category over `ℂ` in which all simple objects have positive dimensions, the
dimension of a simple object is its Frobenius–Perron dimension. -/
theorem scalarDim_out_eq_FPdim [IsFusion ℂ C] {r : SimpleClass C → ℝ} (hr : ∀ a, 0 < r a)
    (h : ∀ a : SimpleClass C, scalarDim ℂ a.out = r a) (a : SimpleClass C) :
    FPdim a.out = r a := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsTensor.unit_end
  refine FPdim_out_eq_of_mul_eq_sum ℂ r hr ?_ (fun x y => ?_) a
  · exact Complex.ofReal_injective ((h _).symm.trans scalarDim_unit_out)
  · have key := cyclic_id_eq_sum_simpleClass ℂ
      (fun (A : C) (f : A ⟶ A) => PivotalCategoryB.scalarTrace ℂ f)
      (fun A => PivotalCategoryB.scalarTrace_zero ℂ A)
      (fun A f g => PivotalCategoryB.scalarTrace_add ℂ hU f g)
      (fun A B f g => PivotalCategoryB.scalarTrace_comp_comm ℂ f g) (x.out ⊗ y.out)
    refine Complex.ofReal_injective ?_
    push_cast
    rw [← h, ← h, ← PivotalCategoryB.scalarDim_tensor ℂ hU x.out y.out]
    refine key.trans (Finset.sum_congr rfl fun w _ => ?_)
    rw [nsmul_eq_mul, ← h]
    rfl

omit [Preadditive C] [Linear ℂ C] in
/-- The dimension `Canon.catDim` of an object is the official dimension of its dual. -/
theorem catDim_eq_dim_rightDual (X : C) :
    letI := PivotalCategoryB.toOther C
    Canon.catDim X = dim (Xᘁ : C) := by
  rw [Checks.dim_rightDual_eq_rightTrace_id, rightTrace, Category.id_comp]
  rfl

/-- **Positive dimensions.**  In a pivotal fusion category over `ℂ` all simple objects have positive
dimensions exactly when the pivotal structure is a positive spherical structure in the official
sense, for the inclusion of the real cyclotomic numbers into the real numbers. -/
theorem hasPositiveDimensions_iff [hF : IsFusion ℂ C] :
    letI := PivotalCategoryB.toOther C
    Canon.HasPositiveDimensions C ↔ IsPositiveSpherical maxCyclotomicReal.toReal C := by
  refine ⟨fun h => ?_, IsPositiveSpherical.hasPositiveDimensions⟩
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsTensor.unit_end
  have hdual (X : C) (hX : Simple X) : ∃ r : ℝ, 0 < r ∧ scalarDim ℂ (Xᘁ : C) = r := by
    obtain ⟨r, hr, h⟩ := h X hX
    exact ⟨r, hr, by rw [scalarDim, ← catDim_eq_dim_rightDual, h,
      endScalar_smul_id ℂ (id_ne_zero_of_bijective_algebraMap hU)]⟩
  have hpos (X : C) (hX : Simple X) : ∃ r : ℝ, 0 < r ∧ scalarDim ℂ X = r := by
    obtain ⟨r, hr, h⟩ := hdual (Xᘁ) (IsMultitensor.simple_of_exactPairing ℂ X (Xᘁ : C))
    exact ⟨r, hr, (PivotalCategoryB.scalarDim_eq_of_iso ℂ (PivotalCategoryB.pivotalIso X)).trans h⟩
  choose r hr hd using fun a : SimpleClass C => hpos a.out inferInstance
  have hFP (X : C) (hX : Simple X) : scalarDim ℂ X = FPdim X := by
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    rw [← PivotalCategoryB.scalarDim_eq_of_iso ℂ e, hd, ← scalarDim_out_eq_FPdim hr hd,
      FrobeniusPerron.FPdim_eq_of_iso e]
  have hS : IsSpherical C := isSpherical_of_forall_simple_leftTrace_id_eq ℂ hF fun X hX => by
    have hX' := IsMultitensor.simple_of_exactPairing ℂ X (Xᘁ : C)
    rw [← Checks.dim_rightDual_eq_rightTrace_id]
    refine endScalar_injective hU ?_
    refine (hFP X hX).trans (Eq.trans ?_ (hFP _ hX').symm)
    exact congrArg _
      (GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ X (Xᘁ : C)).symm
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let _ : RigidCategory C :=
    { toLeftRigidCategory := (IsMultitensor.rigidCategory ℂ C).toLeftRigidCategory }
  refine ⟨hF, hS, fun a => ⟨⟨scalarDim ℂ a.out, RealCyclotomic.complex_mem_iff.2
    ⟨StandardForms.GlobalDimension.scalarDim_mem_maxCyclotomic ℂ hF a.out, ?_⟩⟩, rfl, ?_⟩⟩
  · rw [hd, Complex.ofReal_im]
  · change 0 < (scalarDim ℂ a.out).re
    rw [hd, Complex.ofReal_re]
    exact hr a

end Published3.Links.PositiveDimensions
