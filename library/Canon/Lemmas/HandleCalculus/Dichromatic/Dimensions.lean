/-
The dimensions that normalise the dichromatic invariant.
-/
import Canon.Lemmas.HandleCalculus.Dichromatic.ImageLoop
import Canon.Lemmas.TensorCat.CentralizerSum
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.SubcategoryModular

/-!
# The dimensions of the dichromatic invariant do not vanish

Let `F : C ⥤ D` be a linear pivotal functor from a spherical fusion category to a ribbon fusion
category over an algebraically closed field of characteristic zero, and let `E` be the class of
the objects that centralize the image of `F`, a fusion subcategory.

* `dim Ω_C` and `dim Ω_D` are global dimensions, so they are not zero.
* Evaluating the Hopf link coloured by `Ω_D` and `FΩ_C` in two ways gives
  `dim Ω_D · dim (FΩ_C)' = dim Ω_C · dim E`, so `dim (FΩ_C)'` is not zero.

## Main results

* `HandleCalculus.kirbyDim_ne_zero`, `HandleCalculus.premodularDim_ne_zero`.
* `HandleCalculus.premodularDim_mul_transparentDim`, `HandleCalculus.transparentDim_ne_zero`.
* `HandleCalculus.sum_imageKirbyColour_mul_ribbonScalarDim`: the dimension of `FΩ_C`.
* `HandleCalculus.imageKirbyColour_dual`: the colour `FΩ_C` is self-dual.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits CategoryTheory.Semisimple TensorCat
open Dichromatic (kirbyDim transparentDim imageKirbyColour transparentPart)

universe w v v' u u'

noncomputable section

namespace HandleCalculus

/-- The global dimension of a fusion category over an algebraically closed field of
characteristic zero is totally positive, so it is not zero. -/
theorem globalDim_ne_zero (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] : globalDim k C ≠ 0 := fun h => by
  obtain ⟨r, hr, hr'⟩ := isTotallyPositive_globalDim k C 0
    (by rw [h, minpoly.zero, Polynomial.aeval_X])
  exact hr.ne' (Complex.ofReal_eq_zero.1 hr'.symm)

section Spherical

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsFusion k C] [IsSpherical C]

omit [CharZero k] in
/-- The dimension of the Kirby colour of a spherical fusion category is its global dimension. -/
theorem kirbyDim_eq_globalDim : kirbyDim k C = globalDim k C :=
  (globalDim_eq_categoryDim k).symm

/-- The dimension of the Kirby colour of a spherical fusion category over an algebraically
closed field of characteristic zero is not zero. -/
theorem kirbyDim_ne_zero : kirbyDim k C ≠ 0 :=
  kirbyDim_eq_globalDim k C ▸ globalDim_ne_zero k C

end Spherical

section Ribbon

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 D ≅ 𝟭 D}

/-- The dimension of a pre-modular category over an algebraically closed field of characteristic
zero is not zero. -/
theorem premodularDim_ne_zero [CharZero k] (hD : IsPremodular k θ) : premodularDim k θ ≠ 0 := by
  have := hD.1
  rw [← hD.2.globalDim_eq_premodularDim k]
  exact globalDim_ne_zero k D

open Classical in
/-- The sum of the squares of the dimensions of the simple objects of a fusion subcategory of a
pre-modular category is not zero, in characteristic zero. -/
theorem sum_sq_ribbonScalarDim_ne_zero [CharZero k] (hD : IsPremodular k θ)
    (P : ObjectProperty D) [IsThickMonoidal P] (hP : ∀ X : D, P X → P Xᘁ)
    [Fintype (SimpleClass D)] :
    ∑ a : SimpleClass D with P a.out, ribbonScalarDim k θ a.out ^ 2 ≠ 0 := by
  have := hD.1
  let _ := P.rightRigidFullSubcategory hP
  have hpre := isPremodular_restrictTwist k θ P hP hD
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k P
  let _ : Fintype (SimpleClass P.FullSubcategory) := Fintype.ofEquiv _ e.symm
  have h := premodularDim_ne_zero k hpre
  rw [hpre.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype] at h
  refine fun h0 => h (Eq.trans ?_ h0)
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  congr 1
  obtain ⟨i⟩ := he a
  change endScalar k (ribbonDim (restrictTwist P θ) a.out) = _
  rw [endScalar_fullSubcategory, ribbonDim_restrictTwist_hom, ribbonDim_eq_of_iso θ i]
  rfl

end Ribbon

section Colour

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C] [Fintype (SimpleClass C)]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [Fintype (SimpleClass D)]
  {θ : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D}

omit [IsAlgClosed k] [IsFusion k C] [RightRigidCategory D] [BraidedCategory D]
  [MonoidalCategory D] in
/-- A sum against the coefficients of `FΩ_C` is the sum over the simple objects of `C` of their
dimensions times the sums against the multiplicities in their images. -/
theorem sum_imageKirbyColour_mul (f : SimpleClass D → k) :
    ∑ a : SimpleClass D, imageKirbyColour k F a * f a =
      ∑ b : SimpleClass C, PivotalCategoryB.scalarDim k b.out *
        ∑ a : SimpleClass D, (Module.finrank k (a.out ⟶ F.obj b.out) : k) * f a := by
  simp only [imageKirbyColour, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable [IsFusion k D]

omit [PivotalCategoryB C] [RightRigidCategory C] [MonoidalCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)] in
/-- The dimension of an object is the sum of the dimensions of its simple constituents. -/
theorem ribbonScalarDim_eq_sum (X : D) :
    ribbonScalarDim k θ X =
      ∑ a : SimpleClass D, (Module.finrank k (a.out ⟶ X) : k) * ribbonScalarDim k θ a.out := by
  let := IsLocallyFinite.hasKernels k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ D))) := IsTensor.unit_end
  obtain ⟨Dec⟩ := nonempty_decomposition_out k X
  rw [ribbonScalarDim, ribbonDim_eq_sum_of_decomposition θ Finset.univ _ Dec.π Dec.ι Dec.total
    fun j _ => Dec.ι_π j, endScalar_sum hu]
  have h := Dec.sum_idx (k := k) SimpleClass.homOrthogonal_out
    (fun a => exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k a.out).2)
    SimpleClass.id_out_ne_zero fun a => ribbonScalarDim k θ a.out
  simp only [nsmul_eq_mul] at h
  exact h

omit [PivotalCategoryB C] [RightRigidCategory C] [MonoidalCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)] in
/-- The value of a Hopf link is additive in the colour of a component. -/
theorem endScalar_sPairing_eq_sum (c : SimpleClass D) (X : D) :
    endScalar k (sPairing θ c.out X) =
      ∑ a : SimpleClass D, (Module.finrank k (a.out ⟶ X) : k) * sMatrix k θ c a := by
  let := IsLocallyFinite.hasKernels k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ D))) := IsTensor.unit_end
  obtain ⟨Dec⟩ := nonempty_decomposition_out k X
  rw [sPairing_eq_sum_of_decomposition θ c.out Finset.univ _ Dec.π Dec.ι Dec.total
    fun j _ => Dec.ι_π j, endScalar_sum hu]
  have h := Dec.sum_idx (k := k) SimpleClass.homOrthogonal_out
    (fun a => exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k a.out).2)
    SimpleClass.id_out_ne_zero fun a => sMatrix k θ c a
  simp only [nsmul_eq_mul] at h
  exact h

variable [F.Monoidal] [F.Additive] [F.Linear k]

omit [IsFusion k C] in
/-- The dimension of `FΩ_C` is the dimension of `Ω_C`. -/
theorem sum_imageKirbyColour_mul_ribbonScalarDim [IsFusion k C] (hR : IsRibbon θ)
    (hF : letI : PivotalCategoryB D := twistPivotal θ hR.1; IsPivotalFunctor F) :
    ∑ a : SimpleClass D, imageKirbyColour k F a * ribbonScalarDim k θ a.out = kirbyDim k C := by
  let : PivotalCategoryB D := twistPivotal θ hR.1
  rw [sum_imageKirbyColour_mul, kirbyDim, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← ribbonScalarDim_eq_sum, ← hR.scalarDim_twistPivotal k,
    hF.scalarDim_obj k IsTensor.unit_end
      (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := D))), sq]

open Classical in
/-- The Hopf link with `FΩ_C` on one component and the simple object `c` on the other. -/
theorem sum_imageKirbyColour_mul_sMatrix (hR : IsRibbon θ)
    (hF : letI : PivotalCategoryB D := twistPivotal θ hR.1; IsPivotalFunctor F)
    (c : SimpleClass D) :
    ∑ a : SimpleClass D, imageKirbyColour k F a * sMatrix k θ c a =
      if centralizer F.essImage c.out then kirbyDim k C * ribbonScalarDim k θ c.out else 0 := by
  rw [sum_imageKirbyColour_mul, ← sum_scalarDim_mul_sPairing_obj hR hF c.out]
  simp only [← endScalar_sPairing_eq_sum]

open Classical in
/-- `dim Ω_D · dim (FΩ_C)'` is `dim Ω_C` times the dimension of the centralizer of the image. -/
theorem premodularDim_mul_transparentDim (hD : IsPremodular k θ)
    (hF : letI : PivotalCategoryB D := twistPivotal θ hD.2.1; IsPivotalFunctor F) :
    premodularDim k θ * transparentDim k θ F =
      kirbyDim k C *
        ∑ a : SimpleClass D with centralizer F.essImage a.out, ribbonScalarDim k θ a.out ^ 2 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have hsplit : ∀ X : D, Simple X → Function.Bijective (algebraMap k (End X)) := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  have hN : premodularDim k θ = ∑ a : SimpleClass D, ribbonScalarDim k θ a.out ^ 2 := by
    rw [hD.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype]
  have hM : ∀ a : SimpleClass D, ∑ c : SimpleClass D, ribbonScalarDim k θ c.out * sMatrix k θ a c =
      if TensorCat.mugerCenter D a.out then
        ribbonScalarDim k θ a.out * ∑ c : SimpleClass D, ribbonScalarDim k θ c.out ^ 2
      else 0 := fun a =>
    hD.sum_ribbonScalarDim_mul_sMatrix_eq k hsplit ⊤ (fun _ _ => trivial) Finset.univ
      (fun _ => ⟨fun _ => trivial, fun _ => Finset.mem_univ _⟩) a
  calc premodularDim k θ * transparentDim k θ F
      = ∑ a : SimpleClass D, imageKirbyColour k F a *
          ∑ c : SimpleClass D, ribbonScalarDim k θ c.out * sMatrix k θ a c := by
        rw [transparentDim, finsum_eq_sum_of_fintype, Finset.mul_sum, hN]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hM, transparentPart]
        split_ifs
        · ring
        · ring
    _ = ∑ c : SimpleClass D, ribbonScalarDim k θ c.out *
          ∑ a : SimpleClass D, imageKirbyColour k F a * sMatrix k θ c a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
        rw [show sMatrix k θ a c = sMatrix k θ c a from
          congrArg (endScalar k) (sPairing_symm θ _ _)]
        ring
    _ = _ := by
        simp only [sum_imageKirbyColour_mul_sMatrix hD.2 hF, Finset.mul_sum, Finset.sum_filter,
          mul_ite, mul_zero]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring

/-- The transparent part of `FΩ_C` has non-zero dimension. -/
theorem transparentDim_ne_zero [CharZero k] [IsSpherical C] (hD : IsPremodular k θ)
    (hF : letI : PivotalCategoryB D := twistPivotal θ hD.2.1; IsPivotalFunctor F) :
    transparentDim k θ F ≠ 0 := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have h : kirbyDim k C *
      ∑ a : SimpleClass D with centralizer F.essImage a.out, ribbonScalarDim k θ a.out ^ 2 ≠ 0 :=
    mul_ne_zero (kirbyDim_ne_zero k C) (sum_sq_ribbonScalarDim_ne_zero k hD _
      fun _ hX => centralizer_of_exactPairing hX)
  rw [← premodularDim_mul_transparentDim hD hF] at h
  exact right_ne_zero_of_mul h

omit [Fintype (SimpleClass D)] [IsAlgClosed k] [F.Additive] [F.Linear k] in
/-- The colour `FΩ_C` is self-dual. -/
theorem imageKirbyColour_dual [IsAlgClosed k] [IsSpherical C] (a : SimpleClass D) :
    imageKirbyColour k F (SimpleClass.dual k a) = imageKirbyColour k F a := by
  let := IsMultitensor.rigidCategory k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have hsplit : ∀ X : D, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2
  have key : ∀ X : D, Module.finrank k ((SimpleClass.dual k a).out ⟶ X) =
      Module.finrank k (a.out ⟶ (Xᘁ : D)) := by
    intro X
    obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k a (a.out)ᘁ
    rw [(Linear.homCongr k (e ≪≫ (ρ_ _).symm) (Iso.refl X)).finrank_eq,
      (tensorLeftHomLinearEquiv (k := k) (𝟙_ D) a.out (a.out)ᘁ X).finrank_eq,
      finrank_hom_tensor_comm,
      ← (tensorLeftHomLinearEquiv (k := k) (𝟙_ D) X Xᘁ a.out).finrank_eq,
      finrank_hom_symm_of_split k hsplit a.out,
      (Linear.homCongr k (ρ_ (Xᘁ : D)).symm (Iso.refl a.out)).finrank_eq]
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  simp only [imageKirbyColour, finsum_eq_sum_of_fintype, key]
  let σ : Equiv.Perm (SimpleClass C) := (SimpleClass.dual_involutive k).toPerm _
  refine Fintype.sum_equiv σ _ _ fun b => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k b (b.out)ᘁ
  rw [show σ b = SimpleClass.dual k b from rfl, PivotalCategoryB.scalarDim_eq_of_iso k e,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k IsTensor.unit_end,
    (Linear.homCongr k (Iso.refl a.out) (F.mapIso e ≪≫ mapRightDualIso F b.out)).finrank_eq]

end Colour

end HandleCalculus

end
