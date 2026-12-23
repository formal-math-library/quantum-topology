import Canon.Lemmas.ClassicalLanglands.Torsor.SquareRootTwo
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A homomorphism as a torsor under its kernel

A homomorphism `φ : P ⟶ Q` of group schemes that is faithfully flat and locally of finite
presentation is a torsor under its kernel, which multiplies `P` on the right.  Squaring on the
multiplicative group over `ℚ` is one.

## Main definitions

* `FurtherNotions.KernelTorsor.kernelTorsor`: the torsor `P → Q` under the kernel.
* `FurtherNotions.KernelTorsor.squares`: squaring on `𝔾_m`, a torsor under `μ₂`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits WithConv
open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open scoped MonObj

namespace FurtherNotions.KernelTorsor

section Kernel

variable {B : Scheme.{u}} {P Q : Over B} [GrpObj P] [GrpObj Q] (φ : P ⟶ Q)

/-- Multiplication on the right by a point of the kernel. -/
theorem lift_mul_kernelι {T : Over B} (x : T ⟶ P) (g : T ⟶ Kernel φ) :
    lift x g ≫ (fst P (Kernel φ) * (snd P (Kernel φ) ≫ kernelι φ)) = x * (g ≫ kernelι φ) := by
  rw [MonObj.comp_mul, lift_fst, lift_snd_assoc]

variable [IsMonHom φ]

/-- The kernel acts on the group by multiplication on the right. -/
def kernelAction : GrpObj.RightAction (Kernel φ) P :=
  .ofPoints (fst P (Kernel φ) * (snd P (Kernel φ) ≫ kernelι φ))
    (fun x => by rw [lift_mul_kernelι, one_kernelι, mul_one])
    (fun x g h => by
      rw [lift_mul_kernelι, lift_mul_kernelι, lift_mul_kernelι, mul_kernelι, mul_assoc])

/-- Elements of the kernel do not move the image. -/
theorem mul_kernelι_comp {T : Over B} (x : T ⟶ P) (g : T ⟶ Kernel φ) :
    (x * (g ≫ kernelι φ)) ≫ φ = x ≫ φ := by
  change IsMonHom.monoidHom φ T (_ * _) = _
  rw [map_mul]
  change (x ≫ φ) * ((g ≫ kernelι φ) ≫ φ) = _
  rw [comp_kernelι_comp, mul_one]

/-- The action on a point of `P × K`. -/
theorem comp_kernelAction {T : Over B} (m : T ⟶ P ⊗ Kernel φ) :
    m ≫ (kernelAction φ).act = (m ≫ fst _ _) * ((m ≫ snd _ _) ≫ kernelι φ) := by
  conv_lhs => rw [← lift_comp_fst_snd m]
  exact lift_mul_kernelι φ _ _

/-- The kernel acts simply transitively on the fibres. -/
theorem isPullback_kernelAction :
    IsPullback (kernelAction φ).act (fst P (Kernel φ)) φ φ := by
  refine ⟨⟨mul_kernelι_comp φ _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift s.snd (kernelLift (s.snd⁻¹ * s.fst) ?_))
    (fun s => ?_) (fun s => lift_fst _ _) (fun s m h₁ h₂ => ?_)⟩⟩
  · change IsMonHom.monoidHom φ _ (_ * _) = _
    rw [map_mul, map_inv]
    change (s.snd ≫ φ)⁻¹ * (s.fst ≫ φ) = _
    rw [s.condition, inv_mul_cancel]
  · rw [comp_kernelAction, lift_fst, lift_snd, kernelLift_ι, mul_inv_cancel_left]
  · refine CartesianMonoidalCategory.hom_ext _ _ (h₂.trans (lift_fst _ _).symm) ?_
    rw [lift_snd]
    refine kernel_hom_ext ?_
    rw [kernelLift_ι, ← h₁, comp_kernelAction, h₂, inv_mul_cancel_left]

/-- A faithfully flat homomorphism, locally of finite presentation, is a torsor under its
kernel. -/
def kernelTorsor (flat : Flat φ.left) (surj : Surjective φ.left)
    (lfp : LocallyOfFinitePresentation φ.left) : SchemeTorsor (Kernel φ) Q where
  tot := P
  proj := φ
  action := kernelAction φ
  act_proj := mul_kernelι_comp φ _ _
  isPullback := isPullback_kernelAction φ
  flat := flat
  surjective := surj
  locallyOfFinitePresentation := lfp

end Kernel

/-- An injective map from a Dedekind domain to a domain is flat. -/
theorem flat_of_injective {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S]
    [IsDomain S] (f : R →+* S) (hf : Function.Injective f) : f.Flat := by
  algebraize [f]
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hf
  exact inferInstanceAs (Module.Flat R S)

/-- The functions on the multiplicative group form a Dedekind domain. -/
theorem isDedekindDomain_laurent : IsDedekindDomain (AddMonoidAlgebra ℚ ℤ) :=
  IsLocalization.isDedekindDomain (Polynomial ℚ)
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero) (LaurentPolynomial ℚ)

/-- The map of functions given by squaring. -/
def squareMap : AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] AddMonoidAlgebra ℚ ℤ :=
  AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (2 • AddMonoidHom.id ℤ)

theorem squareMap_injective : Function.Injective squareMap :=
  AddMonoidAlgebra.mapDomain_injective fun a b h => by simpa using h

/-- A character goes to its square. -/
theorem squareMap_single (m : ℤ) :
    squareMap (AddMonoidAlgebra.single m 1) = AddMonoidAlgebra.single m 1 ^ 2 := by
  rw [AddMonoidAlgebra.single_pow, one_pow]
  exact AddMonoidAlgebra.mapDomain_single

/-- The square of the universal point. -/
theorem convMul_id_id :
    (toConv (AlgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)) * toConv (AlgHom.id ℚ (AddMonoidAlgebra ℚ ℤ))) =
      toConv squareMap := by
  apply WithConv.ofConv_injective
  refine AddMonoidAlgebra.algHom_ext (fun m ↦ ?_) (Subsingleton.elim _ _)
  refine Eq.trans ?_ (squareMap_single m).symm
  change (toConv (AlgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)) *
    toConv (AlgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)) :
      WithConv (AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] AddMonoidAlgebra ℚ ℤ))
        (AddMonoidAlgebra.single m 1) = _
  rw [AlgHom.convMul_apply]
  simp [pow_two, -LaurentPolynomial.single_eq_C_mul_T]

/-- Squaring on the multiplicative group as a map of spectra. -/
theorem squaring_left : squaring.left = Spec.map (CommRingCat.ofHom squareMap.toRingHom) := by
  have h := comp_squaring (𝟙 gmRat)
  rw [Category.id_comp] at h
  have e : (𝟙 gmRat : gmRat ⟶ gmRat) =
      Spec.mapMulEquiv (toConv (AlgHom.id ℚ (AddMonoidAlgebra ℚ ℤ))) := by
    ext1
    exact (Spec.map_id _).symm
  rw [h, e, ← map_mul, convMul_id_id]
  rfl

theorem flat_squaring : Flat squaring.left := by
  rw [squaring_left]
  have := isDedekindDomain_laurent
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).2 (flat_of_injective _ squareMap_injective)

/-- The functions are integral over the squares. -/
theorem isIntegral_squareMap : squareMap.toRingHom.IsIntegral := by
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact RingHom.isIntegralElem_zero _
  | add f g hf hg => exact hf.add _ hg
  | single m r =>
    have h : AddMonoidAlgebra.single m r =
        squareMap.toRingHom (algebraMap ℚ _ r) * AddMonoidAlgebra.single m 1 := by
      refine Eq.trans ?_ (congrArg (· * _) (squareMap.commutes r).symm)
      rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h]
    refine squareMap.toRingHom.isIntegralElem_map.mul _ ?_
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (AddMonoidAlgebra.single m 1),
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_eq_zero.2 (squareMap_single m).symm

theorem surjective_squaring : Surjective squaring.left := by
  rw [squaring_left]
  exact ⟨isIntegral_squareMap.comap_surjective squareMap_injective⟩

theorem locallyOfFinitePresentation_squaring : LocallyOfFinitePresentation squaring.left := by
  have := isDedekindDomain_laurent
  have h : squareMap.toRingHom.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℚ (AddMonoidAlgebra ℚ ℤ)) ?_
    rw [AlgHom.toRingHom_eq_coe, squareMap.comp_algebraMap]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  rw [squaring_left]
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.FinitePresentation.of_finiteType.1 h)

/-- Squaring on the multiplicative group over `ℚ`, a torsor under the square roots of unity. -/
def squares : SchemeTorsor (Kernel squaring) gmRat :=
  kernelTorsor squaring flat_squaring surjective_squaring locallyOfFinitePresentation_squaring

end FurtherNotions.KernelTorsor
