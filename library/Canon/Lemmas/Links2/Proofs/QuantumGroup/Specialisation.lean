/-
The quantum group at a value of the parameter in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Specialisation
import Canon.Lemmas.Links2.Proofs.QuantumGroup.IntegerForm

/-!
# The specialised Lusztig form and the restricted quantum group

For every Cartan datum and every unit `ζ` of a field of characteristic zero the specialisation
`Canon.LusztigSpecialisation` of Lusztig's form over `ℚ[q, q⁻¹]` at `q = ζ` is the restricted
quantum group `QuantumGroup.RestrictedUq` of the root lattice at `ζ`, which is made from the form
over `ℤ[q, q⁻¹]`.

## Main definitions

* `Published2.Links.QuantumGroup.toForm`: the form over `ℤ[q, q⁻¹]` in the form over `ℚ[q, q⁻¹]`.
* `Published2.Links.QuantumGroup.specialisation`: the isomorphism of the specialisations.

## Main statements

* `Published2.Links.QuantumGroup.specialisation_ofLusztigForm`: it takes `1 ⊗ x` to `1 ⊗ x`.
* `Published2.Links.QuantumGroup.specialisation_antipode`: it commutes with the antipodes.
-/

noncomputable section

open TensorProduct

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup
open Canon (LusztigSpecialisation evalLaurent)
open Canon.LusztigSpecialisation (ofForm)

variable {I : Type*} (D : Canon.CartanDatum I)

/-- The isomorphism of the generic quantum groups takes the form over `ℤ[q, q⁻¹]` into the form
over `ℚ[q, q⁻¹]`. -/
def toForm : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice (cartanDatum D)) →+*
    Canon.lusztigForm D :=
  ((genericQuantumGroup D : _ →+* Canon.GenericQuantumGroup D).comp
    (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice (cartanDatum D))).val.toRingHom).codRestrict
      (Canon.lusztigForm D) fun x =>
        Uq.genericEquiv_mem_lusztigForm (cartanDatum D) (Uq.lusztigForm_le_of_algebra ℤ ℚ _ x.2)

/-- The value of `toForm` in the generic quantum group. -/
@[simp]
theorem coe_toForm (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice (cartanDatum D))) :
    (toForm D x : Canon.GenericQuantumGroup D) = genericQuantumGroup D x :=
  rfl

/-- Every element of the form over `ℚ[q, q⁻¹]` has a non-zero integral multiple in the form over
`ℤ[q, q⁻¹]`. -/
theorem exists_toForm_eq_zsmul (y : Canon.lusztigForm D) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ x, toForm D x = m • y := by
  have hy : (genericQuantumGroup D).symm y ∈ Uq.lusztigFormOver (genericLaurent ℚ)
      (genericParameter ℚ) (RootDatum.rootLattice (cartanDatum D)) :=
    Uq.genericEquiv_symm_mem_lusztigForm (cartanDatum D) y.2
  obtain ⟨-, ⟨m, hm, rfl⟩, hmem⟩ := Uq.exists_smul_mem_lusztigForm (A₀ := laurentSubalgebra ℤ ℚ)
    (A₁ := genericLaurent ℚ) (Algebra.algebraMapSubmonoid _ (nonZeroDivisors ℤ))
    (exists_mul_mem_range_laurentSubalgebra ℤ ℚ) hy
  rw [eq_intCast] at hmem
  refine ⟨m, nonZeroDivisors.ne_zero hm, ⟨_, hmem⟩, Subtype.ext <| (congrArg
    (genericQuantumGroup D) (Int.cast_smul_eq_zsmul (laurentSubalgebra ℤ ℚ) m _)).trans ?_⟩
  rw [map_zsmul, AlgEquiv.apply_symm_apply]
  rfl

/-- The isomorphism of the generic quantum groups commutes with the antipodes. -/
theorem genericQuantumGroup_antipode
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (cartanDatum D))) :
    genericQuantumGroup D (HopfAlgebra.antipode (RatFunc ℚ) x) =
      HopfAlgebra.antipode (RatFunc ℚ) (genericQuantumGroup D x) := by
  refine Hopf.bialgHom_antipode (BialgEquiv.ofAlgEquiv (genericQuantumGroup D) ?_ ?_).toBialgHom x
  · exact Uq.hom_ext (fun i => by simp [Uq.counit_apply]) (fun i => by simp [Uq.counit_apply])
      fun μ => by simp [Uq.counit_apply]
  · have h : ∀ i, D.rootLattice.root i = Finsupp.single i 1 := fun _ => rfl
    refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_ <;>
      simp [Uq.comul_apply, Canon.QuantumGroup.Ki_eq, h]

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- The restricted quantum group of the root lattice at `ζ` is the specialised Lusztig form. -/
def specialisation :
    RestrictedUq (RootDatum.rootLattice (cartanDatum D)) k ζ ≃ₐ[k] LusztigSpecialisation D ζ :=
  letI := fieldSpecializationAlgebra ℚ k ζ
  letI := (evalLaurent ζ).toAlgebra
  (RestrictedUq.rationalEquiv (RootDatum.rootLattice (cartanDatum D)) k ζ).trans
    (Algebra.TensorProduct.semilinearCongr genericLaurentEquiv.symm
      (evalLaurent_genericLaurentEquiv_symm ζ) (Uq.lusztigFormOtherEquiv (cartanDatum D))
      (Uq.lusztigFormOtherEquiv_algebraMap (cartanDatum D)) :)

/-- The image of `1 ⊗ x` for `x` in the form over `ℤ[q, q⁻¹]`. -/
@[simp]
theorem specialisation_ofLusztigForm
    (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice (cartanDatum D))) :
    specialisation D ζ (RestrictedUq.ofLusztigForm _ k ζ x) = ofForm D ζ (toForm D x) := by
  let _ := specializationAlgebra k ζ
  let _ := fieldSpecializationAlgebra ℚ k ζ
  let _ := (evalLaurent ζ).toAlgebra
  exact (congrArg (Algebra.TensorProduct.semilinearCongr genericLaurentEquiv.symm
    (evalLaurent_genericLaurentEquiv_symm ζ) (Uq.lusztigFormOtherEquiv (cartanDatum D))
    (Uq.lusztigFormOtherEquiv_algebraMap (cartanDatum D)))
      (RestrictedUq.rationalEquiv_tmul (RootDatum.rootLattice (cartanDatum D)) k ζ 1 x)).trans
    (Algebra.TensorProduct.semilinearCongr_tmul genericLaurentEquiv.symm
      (evalLaurent_genericLaurentEquiv_symm ζ) (Uq.lusztigFormOtherEquiv (cartanDatum D))
      (Uq.lusztigFormOtherEquiv_algebraMap (cartanDatum D)) (1 : k)
      ⟨x.1, Uq.lusztigForm_le_of_algebra ℤ ℚ _ x.2⟩)

omit [CharZero k] in
/-- Linear maps from the restricted quantum group that agree on the elements `1 ⊗ x` are equal. -/
theorem restrictedUq_linearMap_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : RestrictedUq (RootDatum.rootLattice (cartanDatum D)) k ζ →ₗ[k] M}
    (h : ∀ x, f (RestrictedUq.ofLusztigForm _ k ζ x) = g (RestrictedUq.ofLusztigForm _ k ζ x)) :
    f = g := by
  let _ := specializationAlgebra k ζ
  let _ : Module (laurentSubalgebra ℤ ℚ) M := Module.compHom M (algebraMap _ k)
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) k M :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring (LinearMap.ext h))

/-- The isomorphism of the specialisations commutes with the antipodes. -/
theorem specialisation_antipode
    (u : RestrictedUq (RootDatum.rootLattice (cartanDatum D)) k ζ) :
    specialisation D ζ (HopfAlgebra.antipode k u) =
      HopfAlgebra.antipode k (specialisation D ζ u) := by
  refine LinearMap.congr_fun (f := (specialisation D ζ).toLinearMap ∘ₗ HopfAlgebra.antipode k)
    (g := HopfAlgebra.antipode k ∘ₗ (specialisation D ζ).toLinearMap)
    (restrictedUq_linearMap_ext D ζ fun x => ?_) u
  have hx : HopfAlgebra.antipode k (RestrictedUq.ofLusztigForm _ k ζ x) =
      RestrictedUq.ofLusztigForm _ k ζ ⟨_, Uq.antipode_mem_lusztigForm
        (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
        (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) x⟩ :=
    RestrictedUq.antipode_tmul _ k ζ 1 x _ rfl
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hx, specialisation_ofLusztigForm,
    Canon.LusztigSpecialisation.antipode_ofForm]
  exact congrArg (ofForm D ζ) (Subtype.ext (genericQuantumGroup_antipode D x))

end Published2.Links.QuantumGroup
