import Canon.ClassicalLanglands.CoadjointComodule
import Canon.Lemmas.Hopf.Antipode

/-!
# The coadjoint representation along a map of groups

Along a map of affine groups the differential carries the adjoint representation of the source to
that of the target, so its transpose is a map from the restriction of the coadjoint representation
to the coadjoint representation of the source.

## Main definitions

* `LanglandsSpectral.coadjointRestrict`: the map of representations.

## Main results

* `LanglandsSpectral.rTensor_map_adjointCoact`: the adjoint coactions commute with differentials.
* `LanglandsSpectral.coadjointValue_lTensor_dualMap`: values of restricted coadjoint vectors.
-/

noncomputable section

universe u v

open CategoryTheory TensorProduct WithConv HopfAlgebra

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H →ₐc[k] H')

/-- A map of Hopf algebras commutes with the antipodes. -/
theorem antipode_bialgHom_apply (a : H) :
    antipode k ((π : H →ₐ[k] H') a) = (π : H →ₐ[k] H') (antipode k a) := by
  have h : toConv (antipode k ∘ₗ (π : H →ₐ[k] H').toLinearMap) *
      toConv (π : H →ₐ[k] H').toLinearMap = 1 := by
    have h' := congrArg (fun f : WithConv (H' →ₗ[k] H') =>
      toConv (f.ofConv ∘ₗ π.toCoalgHom.toLinearMap)) (LinearMap.antipode_mul_id (R := k) (C := H'))
    rw [LinearMap.convMul_comp_coalgHom_distrib, toConv_ofConv] at h'
    refine h'.trans ?_
    ext a
    simp [LinearMap.convOne_def]
  exact LinearMap.congr_fun (congrArg WithConv.ofConv
    (left_inv_eq_right_inv h (Hopf.toConv_mul_comp_antipode (π : H →ₐ[k] H')))) a

/-- Conjugations commute with maps of groups. -/
theorem conjugationAlgHom_bialgHom_apply (f : H) :
    conjugationAlgHom k H' ((π : H →ₐ[k] H') f) =
      Algebra.TensorProduct.map (π : H →ₐ[k] H') (π : H →ₐ[k] H') (conjugationAlgHom k H f) := by
  let c : WithConv (H' →ₐ[k] H' ⊗[k] H') →* WithConv (H →ₐ[k] H' ⊗[k] H') :=
    { toFun := fun f => toConv (f.ofConv.comp (π : H →ₐ[k] H'))
      map_one' := congrArg toConv (by
        rw [AlgHom.convOne_def, ofConv_toConv, AlgHom.comp_assoc, BialgHom.counitAlgHom_comp])
      map_mul' := fun f g => by rw [AlgHom.convMul_comp_bialgHom_distrib, toConv_ofConv] }
  have hc : ∀ g : H' →ₐ[k] H' ⊗[k] H', Units.map c (Points.ofAlgHom k H' g) =
      Points.ofAlgHom k H (g.comp (π : H →ₐ[k] H')) := fun g =>
    Points.val_injective (by simp [c, Points.val_ofAlgHom])
  let φ := Algebra.TensorProduct.map (π : H →ₐ[k] H') (π : H →ₐ[k] H')
  have h : Points.ofAlgHom k H (φ.comp (conjugationAlgHom k H)) =
      Units.map c (Points.ofAlgHom k H'
        ((AlgHom.id k (H' ⊗[k] H')).comp (conjugationAlgHom k H'))) := by
    rw [comp_conjugationAlgHom, comp_conjugationAlgHom, map_mul, map_mul, map_inv, hc, hc,
      Algebra.TensorProduct.map_comp_includeRight, Algebra.TensorProduct.map_comp_includeLeft,
      AlgHom.id_comp, AlgHom.id_comp]
  rw [hc, AlgHom.id_comp] at h
  simpa [φ, Points.val_ofAlgHom] using
    (congrArg (fun g : Points k H (H' ⊗[k] H') => g.val.ofConv f) h).symm

/-- The conjugates of a tangent vector commute with the differential. -/
theorem conjugatedForm_bialgHom_apply (η : PointDerivation k H') (f : H) :
    conjugatedForm η ((π : H →ₐ[k] H') f) =
      (π : H →ₐ[k] H') (conjugatedForm (PointDerivation.map π η) f) := by
  rw [conjugatedForm_apply, conjugatedForm_apply, conjugationAlgHom_bialgHom_apply]
  generalize conjugationAlgHom k H f = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul, PointDerivation.toForm_map]
    rfl

variable [Algebra.FiniteType k H] [Algebra.FiniteType k H']

/-- **The adjoint coactions commute with the differential.** -/
theorem rTensor_map_adjointCoact (η : PointDerivation k H') :
    (PointDerivation.map π).toLinearMap.rTensor H' (adjointCoact k H' η) =
      (π : H →ₐ[k] H').toLinearMap.lTensor (PointDerivation k H)
        (adjointCoact k H (PointDerivation.map π η)) := by
  refine evalTensor_injective (LinearMap.ext fun f => ?_)
  have hl : ∀ z : PointDerivation k H' ⊗[k] H',
      evalTensor k H H' ((PointDerivation.map π).toLinearMap.rTensor H' z) f =
        evalTensor k H' H' z ((π : H →ₐ[k] H') f) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul ξ a => rfl
  have hr : ∀ z : PointDerivation k H ⊗[k] H,
      evalTensor k H H' ((π : H →ₐ[k] H').toLinearMap.lTensor _ z) f =
        (π : H →ₐ[k] H') (evalTensor k H H z f) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul ξ a => simp
  rw [hl, hr, evalTensor_adjointCoact, evalTensor_adjointCoact, conjugatedForm_bialgHom_apply]

omit [Algebra.FiniteType k H] [Algebra.FiniteType k H'] in
/-- The dual coaction evaluated at a vector. -/
theorem dualTensorHomEquiv_dualCoact (M : FDComod.{u, u} k H) (ψ : Module.Dual k M) (v : M) :
    dualTensorHomEquiv k M H (M.dualCoact ψ) v =
      antipode k (TensorProduct.lid k H (ψ.rTensor H (M.coact v))) := by
  simp only [FDComod.dualCoact, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

/-- The transpose of the differential commutes with the coadjoint coactions. -/
theorem dualCoact_dualMap (φ : Module.Dual k (PointDerivation k H)) :
    FDComod.dualCoact (adjointComodule k H')
        ((PointDerivation.map π).toLinearMap.dualMap φ) =
      (PointDerivation.map π).toLinearMap.dualMap.rTensor H'
        ((π : H →ₐ[k] H').toLinearMap.lTensor (Module.Dual k (PointDerivation k H))
          (FDComod.dualCoact (adjointComodule k H) φ)) := by
  apply (dualTensorHomEquiv k (PointDerivation k H') H').injective
  refine LinearMap.ext fun η => ?_
  let m : PointDerivation k H' →ₗ[k] PointDerivation k H := (PointDerivation.map π).toLinearMap
  have hl : ∀ z : Module.Dual k (PointDerivation k H) ⊗[k] H,
      dualTensorHomEquiv k (PointDerivation k H') H'
        (m.dualMap.rTensor H' ((π : H →ₐ[k] H').toLinearMap.lTensor _ z)) η =
        (π : H →ₐ[k] H') (dualTensorHomEquiv k (PointDerivation k H) H z (m η)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul ψ a => simp
  refine (dualTensorHomEquiv_dualCoact (adjointComodule k H') (m.dualMap φ) η).trans ?_
  refine Eq.trans ?_ (hl _).symm
  refine Eq.trans ?_ (congrArg (π : H →ₐ[k] H')
    (dualTensorHomEquiv_dualCoact (adjointComodule k H) φ (m η)).symm)
  refine Eq.trans (congrArg (antipode k) ?_) (antipode_bialgHom_apply π _)
  change TensorProduct.lid k H' ((φ ∘ₗ m).rTensor H' (adjointCoact k H' η)) =
    (π : H →ₐ[k] H') (TensorProduct.lid k H (φ.rTensor H (adjointCoact k H (m η))))
  rw [LinearMap.rTensor_comp_apply, rTensor_map_adjointCoact]
  generalize adjointCoact k H (PointDerivation.map π η) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul ξ a => simp

/-- **The transpose of the differential**, as a map of representations. -/
def coadjointRestrict :
    (coadjointComodule k H).restrict π.toCoalgHom ⟶ coadjointComodule k H' :=
  FDComod.ofHom (M := (coadjointComodule k H).restrict π.toCoalgHom)
    (N := coadjointComodule k H')
    (PointDerivation.map π).toLinearMap.dualMap
    (LinearMap.ext fun φ => dualCoact_dualMap π φ)

/-- The map is the transpose of the differential. -/
theorem toLinearMap_coadjointRestrict :
    FDComod.Hom.toLinearMap (coadjointRestrict π) =
      (PointDerivation.map π).toLinearMap.dualMap :=
  rfl

omit [Algebra.FiniteType k H] [Algebra.FiniteType k H'] in
/-- The value of a restricted coadjoint vector at `η` is the value at the image of `η`. -/
theorem coadjointValue_lTensor_dualMap {A : Type v} [CommRing A] [Algebra k A]
    (s : A ⊗[k] Module.Dual k (PointDerivation k H)) (η : PointDerivation k H') :
    coadjointValue
        ((PointDerivation.map π).toLinearMap.dualMap.lTensor A s) η =
      coadjointValue s (PointDerivation.map π η) := by
  simp only [coadjointValue]
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a φ => simp

/-- A coadjoint vector is zero when its values are. -/
theorem eq_zero_of_forall_coadjointValue {A : Type v} [CommRing A] [Algebra k A]
    {s : A ⊗[k] Module.Dual k (PointDerivation k H)}
    (h : ∀ ξ, coadjointValue s ξ = 0) : s = 0 := by
  refine (TensorProduct.comm k A _).injective ((dualTensorHomEquiv k _ A).injective
    (LinearMap.ext fun ξ => ?_))
  rw [map_zero, map_zero, LinearMap.zero_apply, ← h ξ]
  simp only [coadjointValue]
  clear h
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a φ => simp

end LanglandsSpectral

end
