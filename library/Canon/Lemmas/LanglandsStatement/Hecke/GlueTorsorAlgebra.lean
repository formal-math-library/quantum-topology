import Canon.Lemmas.InvariantTheory.Comodule.Prod
import Canon.Lemmas.InvariantTheory.Comodule.Residual
import Canon.Lemmas.LanglandsStatement.Hecke.GlueTorsor

/-!
# The torsor glued from torsors off the divisor and on the completion

A torsor over `S[1/f]` and a torsor over the completion `T` of `S` along `f`, with an equivariant
identification over the punctured completion, glue to a torsor over `S`: its algebra is the
algebra of pairs of functions that agree there.

## Main definitions

* `BeilinsonDrinfeldGrassmannian.gluedAlgebra`, `BeilinsonDrinfeldGrassmannian.gluedComodule`.

## Main result

* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.isTorsor_glued`
-/

noncomputable section

open TensorProduct RightComodule

namespace BeilinsonDrinfeldGrassmannian

variable {S C N N' : Type*} [CommRing S] [CommRing C] [CommRing N] [CommRing N'] [Algebra S C]
  [Algebra S N] [Algebra S N'] (θ : C →ₐ[S] N') (iN : N →ₐ[S] N')

/-- The pairs of functions that agree. -/
def gluedAlgebra : Subalgebra S (C × N) :=
  AlgHom.equalizer (θ.comp (AlgHom.fst S C N)) (iN.comp (AlgHom.snd S C N))

/-- The glued algebra maps to the algebra off the divisor. -/
def gluedFst : gluedAlgebra θ iN →ₐ[S] C :=
  (AlgHom.fst S C N).comp (gluedAlgebra θ iN).val

/-- The glued algebra maps to the algebra on the completion. -/
def gluedSnd : gluedAlgebra θ iN →ₐ[S] N :=
  (AlgHom.snd S C N).comp (gluedAlgebra θ iN).val

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra k S] [Algebra k C]
  [IsScalarTower k S C] [Algebra k N] [IsScalarTower k S N] [Algebra k N'] [IsScalarTower k S N']
  {R : RightComodule k H C} {Q : RightComodule k H N} {Q' : RightComodule k H N'}
  (hR : R.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) {θ iN}
  (hθ : R.IsEquivariant Q' (θ.restrictScalars k).toLinearMap)
  (hiN : Q.IsEquivariant Q' (iN.restrictScalars k).toLinearMap)

include hθ hiN in
/-- The agreeing pairs are stable under the product coaction. -/
theorem isStable_gluedAlgebra :
    (R.prod Q).IsStable (Subalgebra.toSubmodule ((gluedAlgebra θ iN).restrictScalars k)) := by
  intro x hx
  let φ : C × N →ₗ[k] N' := (θ.restrictScalars k).toLinearMap ∘ₗ LinearMap.fst k C N -
    (iN.restrictScalars k).toLinearMap ∘ₗ LinearMap.snd k C N
  have hex : Function.Exact
      (Subalgebra.toSubmodule ((gluedAlgebra θ iN).restrictScalars k)).subtype φ := by
    intro y
    constructor
    · intro hy
      exact ⟨⟨y, sub_eq_zero.1 hy⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact sub_eq_zero.2 hz
  refine ((Module.Flat.rTensor_exact H hex) _).1 ?_
  simp only [φ, LinearMap.rTensor_sub, LinearMap.sub_apply, LinearMap.rTensor_comp_apply]
  rw [(isEquivariant_prod_fst R Q).apply x, (isEquivariant_prod_snd R Q).apply x, hθ.apply,
    hiN.apply, sub_eq_zero]
  exact congrArg Q'.coact hx

/-- The coaction on the glued algebra. -/
def gluedComodule : RightComodule k H (gluedAlgebra θ iN) :=
  (hR.prod hQ).restrict ((gluedAlgebra θ iN).restrictScalars k) (isStable_gluedAlgebra hθ hiN)

/-- The glued algebra is a comodule algebra. -/
theorem isAlgebraCoaction_glued : (gluedComodule hR hQ hθ hiN).IsAlgebraCoaction :=
  (hR.prod hQ).isAlgebraCoaction_restrict _ _

/-- The inclusion into the pairs is equivariant. -/
theorem isEquivariant_gluedVal :
    (gluedComodule hR hQ hθ hiN).IsEquivariant (R.prod Q)
      ((gluedAlgebra θ iN).val.restrictScalars k).toLinearMap :=
  (hR.prod hQ).isEquivariant_val _ _

/-- The map to the algebra off the divisor is equivariant. -/
theorem isEquivariant_gluedFst :
    (gluedComodule hR hQ hθ hiN).IsEquivariant R
      ((gluedFst θ iN).restrictScalars k).toLinearMap :=
  LinearMap.ext fun a => by
    show ((LinearMap.fst k C N) ∘ₗ ((gluedAlgebra θ iN).val.restrictScalars k).toLinearMap).rTensor H
      ((gluedComodule hR hQ hθ hiN).coact a) = _
    rw [LinearMap.rTensor_comp_apply, (isEquivariant_gluedVal hR hQ hθ hiN).apply,
      (isEquivariant_prod_fst R Q).apply]
    rfl

/-- The map to the algebra on the completion is equivariant. -/
theorem isEquivariant_gluedSnd :
    (gluedComodule hR hQ hθ hiN).IsEquivariant Q
      ((gluedSnd θ iN).restrictScalars k).toLinearMap :=
  LinearMap.ext fun a => by
    show ((LinearMap.snd k C N) ∘ₗ ((gluedAlgebra θ iN).val.restrictScalars k).toLinearMap).rTensor H
      ((gluedComodule hR hQ hθ hiN).coact a) = _
    rw [LinearMap.rTensor_comp_apply, (isEquivariant_gluedVal hR hQ hθ hiN).apply,
      (isEquivariant_prod_snd R Q).apply]
    rfl

variable {T : Type*} [CommRing T] [Algebra S T] [Algebra k T] [IsScalarTower k S T] {f : S}
  {S' : Type*} [CommRing S'] [Algebra k S'] [Algebra S S'] [IsScalarTower k S S']
  [IsLocalization.Away f S'] [Algebra S' C] [IsScalarTower k S' C] [IsScalarTower S S' C]
  [Algebra T N] [IsScalarTower k T N] [IsScalarTower S T N] [Algebra T N'] [IsScalarTower S T N']

/-- Torsors off the divisor and on the completion with an identification over the punctured
completion glue to a torsor, with the first as localisation and the second as base change. -/
theorem IsPowerCompletion.isTorsor_glued (hT : IsPowerCompletion f T) (hf : IsSMulRegular S f)
    (hRT : hR.IsTorsor S') (hQT : hQ.IsTorsor T) (iT : N →ₗ[T] N')
    (hiT : ∀ y, iT y = iN y) [IsLocalizedModule (Submonoid.powers f) (iT.restrictScalars S)]
    (hbij : Function.Bijective (θ.toLinearMap.liftBaseChange T)) :
    (isAlgebraCoaction_glued hR hQ hθ hiN).IsTorsor S ∧
      IsLocalizedModule (Submonoid.powers f) (gluedFst θ iN).toLinearMap ∧
      Function.Bijective ((gluedSnd θ iN).toLinearMap.liftBaseChange T) := by
  have := hRT.faithfullyFlat
  have := hQT.faithfullyFlat
  have hN : IsSMulRegular N f := by
    intro a b hab
    have hreg : IsSMulRegular T f := fun x y hxy => sub_eq_zero.1 (hT.regular _ (by
      rw [← Algebra.smul_def, smul_sub]; exact sub_eq_zero.2 hxy))
    have hreg' : IsRegular (algebraMap S T f) := Commute.isRegular_iff (Commute.all _) |>.2
      fun x y hxy => hreg (by simpa only [Algebra.smul_def] using hxy)
    exact Module.Flat.isSMulRegular_of_isRegular (M := N) hreg' (by
      simpa only [algebraMap_smul] using hab)
  have hC : IsUnit (algebraMap S (Module.End S C) f) := by
    obtain ⟨u, hu⟩ : IsUnit (algebraMap S C f) := by
      rw [IsScalarTower.algebraMap_apply S S' C]
      exact (IsLocalization.Away.algebraMap_isUnit f).map _
    rw [Module.End.isUnit_iff]
    have e : ⇑(algebraMap S (Module.End S C) f) = fun c => (u : C) * c := funext fun c => by
      rw [Module.algebraMap_end_apply, Algebra.smul_def, hu]
    rw [e]
    exact u.mulLeft_bijective
  have hker : ∀ x : C × N, x ∈ gluedModule iT θ.toLinearMap ↔ x ∈ gluedAlgebra θ iN := fun x => by
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg,
      sub_eq_zero, LinearMap.restrictScalars_apply, hiT]
    rfl
  let E : gluedAlgebra θ iN ≃ₗ[S] gluedModule iT θ.toLinearMap :=
    (LinearEquiv.ofEq (Subalgebra.toSubmodule (gluedAlgebra θ iN)) _
      (Submodule.ext fun x => (hker x).symm))
  have hloc : IsLocalizedModule (Submonoid.powers f) (gluedFst θ iN).toLinearMap := by
    have := isLocalizedModule_glue iT θ.toLinearMap hN hC
    exact IsLocalizedModule.of_linearEquiv_right (Submonoid.powers f)
      ((LinearMap.fst S C N).comp (gluedModule iT θ.toLinearMap).subtype) E
  have hsnd : Function.Bijective ((gluedSnd θ iN).toLinearMap.liftBaseChange T) := by
    have h : (gluedSnd θ iN).toLinearMap.liftBaseChange T =
        ((LinearMap.snd S C N).comp (gluedModule iT θ.toLinearMap).subtype).liftBaseChange T ∘ₗ
          E.toLinearMap.baseChange T :=
      AlgebraTensorModule.ext fun t a => by simp; rfl
    rw [h]
    exact (hT.bijective_glue iT θ.toLinearMap hN hC hbij).comp (E.baseChange S T).bijective
  have hA : IsSMulRegular (gluedAlgebra θ iN) f := fun a b hab => Subtype.ext <| Prod.ext
    (((Module.End.isUnit_iff _).1 hC).1 (congrArg (fun x : gluedAlgebra θ iN => (x : C × N).1) hab))
    (hN (congrArg (fun x : gluedAlgebra θ iN => (x : C × N).2) hab))
  refine ⟨?_, hloc, hsnd⟩
  refine hT.isTorsor (isAlgebraCoaction_glued hR hQ hθ hiN) hf (fun s => ?_) hA hRT (gluedFst θ iN)
    (isEquivariant_gluedFst hR hQ hθ hiN) ?_ hQT (gluedSnd θ iN)
    (isEquivariant_gluedSnd hR hQ hθ hiN) hsnd
  · have h₁ := hRT.isInvariantOver (algebraMap S S' s)
    have h₂ := hQT.isInvariantOver (algebraMap S T s)
    rw [← IsScalarTower.algebraMap_apply] at h₁ h₂
    have hs : algebraMap S (C × N) s ∈ (R.prod Q).invariants := by
      rw [mem_invariants] at h₁ h₂ ⊢
      show (R.prod Q).coact (algebraMap S C s, algebraMap S N s) = _
      simp only [RightComodule.prod, prodCoact, LinearMap.coprod_apply, LinearMap.comp_apply, h₁,
        h₂, LinearMap.rTensor_tmul, ← add_tmul]
      simp
    rw [mem_invariants] at hs ⊢
    exact Module.Flat.rTensor_preserves_injective_linearMap (M := H)
      ((gluedAlgebra θ iN).restrictScalars k).val.toLinearMap Subtype.val_injective
      ((isEquivariant_gluedVal hR hQ hθ hiN).apply (algebraMap S (gluedAlgebra θ iN) s) |>.trans hs)
  · have := (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S' _).1 hloc
    have h : (gluedFst θ iN).toLinearMap.liftBaseChange S' = this.equiv.toLinearMap :=
      AlgebraTensorModule.ext fun t a => by simp [IsBaseChange.equiv_tmul]
    rw [h]
    exact this.equiv.bijective

end BeilinsonDrinfeldGrassmannian
