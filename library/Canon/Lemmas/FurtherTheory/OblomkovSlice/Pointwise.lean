import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.MatrixFactorization.Equivariant.Linear

/-!
# Isomorphisms given at every point

Regular families of even linear isomorphisms that commute with the group are isomorphisms of
equivariant factorizations, as soon as they commute with the total operators on constant forms.

## Main definitions

* `FurtherTheory.GSlice.pointwiseIso`: the isomorphism of such a family.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace FurtherTheory.GSlice

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The composite of two pointwise inverse families is the identity. -/
theorem compField_single_empty {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') {P : S.Point → W →ₗ[ℂ] W'}
    {Q : S.Point → W' →ₗ[ℂ] W} (h : ∀ z w, Q z (P z w) = w) :
    S.compField σ' σ (Forms.single ∅ Q) (Forms.single ∅ P) = S.idField W := by
  rw [BorelSpace.compField, Forms.single_empty_mul]
  funext T z
  by_cases hT : T = ∅
  · subst hT
    exact LinearMap.ext fun w => by
      simpa [BorelSpace.idField, Forms.single_apply_self] using h z w
  · simp [BorelSpace.idField, Forms.single_apply_ne hT]

variable {F : S.Point → ℂ} {X Y : MixedFactorization S F}
  (L : S.Point → X.carrier ≃ₗ[ℂ] Y.carrier)
  (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring Y.carrier)
  (hreg' : ∀ w, (fun z => (L z).symm w) ∈ regularMaps S.ring X.carrier)
  (heven : ∀ z w, Y.sign (L z w) = L z (X.sign w))
  (hL : ∀ (s : StrongGroup G n ℓ) z w, L (strongIncl G n ℓ s • z) (X.rep (strongIncl G n ℓ s) w) =
    Y.rep (strongIncl G n ℓ s) (L z w))
  (hcomm : ∀ w, (fun T z => L z (X.total (Forms.single ∅ fun _ => w) T z)) =
    Y.total fun T z => L z (Forms.single ∅ (fun _ => w) T z))

include heven in
/-- The inverses of even isomorphisms are even. -/
theorem sign_symm (z : S.Point) (w : Y.carrier) : X.sign ((L z).symm w) = (L z).symm (Y.sign w) :=
  (L z).injective (by rw [← heven, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

/-- The map of a family of linear isomorphisms. -/
def pointwiseHom : X ⟶ Y where
  field := Forms.single ∅ fun z => (L z).toLinearMap
  homogeneous := BorelSpace.isHomogeneous_single_empty hreg (by simpa using heven)
    (by simpa using hL)
  comm := by
    have h := BorelSpace.isHomogeneous_single_empty (ρ := X.rep) (ρ' := Y.rep) (p := 0) hreg
      (by simpa using heven) (by simpa using hL)
    refine EquivariantFactorization.comm_of_const X.rational Y.rational X.sign_sign Y.sign_sign
      h.regular h.parity X.homogeneous.parity Y.homogeneous.parity fun w => ?_
    rw [BorelSpace.act_single_empty_of_even X.sign_sign heven,
      BorelSpace.act_single_empty_of_even X.sign_sign heven]
    exact hcomm w

/-- The isomorphism of a family of linear isomorphisms. -/
def pointwiseIso : X ≅ Y where
  hom := pointwiseHom L hreg heven hL hcomm
  inv :=
    { field := Forms.single ∅ fun z => (L z).symm.toLinearMap
      homogeneous := BorelSpace.isHomogeneous_single_empty hreg'
        (by simpa using sign_symm L heven)
        fun s z w => (L (strongIncl G n ℓ s • z)).injective (by
          simp only [zpow_zero, one_smul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hL])
      comm := fun m hm => by
        have h := (pointwiseHom L hreg heven hL hcomm).comm (fun T z => (L z).symm (m T z))
          fun T => BorelSpace.apply_mem_regularMaps (L := fun z => (L z).symm.toLinearMap) hreg'
            (hm T)
        rw [pointwiseHom, BorelSpace.act_single_empty_of_even X.sign_sign heven,
          BorelSpace.act_single_empty_of_even X.sign_sign heven] at h
        rw [BorelSpace.act_single_empty_of_even Y.sign_sign (sign_symm L heven),
          BorelSpace.act_single_empty_of_even Y.sign_sign (sign_symm L heven)]
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
        rw [← h]
        simp only [LinearEquiv.symm_apply_apply] }
  hom_inv_id := EquivariantFactorization.Hom.ext
    (compField_single_empty X.sign Y.sign fun z w => (L z).symm_apply_apply w)
  inv_hom_id := EquivariantFactorization.Hom.ext
    (compField_single_empty Y.sign X.sign fun z w => (L z).apply_symm_apply w)

end FurtherTheory.GSlice
