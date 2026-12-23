/-
Representations of the quasi-bialgebra of a bialgebra.
-/
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.QuasiHopf.Rigid
import Canon.RingTheory.HopfAlgebra.Representation.Rigid
import Canon.RingTheory.HopfAlgebra.RepresentationTensor

/-!
# Representations of a quasi-bialgebra and of a bialgebra

A bialgebra is a quasi-bialgebra with associator `1`. The tensor product of representations of a
quasi-bialgebra is the official one of a bialgebra exactly when the comultiplications are equal, and
the whole monoidal category of representations is then the official one. For a Hopf algebra the
duals, with their coevaluation, are the official duals.

## Main results

* `Published2.Links.HopfRep.tensorRep_eq_iff`: the tensor products of representations.
* `Published2.Links.HopfRep.toFDRep`: the monoidal categories.
* `Published2.Links.HopfRep.dual_eq`: the dual representations.
* `Published2.Links.HopfRep.coevaluation_eq_iff`: the coevaluations.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Published2.Links.HopfRep

universe u v

section Tensor

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Bialgebra k H]

variable (k H) in
/-- A bialgebra as a quasi-bialgebra: the associator is `1`. -/
def ofBialgebra : Hopf.QuasiBialgebra k H where
  comul := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  associator := 1
  comul_associator h := by
    rw [Units.val_one, mul_one, one_mul]
    exact Coalgebra.coassoc_symm_apply (R := k) h
  pentagon := by
    simp only [Units.val_one, map_one, mul_one, one_mul]
    rfl
  counit_comul h :=
    (congrArg _ (Coalgebra.rTensor_counit_comul (R := k) h)).trans (one_smul k h)
  comul_counit h :=
    (congrArg _ (Coalgebra.lTensor_counit_comul (R := k) h)).trans (one_smul k h)
  counit_associator := by simp

/-- **Tensor products of representations.** The tensor product of representations of a
quasi-bialgebra `Q` on the algebra `H` is the official one of a bialgebra structure on `H` exactly
when `Q` has the comultiplication of this bialgebra. -/
theorem tensorRep_eq_iff {Q : Hopf.QuasiBialgebra k H} :
    (∀ (V W : Type v) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W),
      Q.tensorRep ρ σ = Bialgebra.tensorRep ρ σ) ↔ Q.comul = Bialgebra.comulAlgHom k H := by
  refine ⟨fun h => AlgHom.ext fun a => ?_, fun hQ V W _ _ _ _ ρ σ => ?_⟩
  · -- the tensor square of the regular representation is faithful
    have key (t : H ⊗[k] H) : Hopf.extTensorRep (Algebra.lmul k H) (Algebra.lmul k H) t
        ((1 : H) ⊗ₜ[k] (1 : H)) = t := by
      induction t with
      | zero => simp
      | tmul a b => simp
      | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]
    have := LinearMap.congr_fun (AlgHom.congr_fun (h H H (Algebra.lmul k H) (Algebra.lmul k H)) a)
      ((1 : H) ⊗ₜ[k] (1 : H))
    exact (key _).symm.trans (this.trans (key _))
  · rw [Hopf.QuasiBialgebra.tensorRep, hQ]
    rfl

end Tensor

section Category

variable {k : Type u} {H : Type v} [Field k] [Ring H]

open Hopf.QuasiBialgebra (Rep)

section Bialgebra

variable [Bialgebra k H]

/-- **Tensor products of finite-dimensional representations.** For a bialgebra, the tensor product
of two objects of the category of representations of its quasi-bialgebra has the official tensor
product of the two actions. -/
theorem tensor_eq (M N : Rep (ofBialgebra k H)) :
    Rep.tensor M N = ({ V := M.V ⊗[k] N.V, ρ := Hopf.tensorRep M.ρ N.ρ } : Hopf.FDRep k H) := rfl

/-- The associativity constraint of the quasi-bialgebra of a bialgebra is the reassociation of
vector spaces. -/
theorem assocMap_ofBialgebra (M N P : Rep (ofBialgebra k H)) :
    (ofBialgebra k H).assocMap M.ρ N.ρ P.ρ = (TensorProduct.assoc k M.V N.V P.V).toLinearMap := by
  rw [Hopf.QuasiBialgebra.assocMap, show (ofBialgebra k H).associator.val = 1 from rfl, map_one]
  rfl

variable (k H) in
/-- The representations of the quasi-bialgebra of a bialgebra are the representations of the
bialgebra. -/
def toFDRep : Rep (ofBialgebra k H) ⥤ Hopf.FDRep k H := 𝟭 (Hopf.FDRep k H)

instance : (toFDRep k H).IsEquivalence := inferInstanceAs (𝟭 (Hopf.FDRep k H)).IsEquivalence

variable (k H) in
/-- The two categories of representations are the same monoidal category: the comparison maps of
this equivalence are identities. -/
@[instance_reducible]
def toFDRepCoreMonoidal : (toFDRep k H).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := rfl
  μIso_hom_natural_right _ _ := rfl
  associativity M N P := Hopf.FDRep.hom_ext <| TensorProduct.ext_threefold fun x y z =>
    LinearMap.congr_fun (assocMap_ofBialgebra M N P) ((x ⊗ₜ y) ⊗ₜ z)
  left_unitality _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)

end Bialgebra

variable [HopfAlgebra k H]

variable (k H) in
/-- The antipode `S` of a Hopf algebra is an antipode `(S, 1, 1)` of its quasi-bialgebra. -/
theorem isAntipode_ofBialgebra :
    (ofBialgebra k H).IsAntipode (HopfAlgebra.antipode k) 1 1 := by
  have h₁ : Hopf.mulInsertTwo (HopfAlgebra.antipode k) (1 : H) LinearMap.id =
      LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H := by
    ext x y
    simp
  have h₂ : Hopf.mulInsertTwo LinearMap.id (1 : H) (HopfAlgebra.antipode k) =
      LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H := by
    ext x y
    simp
  refine ⟨HopfAlgebra.antipode_one, HopfAlgebra.antipode_mul_antidistrib, fun a => ?_,
    fun a => ?_, ?_, ?_⟩
  · rw [h₁]
    exact (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · rw [h₂]
    exact (HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · rw [show (ofBialgebra k H).associator.val = (1 ⊗ₜ[k] 1) ⊗ₜ[k] 1 from rfl,
      Hopf.mulInsertThree_tmul]
    simp
  · rw [show (ofBialgebra k H).associator⁻¹.val = (1 ⊗ₜ[k] 1) ⊗ₜ[k] 1 from
      congrArg Units.val (inv_one (G := ((H ⊗[k] H) ⊗[k] H)ˣ)), Hopf.mulInsertThree_tmul]
    simp

/-- **Dual representations.** For a Hopf algebra with antipode `S`, the dual of a representation
through the antipode `(S, 1, 1)` of its quasi-bialgebra is the official dual representation. -/
theorem dual_eq (M : Rep (ofBialgebra k H)) :
    Rep.dual (isAntipode_ofBialgebra k H) M =
      ({ V := Module.Dual k M.V, ρ := Hopf.dualRep M.ρ } : Hopf.FDRep k H) := rfl

/-- The duals through all other antipodes `(S', α, β)` of the quasi-bialgebra of a Hopf algebra are
isomorphic to the official dual. -/
def dualIso {S' : H →ₗ[k] H} {α β : H} (h : (ofBialgebra k H).IsAntipode S' α β)
    (M : Rep (ofBialgebra k H)) :
    (toFDRep k H).obj (Rep.dual h M) ≅ { V := Module.Dual k M.V, ρ := Hopf.dualRep M.ρ } :=
  (toFDRep k H).mapIso
    (rightDualIso (Rep.exactPairing h M) (Rep.exactPairing (isAntipode_ofBialgebra k H) M))

/-- **Coevaluations.** Let `(S, α, β)` be an antipode of a quasi-bialgebra on the algebra of a Hopf
algebra. The coevaluation of a representation of the quasi-bialgebra is the official one of the
Hopf algebra exactly when `β` acts as the identity. -/
theorem coevaluation_eq_iff {Q : Hopf.QuasiBialgebra k H} {S : H →ₗ[k] H} {α β : H}
    (h : Q.IsAntipode S α β) (M : Rep Q) :
    (Rep.coevaluation h M).1 =
      (HopfAlgebra.FDRep.coevaluation { carrier := M.V, ρ := M.ρ }).toLinearMap ↔ M.ρ β = 1 := by
  change Hopf.coevaluationEnd (M.ρ β) = _root_.coevaluation k M.V ↔ _
  refine ⟨fun hβ => ?_, fun hβ => ?_⟩
  · have := Hopf.tensorDualToEnd_coevaluationEnd (M.ρ β) 1
    rw [hβ, LinearMap.tensorDualToEnd_coevaluation, one_smul] at this
    exact this.symm
  · rw [hβ, Hopf.coevaluationEnd, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_comp]

/-- For the antipode `(S, 1, 1)` of the quasi-bialgebra of a Hopf algebra, the coevaluation of every
representation is the official one. -/
theorem coevaluation_eq (M : Rep (ofBialgebra k H)) :
    (Rep.coevaluation (isAntipode_ofBialgebra k H) M).1 =
      (HopfAlgebra.FDRep.coevaluation { carrier := M.V, ρ := M.ρ }).toLinearMap :=
  (coevaluation_eq_iff (isAntipode_ofBialgebra k H) M).2 (map_one M.ρ)

end Category

end Published2.Links.HopfRep

end
