/-
The anti-involution of a quantum group that keeps `E_i`, `F_i` and inverts the torus.
-/
import Canon.Bridge.Proofs.QuantumLie.Antipode
import Canon.Lemmas.Links2.Proofs.QuantumGroup.Datum
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SlTwoPresentation
import Canon.Lemmas.QuantumGroup.PBW.AntiInvolution
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Symmetries
import Canon.RepresentationTheory.QuantumGroup.SlTwo.SigmaAntiautomorphism

/-!
# The anti-involution `σ` of a quantum group

The quantum group `Canon.QuantumGroup R q` of a root datum `R`, which the proofs of this library
use, has an anti-involution `Canon.QuantumGroup.revHom R q` that keeps the `E_i` and the `F_i` and
sends `K_γ` to `K_{-γ}`. For the root lattice of `sl₂` it is the official anti-automorphism
`QuantumGroup.Uqsl2.sigma q` of `U_q(sl₂)`, at every parameter `q ≠ q⁻¹` of a field; at `q = q⁻¹`
the two presentations define different algebras. For an arbitrary root datum it is
`QuantumGroup.Uq.sigmaHom`, on the Drinfeld–Jimbo quantum group of the same lattice.

## Main definitions

* `Published2.Links.Reversal.latticeDatum R`: a root datum as official lattice data.
* `Published2.Links.Reversal.quantumGroupEquiv R q`: the isomorphism of the two quantum groups of
  `R`, which matches the generators.

## Main statements

* `Published2.Links.Reversal.revHom_rootLatticeEquiv`: the anti-involutions for `sl₂`.
* `Published2.Links.Reversal.revHom_quantumGroupEquiv`: the anti-involutions for a root datum.
-/

noncomputable section

open MulOpposite QuantumGroup
open Published2.Links.QuantumGroup (cartanDatum)
open Published2.Links.QuantumSlTwo (letterImage rootLatticeEquiv rootLatticeEquiv_gen)

namespace Published2.Links.Reversal

variable {k : Type*} [Field k] (q : kˣ)

/-- **The anti-involution of `U_q(sl₂)`.** For `q ≠ q⁻¹` the isomorphism from the official
`U_q(sl₂)` to the quantum group of the root lattice of type `A₁` carries the official
anti-automorphism `σ` to `Canon.QuantumGroup.revHom`. -/
theorem revHom_rootLatticeEquiv (hq : (q : k) ≠ ((q⁻¹ : kˣ) : k)) (x : Uqsl2 q) :
    Canon.QuantumGroup.revHom _ q (rootLatticeEquiv hq x) =
      op (rootLatticeEquiv hq (unop (Uqsl2.sigma q x))) := by
  refine DFunLike.congr_fun
    (f := (Canon.QuantumGroup.revHom _ q).comp (rootLatticeEquiv hq).toAlgHom)
    (g := (AlgHom.op (rootLatticeEquiv hq).toAlgHom).comp (Uqsl2.sigmaHom q))
    (Uqsl2.Presentation.algHom_ext q fun g => ?_) x
  change Canon.QuantumGroup.revHom _ q (rootLatticeEquiv hq (UqAt.gen _ 1 q g)) =
    op (rootLatticeEquiv hq (unop (Uqsl2.sigmaHom q (UqAt.gen _ 1 q g))))
  rw [Uqsl2.sigmaHom_gen, unop_op, rootLatticeEquiv_gen, rootLatticeEquiv_gen]
  cases g <;> simp [letterImage, Canon.QuantumGroup.revHom, Canon.QuantumGroup.Ki_eq]

section RootDatum

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)

/-- The official lattice data of a root datum: the elements `γ` with `K_γ = K_i` are the simple
roots, and the pairing with the `i`-th simple root is `d_i` times the `i`-th simple coroot. -/
def latticeDatum : LatticeDatum (cartanDatum D) X :=
  LatticeDatum.mk R.root
    (fun i => (AddMonoidHom.mulLeft (D.d i : ℤ)).comp (R.coroot i).toAddMonoidHom) fun i j => by
      simp [R.coroot_root, D.symmetrizable i j]

/-- The map from the official quantum group that matches the generators. -/
private def toQuantumGroup : Uq k q (latticeDatum R) →ₐ[k] Canon.QuantumGroup R q :=
  Uq.lift Canon.QuantumGroup.E Canon.QuantumGroup.F Canon.QuantumGroup.K
    Canon.QuantumGroup.K_zero Canon.QuantumGroup.K_mul_K Canon.QuantumGroup.K_mul_E
    Canon.QuantumGroup.K_mul_F Canon.QuantumGroup.E_mul_F_self
    (fun _ _ h => Canon.QuantumGroup.E_mul_F_of_ne h)
    (fun i j h => (qSerre_eq_quantumSerre (cartanDatum D) q _ i j).trans
      (Canon.QuantumGroup.quantumSerre_E h))
    fun i j h => (qSerre_eq_quantumSerre (cartanDatum D) q _ i j).trans
      (Canon.QuantumGroup.quantumSerre_F h)

/-- The image of `E_i`. -/
private theorem toQuantumGroup_E (i : I) :
    toQuantumGroup q R (Uq.E k q _ i) = Canon.QuantumGroup.E i :=
  Uq.lift_E ..

/-- The image of `F_i`. -/
private theorem toQuantumGroup_F (i : I) :
    toQuantumGroup q R (Uq.F k q _ i) = Canon.QuantumGroup.F i :=
  Uq.lift_F ..

/-- The image of `K_γ`. -/
private theorem toQuantumGroup_K (γ : X) :
    toQuantumGroup q R (Uq.K k q _ γ) = Canon.QuantumGroup.K γ :=
  Uq.lift_K ..

/-- The official quantum group of the lattice data of a root datum is the quantum group of the
root datum: the isomorphism matches the generators `E_i`, `F_i` and `K_γ`. -/
def quantumGroupEquiv : Uq k q (latticeDatum R) ≃ₐ[k] Canon.QuantumGroup R q :=
  AlgEquiv.ofAlgHom (toQuantumGroup q R)
    (Canon.QuantumGroup.lift (Uq.E k q _) (Uq.F k q _) (Uq.K k q _) fun a b h => by
      cases h with
      | K_zero => exact Uq.K_zero
      | K_add γ δ => exact Uq.K_mul_K γ δ
      | K_mul_E γ i => exact Uq.K_mul_E γ i
      | K_mul_F γ i => exact Uq.K_mul_F γ i
      | E_mul_F_self i => exact Uq.E_mul_F_sub i
      | E_mul_F_ne i j h => exact Uq.E_mul_F_comm h
      | serre_E i j h =>
        exact (qSerre_eq_quantumSerre (cartanDatum D) q _ i j).symm.trans (Uq.qSerre_E h)
      | serre_F i j h =>
        exact (qSerre_eq_quantumSerre (cartanDatum D) q _ i j).symm.trans (Uq.qSerre_F h))
    (Canon.QuantumGroup.algHom_ext (fun i => by simp [toQuantumGroup_E])
      (fun i => by simp [toQuantumGroup_F]) fun γ => by simp [toQuantumGroup_K])
    (AlgHom.ext fun x => by
      induction x using Uq.induction_on with
      | algebraMap r => simp
      | E i => simp [toQuantumGroup_E]
      | F i => simp [toQuantumGroup_F]
      | K μ => simp [toQuantumGroup_K]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | mul x y hx hy => rw [map_mul, map_mul, hx, hy])

/-- The isomorphism of the two quantum groups of a root datum on the generators `E_i`. -/
@[simp]
theorem quantumGroupEquiv_E (i : I) :
    quantumGroupEquiv q R (Uq.E k q _ i) = Canon.QuantumGroup.E i :=
  toQuantumGroup_E q R i

/-- The isomorphism of the two quantum groups of a root datum on the generators `F_i`. -/
@[simp]
theorem quantumGroupEquiv_F (i : I) :
    quantumGroupEquiv q R (Uq.F k q _ i) = Canon.QuantumGroup.F i :=
  toQuantumGroup_F q R i

/-- The isomorphism of the two quantum groups of a root datum on the generators `K_γ`. -/
@[simp]
theorem quantumGroupEquiv_K (γ : X) :
    quantumGroupEquiv q R (Uq.K k q _ γ) = Canon.QuantumGroup.K γ :=
  toQuantumGroup_K q R γ

/-- **The anti-involution of the quantum group of a root datum.** The isomorphism that matches
the generators carries `QuantumGroup.Uq.sigmaHom` to `Canon.QuantumGroup.revHom`, for every root
datum, every field and every non-zero `q`. -/
theorem revHom_quantumGroupEquiv (x : Uq k q (latticeDatum R)) :
    Canon.QuantumGroup.revHom R q (quantumGroupEquiv q R x) =
      op (quantumGroupEquiv q R (unop (Uq.sigmaHom k q _ x))) := by
  rw [← Uq.sigma_apply]
  induction x using Uq.induction_on with
  | algebraMap r => rw [Uq.sigma_algebraMap, AlgEquiv.commutes, AlgHom.commutes]; rfl
  | E i => simp [Canon.QuantumGroup.revHom]
  | F i => simp [Canon.QuantumGroup.revHom]
  | K μ => simp [Canon.QuantumGroup.revHom]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, op_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, Uq.sigma_mul, map_mul, op_mul, hx, hy]

end RootDatum

end Published2.Links.Reversal
