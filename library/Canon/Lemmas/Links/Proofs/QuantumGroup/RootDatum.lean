import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum

/-!
# Root data of a Cartan datum

A root datum `Matrix.RootDatum` of a generalised Cartan matrix lives on two lattices in perfect
duality and has distinct simple roots and distinct simple coroots. A root datum `Canon.RootDatum`
of a Cartan datum lives on one abelian group and takes the simple coroots as functionals on it.
For the matrix of a Cartan datum the former are those of the latter with distinct roots and
distinct coroots on a lattice, together with an identification of the second lattice with the dual
of the first.

## Main definitions

* `Published.Links.RootDatum.ofMatrix`: the root datum `Canon.RootDatum` of a `Matrix.RootDatum`.
* `Published.Links.RootDatum.equiv`: the bijection.
-/

noncomputable section

namespace Published.Links.RootDatum

open Module

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (C : QuantumGroup.CartanDatum I)

/-- The root datum `Canon.RootDatum` of a `Matrix.RootDatum`: the same simple roots, and the simple
coroots as functionals on the weights. -/
@[simps]
def ofMatrix (D : C.cartan.RootDatum X Y) : Canon.RootDatum C.toOther X where
  root := D.simpleRoot
  coroot i := D.pairing (D.simpleCoroot i)
  coroot_root := D.pairing_simpleCoroot_simpleRoot

/-- On a lattice `X` the root data `Matrix.RootDatum` with the matrix of a Cartan datum are the
root data `Canon.RootDatum` with distinct simple roots and distinct simple coroots, together with
an isomorphism of the group of coweights with the dual of `X`. -/
def equiv [Free ℤ X] [Module.Finite ℤ X] : C.cartan.RootDatum X Y ≃
    {R : Canon.RootDatum C.toOther X // R.root.Injective ∧ R.coroot.Injective} ×
      (Y ≃ₗ[ℤ] Dual ℤ X) where
  toFun D :=
    have := D.isPerfPair
    (⟨ofMatrix C D, D.injective_simpleRoot,
      (LinearMap.IsPerfPair.bijective_left D.pairing).injective.comp D.injective_simpleCoroot⟩,
      D.pairing.toPerfPair)
  invFun p :=
    { isGeneralizedCartan :=
        ⟨C.cartan_diag, C.cartan_nonpos, fun _ _ =>
          ⟨C.toOther.a_eq_zero_symm, C.toOther.a_eq_zero_symm⟩⟩
      free_X := inferInstance
      finite_X := inferInstance
      free_Y := .of_equiv p.2.symm
      finite_Y := .equiv p.2.symm
      pairing := p.2
      isPerfPair := .of_bijective _ p.2.bijective
      simpleRoot := p.1.1.root
      simpleCoroot := fun i => p.2.symm (p.1.1.coroot i)
      injective_simpleRoot := p.1.2.1
      injective_simpleCoroot := p.2.symm.injective.comp p.1.2.2
      pairing_simpleCoroot_simpleRoot := fun i j => by
        simpa using p.1.1.coroot_root i j }
  left_inv D := by
    obtain ⟨_, _, _, _, _, p, _, _, h, _, _, _⟩ := D
    simp only [Matrix.RootDatum.mk.injEq]
    exact ⟨rfl, rfl, funext fun i => p.toPerfPair.symm_apply_apply (h i)⟩
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (LinearEquiv.ext fun _ => rfl)
    cases h : p.1.1
    simp [ofMatrix, h]

end Published.Links.RootDatum
