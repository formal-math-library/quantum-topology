/-
The simple highest weight modules in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.Links2.Proofs.QuantumGroup.HighestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericTensorBound
import Canon.QuantumGroup.Verma

/-!
# The simple highest weight modules in the two parts of the library

For a Cartan datum of finite type, the object `Canon.QuantumGroup.highestWeightObject D n` of the
category of finite-dimensional modules over the generic quantum group of the root lattice is the
simple quotient `L(λ)` of the Verma module, for the weight `λ` with `⟨h_i, λ⟩ = n i`.

## Main statements

* `Published2.Links.QuantumGroup.isFiniteType_cartanDatum_iff`: the notions of finite type.
* `Published2.Links.QuantumGroup.exists_highestWeightObject_equiv`: the isomorphism.
-/

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup _root_.QuantumGroup.IntegrableModule

/-- The Cartan data of finite type of the two parts of the library correspond. -/
theorem isFiniteType_cartanDatum_iff {I : Type*} [Fintype I] (D : Canon.CartanDatum I) :
    (cartanDatum D).IsFiniteType ↔ D.IsFiniteType := by
  refine ⟨fun h => (cartanDatum D).isFiniteType_toOther h, fun h x hx => ?_⟩
  have h1 := h.2 (Finsupp.equivFunOnFinite.symm x) fun h0 =>
    hx (funext fun i => DFunLike.congr_fun h0 i)
  rwa [← toOther_cartanDatum D, CartanDatum.form_toOther_self] at h1

variable {I : Type} {D : Canon.CartanDatum I}

/-- For a Cartan datum of finite type, the module `V(λ)` of the numbers `n i`, as an object of the
category of finite-dimensional modules over the generic quantum group, is the simple module `L(λ)`
of the weight with `⟨h_i, λ⟩ = n i`: there is an isomorphism of vector spaces that respects the
actions of the quantum group. -/
theorem exists_highestWeightObject_equiv (hD : D.IsFiniteType) (n : I → ℕ) :
    ∃ e : Canon.QuantumGroup.highestWeightObject D n hD ≃ₗ[RatFunc ℚ]
        SimpleModule (genericParameter ℚ) (RootDatum.rootLattice (cartanDatum D))
          (RootForm.rootWeight (cartanDatum D) n),
      ∀ u v, e (genericQuantumGroup D u • v) = u • e v := by
  have := hD.1
  have := Fintype.ofFinite I
  obtain ⟨W, lam, hlam, rfl⟩ := exists_labels_eq D n
  obtain ⟨e⟩ := uqModule_nonempty_equiv_simpleModule (cartanDatum D) (labels W lam)
    (RootDatum.rootLattice (cartanDatum D)) ((isFiniteType_cartanDatum_iff D).2 hD)
    (RootForm.rootWeight_root (cartanDatum D) (labels W lam))
  let e' : IntegrableModule W lam hlam ≃ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice (cartanDatum D))] SimpleModule (genericParameter ℚ)
        (RootDatum.rootLattice (cartanDatum D)) (RootForm.rootWeight (cartanDatum D) _) := e
  refine ⟨(highestWeightModule W lam hlam).trans (e'.restrictScalars (RatFunc ℚ)), fun u v => ?_⟩
  exact (congrArg e' (highestWeightModule_smul W lam hlam u v)).trans (map_smul e' u _)

end Published2.Links.QuantumGroup
