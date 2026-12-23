/-
Internal morphisms of a finite bimodule category, as an adjoint and as a module functor.
-/
import Canon.Lemmas.Links2.Proofs.ModuleCategory.InternalHom
import Canon.Lemmas.TensorCat.Dual.DualOpHom

/-!
# The internal Hom of a finite bimodule category

For a finite bimodule category `M` with exact internal Homs over finite tensor categories `A` and
`B`, the proofs pair `M` with its opposite by `(m, m₁) ↦ Hom(m₁, m)`. For fixed `m₁` this is a right
adjoint of acting on `m₁`, so it is the official functor `Hom(m₁, -)` from `M` to `A`.

## Main results

* `Published2.Links.ModuleCategory.dualOpHomIso`: the two functors `Hom(m₁, -)` are isomorphic.
* `Published2.Links.ModuleCategory.dualOpHomAdj_ofNatIsoRight`: through this isomorphism the two
  adjunctions are equal.
* `Published2.Links.ModuleCategory.isLeftModuleTransformation_dualOpHomIso`: the isomorphism is one
  of module functors.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite TensorCat

noncomputable section

namespace Published2.Links.ModuleCategory

section Tau

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : Type*} [Category* M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, TensorCat.InternalHom C m n)

/-- The comparisons `c ⊗ Hom(m, n) ⟶ Hom(m, c ⊙ₗ n)` of chosen internal Homs are those of the
adjunction that they form. -/
theorem tau_ihomAdjunction (c : C) (n : M) :
    Canon.InternalEnd.tau (Ostrik.ihomAdjunction ih) c n = Ostrik.tau ih c n :=
  Canon.InternalEnd.ext (Ostrik.ihomAdjunction ih)
    ((Canon.InternalEnd.tau_ev _ c n).trans (Ostrik.tau_ev ih c n).symm)

end Tau

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)

instance : HasInternalHom A.carrier M.carrier :=
  ⟨fun m => (Ostrik.ihomAdjunction (M.dualOpInternalHom m)).isLeftAdjoint⟩

variable [M.HasExactInternalHom] (n : M.dualOp.carrier)

/-- The functor `Hom(m₁, -)` from `M` to `A` that the pairing of the proofs gives for an object
`m₁`. -/
abbrev pairingFunctor : M.carrier ⥤ A.carrier :=
  M.dualOpHom.functor.flip.obj n

/-- The functor `Hom(m₁, -)` of the pairing is isomorphic to the official one. -/
def dualOpHomIso : pairingFunctor M n ≅ internalHomFunctor A.carrier (unop n) :=
  (M.dualOpHomAdj n).rightAdjointUniq (internalHomAdjunction A.carrier (unop n))

/-- **The two adjunctions agree**: the isomorphism of the functors `Hom(m₁, -)` carries the
adjunction of the pairing to the official one. -/
theorem dualOpHomAdj_ofNatIsoRight :
    (M.dualOpHomAdj n).ofNatIsoRight (dualOpHomIso M n) =
      internalHomAdjunction A.carrier (unop n) :=
  Adjunction.ext ((M.dualOpHomAdj n).unit_rightAdjointUniq_hom _)

attribute [local instance] FinTensorCat.rigidCategory

/-- **The two structures of module functors agree**: the isomorphism of the functors `Hom(m₁, -)`
is one of module functors. -/
theorem isLeftModuleTransformation_dualOpHomIso :
    letI : (pairingFunctor M n).LeftLinear A.carrier := M.dualOpHomLeftLinear n
    letI := internalHomFunctorLeftLinear A.carrier (M := M.carrier) (unop n)
    NatTrans.IsLeftModuleTransformation A.carrier (dualOpHomIso M n).hom := by
  let : (pairingFunctor M n).LeftLinear A.carrier := M.dualOpHomLeftLinear n
  let := internalHomFunctorLeftLinear A.carrier (M := M.carrier) (unop n)
  refine isLeftModuleTransformation_of_μₗ _ fun c m => ?_
  have h := tau_rightAdjointUniq (Ostrik.ihomAdjunction (M.dualOpInternalHom (unop n)))
    (internalHomAdjunction A.carrier (unop n)) c m
  rw [tau_ihomAdjunction, ← μₗ_internalHomFunctor] at h
  exact h.symm

end Published2.Links.ModuleCategory

end
