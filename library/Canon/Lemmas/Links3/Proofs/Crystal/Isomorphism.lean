import Canon.Lemmas.Links3.Proofs.Crystal.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Highest

/-!
# Isomorphisms of crystals

`Canon.Crystal.Iso.ofEquiv` makes a bijection that commutes with the weights, the maps `ε_i` and the
operators `f̃_i` an isomorphism of crystals.  These bijections are the isomorphisms in the sense of
`AbstractCrystal.IsIso`.
-/

namespace Published3.Links.Crystal

variable {I : Type*} {D : Canon.CartanDatum I} {X : Type*} [AddCommGroup X]
  {R : Canon.RootDatum D X} {B₁ B₂ : Type*} {C₁ : Canon.Crystal R B₁} {C₂ : Canon.Crystal R B₂}

/-- The bijection of an isomorphism of crystals is an isomorphism. -/
theorem isIso_toEquiv (φ : Canon.Crystal.Iso C₁ C₂) :
    (equivAbstract C₁).IsIso (equivAbstract C₂) φ.toEquiv :=
  ⟨φ.wt_apply, φ.eps_apply, φ.phi_apply, φ.e_apply, φ.f_apply⟩

/-- **Isomorphisms of crystals** are the bijections from which `Canon.Crystal.Iso.ofEquiv` makes
one. -/
theorem isIso_iff_exists_ofEquiv (ψ : B₁ ≃ B₂) :
    (equivAbstract C₁).IsIso (equivAbstract C₂) ψ ↔
      ∃ hwt heps hf, (Canon.Crystal.Iso.ofEquiv (C₁ := C₁) (C₂ := C₂) ψ hwt heps hf).toEquiv = ψ :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.2, rfl⟩,
    fun ⟨hwt, heps, hf, _⟩ => isIso_toEquiv (Canon.Crystal.Iso.ofEquiv ψ hwt heps hf)⟩

end Published3.Links.Crystal
