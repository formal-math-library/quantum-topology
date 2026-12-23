import Canon.Lemmas.Links3.Proofs.Alexander.GroupModule
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderTransport
import Canon.Published.Alexander.ModuleMap

/-!
# The maps of Alexander modules of groups

A homomorphism `f` of groups induces a map `Canon.AlexanderModule.mapLinear f t` from the Alexander
module of an element `t` to that of `f t`.  Under the isomorphisms of these modules with the
official ones it is the official induced map `Published.Alexander.Module.map`: of `f` itself, when
the modules are those of surjections onto the integers with the commutator subgroups as kernels,
and in general of the map of semidirect products that `f` gives.

## Main results

* `Published3.Links.AlexanderModule.mapLinear_eq`
* `Published3.Links.AlexanderModule.mapLinear_eq_semidirectProduct`
-/

open scoped LaurentPolynomial
open LaurentPolynomial SemidirectProduct

namespace Published3.Links.AlexanderModule

variable {G H : Type*} [Group G] [Group H]

/-- **The induced maps agree.**  Let `φ` and `ψ` be surjections of `G` and `H` onto the integers
whose kernels are the commutator subgroups, `f : G → H` a homomorphism with `ψ ∘ f = φ`, and `t` an
element over `1`.  Then the map of Alexander modules that `f` induces is the official one. -/
theorem mapLinear_eq {φ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hG : φ.ker = commutator G) {ψ : H →* Multiplicative ℤ} (hψ : Function.Surjective ψ)
    (hH : ψ.ker = commutator H) (f : G →* H) (hf : ψ.comp f = φ) {t : G}
    (ht : φ t = Multiplicative.ofAdd 1) :
    ∃ (a : Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Canon.AlexanderModule t)
      (b : Alexander.Module ψ hψ ≃ₗ[ℤ[T;T⁻¹]] Canon.AlexanderModule (f t)),
      (∀ k : φ.ker, a (Alexander.Module.mk φ hφ k) = mk t ⟨k, hG ▸ k.2⟩) ∧
      (∀ k : ψ.ker, b (Alexander.Module.mk ψ hψ k) = mk (f t) ⟨k, hH ▸ k.2⟩) ∧
      ∀ x, Canon.AlexanderModule.mapLinear f t (a x) = b (Published.Alexander.Module.map hφ hψ f hf x) := by
  obtain ⟨a, ha⟩ := exists_linearEquiv φ hφ hG t ht
  obtain ⟨b, hb⟩ := exists_linearEquiv ψ hψ hH (f t) ((DFunLike.congr_fun hf t).trans ht)
  refine ⟨a, b, ha, hb, fun x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Alexander.Module.mk_surjective φ hφ x
  rw [ha]
  exact (hb (Alexander.kerMap φ ψ f hf k)).symm

/-- The homomorphism of semidirect products of the commutator subgroups with the integers that a
homomorphism of groups gives. -/
def semidirectMap (f : G →* H) (t : G) :
    commutator G ⋊[conjHom t] Multiplicative ℤ →* commutator H ⋊[conjHom (f t)] Multiplicative ℤ :=
  SemidirectProduct.map (Canon.AlexanderModule.commutatorMap f) (MonoidHom.id _) fun n ↦ by
    ext c
    simp [← map_zpow, MulAut.conjNormal_apply]

/-- **Every induced map is official.**  For any homomorphism `f` of groups and any element `t` the
map of Alexander modules is the official map of the semidirect products whose official modules they
are. -/
theorem mapLinear_eq_semidirectProduct (f : G →* H) (t : G) :
    ∃ (a : Alexander.Module (SemidirectProduct.rightHom (φ := conjHom t))
        SemidirectProduct.rightHom_surjective ≃ₗ[ℤ[T;T⁻¹]] Canon.AlexanderModule t)
      (b : Alexander.Module (SemidirectProduct.rightHom (φ := conjHom (f t)))
        SemidirectProduct.rightHom_surjective ≃ₗ[ℤ[T;T⁻¹]] Canon.AlexanderModule (f t)),
      (∀ c, a (Alexander.Module.mk _ _ ⟨SemidirectProduct.inl c, rfl⟩) = mk t c) ∧
      (∀ c, b (Alexander.Module.mk _ _ ⟨SemidirectProduct.inl c, rfl⟩) = mk (f t) c) ∧
      ∀ x, Canon.AlexanderModule.mapLinear f t (a x) =
        b (Published.Alexander.Module.map SemidirectProduct.rightHom_surjective
          SemidirectProduct.rightHom_surjective (semidirectMap f t) rfl x) := by
  obtain ⟨a, ha⟩ := exists_linearEquiv_semidirectProduct t
  obtain ⟨b, hb⟩ := exists_linearEquiv_semidirectProduct (f t)
  refine ⟨a, b, ha, hb, fun x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Alexander.Module.mk_surjective _ _ x
  obtain ⟨⟨c, n⟩, rfl : n = 1⟩ := k
  exact (congrArg _ (ha c)).trans (hb (Canon.AlexanderModule.commutatorMap f c)).symm

end Published3.Links.AlexanderModule
