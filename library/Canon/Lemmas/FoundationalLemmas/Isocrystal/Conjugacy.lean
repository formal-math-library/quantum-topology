import Canon.Lemmas.FoundationalLemmas.Isocrystal.KottwitzSet

/-!
# The tensor family of isomorphisms between the isocrystals of conjugate elements

The action of `g` in all representations at once is a natural family of automorphisms, compatible
with tensor products, and it carries the isocrystal with `G`-structure of `b` to that of
`g b σ(g)⁻¹`.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

variable {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}

/-- Elements with the same class in `B(G)` have isomorphic isocrystals with `G`-structure: some
family of linear automorphisms, natural in the representation and compatible with tensor
products, carries the Frobenius of one to that of the other. -/
theorem exists_tensorIso_of_mk_eq {b d : G.obj (fieldL p k)}
    (h : (Quot.mk _ b : KottwitzSet p k G) = Quot.mk _ d) :
    ∃ θ : ∀ {V : Type} [AddCommGroup V] [Module (FixedField p k) V],
        AlgebraicGroup.Representation G V →
          (K(p, k) ⊗[(FixedField p k)] V) ≃ₗ[K(p, k)] (K(p, k) ⊗[(FixedField p k)] V),
      (∀
          {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
          [FiniteDimensional (FixedField p k) V]
          (ρ : AlgebraicGroup.Representation G V) (x : K(p, k) ⊗[(FixedField p k)] V),
        (GIsocrystal.ofElement d).frob ρ (θ ρ x) = θ ρ ((GIsocrystal.ofElement b).frob ρ x)) ∧
      (∀ {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
          [AddCommGroup W] [Module (FixedField p k) W]
          (ρ : AlgebraicGroup.Representation G V) (ρ' : AlgebraicGroup.Representation G W)
          (f : V →ₗ[(FixedField p k)] W),
        (∀ R g x, (ρ'.act R g).1 (f.lTensor R x) = f.lTensor R ((ρ.act R g).1 x)) →
          ∀ x, θ ρ' (f.lTensor _ x) = f.lTensor _ (θ ρ x)) ∧
      ∀ {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
          [AddCommGroup W] [Module (FixedField p k) W]
        (ρ : AlgebraicGroup.Representation G V) (ρ' : AlgebraicGroup.Representation G W)
        (τ : AlgebraicGroup.Representation G (V ⊗[(FixedField p k)] W)),
        (∀ (R : CommAlgCat.{0} (FixedField p k)) g v w,
          AlgebraTensorModule.distribBaseChange (FixedField p k) R V W
              ((τ.act R g).1 (1 ⊗ₜ (v ⊗ₜ w))) =
            (ρ.act R g).1 (1 ⊗ₜ v) ⊗ₜ (ρ'.act R g).1 (1 ⊗ₜ w)) → ∀ v w,
        AlgebraTensorModule.distribBaseChange (FixedField p k) _ V W (θ τ (1 ⊗ₜ (v ⊗ₜ w))) =
          θ ρ (1 ⊗ₜ v) ⊗ₜ θ ρ' (1 ⊗ₜ w) := by
  obtain ⟨g, rfl⟩ := kottwitzSet_mk_eq_iff.1 h
  exact ⟨fun ρ => LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.act (fieldL p k) g),
    fun ρ x => frobeniusOfElement_conj b g ρ x, fun ρ ρ' f hf x => hf (fieldL p k) g x,
    fun ρ ρ' τ hτ v w => hτ (fieldL p k) g v w⟩

end FoundationalLemmas.Isocrystal
