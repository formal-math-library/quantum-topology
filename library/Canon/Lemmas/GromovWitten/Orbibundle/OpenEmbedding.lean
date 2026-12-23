/-
Equivariant open embeddings on homotopy quotients.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Tower

/-!
# Equivariant open embeddings

An open embedding which commutes with the multiplicative group induces an open embedding of the
homotopy quotients.

## Main results

* `GromovWitten.isOpenEmbedding_homotopyQuotientMap`.
-/

open Set Topology StableMappingClass.Recon

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- An equivariant open embedding is one of the homotopy quotients. -/
theorem isOpenEmbedding_homotopyQuotientMap {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
    [MulAction (Unit → ℂˣ) P] [MulAction (Unit → ℂˣ) P'] [ContinuousSMul (Unit → ℂˣ) P']
    {g : C(P, P')} (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t • g x) (h : IsOpenEmbedding g) :
    IsOpenEmbedding (homotopyQuotientMap id g hg) := by
  refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) ?_ ?_
  · intro z z' hz
    obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨⟨x', e'⟩, rfl⟩ := Quotient.mk_surjective z'
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hz
    refine toOrbitSpace_eq_iff.2 ⟨t, Prod.ext (h.injective ?_) (Prod.ext_iff.1 ht).2⟩
    exact (hg t.1 x').trans (Prod.ext_iff.1 ht).1
  · intro O hO
    have h1 : homotopyQuotientMap id g hg '' O = toHomotopyQuotient ''
        (Prod.map g id '' (toHomotopyQuotient (ι := Unit) (P := P) ⁻¹' O)) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨q, rfl⟩ := Quotient.mk_surjective y
        exact ⟨_, ⟨q, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨_, hq, rfl⟩
    rw [h1]
    exact (isOpenQuotientMap_toOrbitSpace (⊤ : Subgroup (Unit → ℂˣ))).isOpenMap _
      ((h.isOpenMap.prodMap IsOpenMap.id) _ (hO.preimage (ContinuousMap.continuous _)))

end GromovWitten
