/-
The conjugation maps of a transitive system of complexes with an equivariant conjugation.
-/
import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy

/-!
# The conjugation involution from naturality

Suppose the composites along moves between any two vertices form one class up to homotopy, every
vertex has a conjugate with `η` a chain isomorphism inverse to the `η` back, and conjugation
carries a composite to a composite.  Then the maps `ι = Φ ∘ η` form one class, which commutes with
the composites and squares to the identity up to homotopy.  Only the third hypothesis compares
counts of holomorphic polygons with those of the conjugate ones.

## Main definitions

* `FloerAnalysis.IsConjugationSystem`: the three hypotheses.

## Main results

* `FloerAnalysis.IsConjugationSystem.exists_isConjugationMap`,
  `FloerAnalysis.IsConjugationSystem.homotopic_of_isConjugationMap`: existence and uniqueness.
* `FloerAnalysis.IsConjugationSystem.natural`: compatibility with composites along moves.
* `FloerAnalysis.IsConjugationSystem.homotopic_sq`: the square is homotopic to the identity.
-/

open HeegaardFloer

namespace FloerAnalysis

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The composites along moves are transitive up to homotopy and conjugation acts on them. -/
structure IsConjugationSystem (f : Flavour) (s : X.SpinClass) : Prop where
  /-- Any two vertices are joined by a composite. -/
  exists_composite : ∀ n n' : FloerVertex X f s, ∃ Φ, IsChainMoveComposite n n' Φ
  /-- The composites between two vertices are homotopic. -/
  homotopic_composite : ∀ (n n' : FloerVertex X f s) Φ Φ', IsChainMoveComposite n n' Φ →
    IsChainMoveComposite n n' Φ' → n.AreHomotopic n' Φ Φ'
  /-- Every vertex has a conjugate. -/
  exists_conjugate : ∀ n : FloerVertex X f s, ∃ (n' : FloerVertex X f s) (h : _),
    n.IsConjugate n' h
  /-- The map `η` is a chain map and the vertex is a conjugate of its conjugates, by an `η` that
  is the inverse of the first. -/
  conjugate_symm : ∀ (n n' : FloerVertex X f s) h, n.IsConjugate n' h →
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
        (n.conjugationIso n' h) ∧
      ∃ k, n'.IsConjugate n k ∧ n'.conjugationIso n k ∘ₗ n.conjugationIso n' h = LinearMap.id
  /-- Conjugation carries a composite to a composite. -/
  equivariant : ∀ (n n' m m' : FloerVertex X f s) h k Φ, n.IsConjugate n' h →
    m.IsConjugate m' k → IsChainMoveComposite n m Φ →
      ∃ Φ', IsChainMoveComposite n' m' Φ' ∧
        n.AreHomotopic m' (Φ' ∘ₗ n.conjugationIso n' h) (m.conjugationIso m' k ∘ₗ Φ)

namespace IsConjugationSystem

variable (S : IsConjugationSystem f s)
include S

/-- A composite is a chain map. -/
theorem isEquivariantChainMap {n n' : FloerVertex X f s} {Φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsChainMoveComposite n n' Φ) :
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential Φ :=
  (S.homotopic_composite n n' Φ Φ h h).1

/-- A composite has a homotopy inverse, any composite back. -/
theorem isHomotopyInverse {n n' : FloerVertex X f s} {Φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {Ψ : n'.Chains →ₗ[ZMod 2] n.Chains} (h : IsChainMoveComposite n n' Φ)
    (h' : IsChainMoveComposite n' n Ψ) : n.IsHomotopyInverse n' Φ Ψ :=
  ⟨S.isEquivariantChainMap h, S.isEquivariantChainMap h',
    S.homotopic_composite n n _ _ (h.trans h') (.refl n),
    S.homotopic_composite n' n' _ _ (h'.trans h) (.refl n')⟩

/-- Conjugation maps exist. -/
theorem exists_isConjugationMap (hs : SmoothEulerStructure.conj s = s)
    (n : FloerVertex X f s) : ∃ ι, n.IsConjugationMap ι := by
  obtain ⟨n', h, hc⟩ := S.exists_conjugate n
  obtain ⟨Φ, hΦ⟩ := S.exists_composite n' n
  exact ⟨_, hs, n', h, Φ, hc, hΦ,
    ((S.isEquivariantChainMap hΦ).comp (S.conjugate_symm n n' h hc).1).homotopic⟩

/-- Any two conjugation maps at a vertex are homotopic. -/
theorem homotopic_of_isConjugationMap {n : FloerVertex X f s}
    {ι ι' : n.Chains →ₗ[ZMod 2] n.Chains} (hι : n.IsConjugationMap ι)
    (hι' : n.IsConjugationMap ι') : n.AreHomotopic n ι ι' := by
  obtain ⟨-, n₁, h₁, Φ₁, hc₁, hΦ₁, e₁⟩ := hι
  obtain ⟨-, n₂, h₂, Φ₂, hc₂, hΦ₂, e₂⟩ := hι'
  obtain ⟨Θ, hΘ, eΘ⟩ := S.equivariant n n₁ n n₂ h₁ h₂ _ hc₁ hc₂ (.refl n)
  rw [LinearMap.comp_id] at eΘ
  refine e₁.trans (.trans ?_ e₂.symm)
  refine ((S.homotopic_composite n₁ n _ _ hΦ₁ (hΘ.trans hΦ₂)).comp_right
    (S.conjugate_symm n n₁ h₁ hc₁).1).trans ?_
  rw [LinearMap.comp_assoc]
  exact eΘ.comp_left (S.isEquivariantChainMap hΦ₂)

/-- Composites along moves commute with the conjugation maps up to homotopy. -/
theorem natural {n m : FloerVertex X f s} {ι : n.Chains →ₗ[ZMod 2] n.Chains}
    {ι' : m.Chains →ₗ[ZMod 2] m.Chains} {Φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hι : n.IsConjugationMap ι) (hι' : m.IsConjugationMap ι')
    (hΦ : IsChainMoveComposite n m Φ) : n.AreHomotopic m (Φ ∘ₗ ι) (ι' ∘ₗ Φ) := by
  obtain ⟨-, n', h, Φn, hcn, hΦn, en⟩ := hι
  obtain ⟨-, m', k, Φm, hcm, hΦm, em⟩ := hι'
  obtain ⟨Θ, hΘ, eΘ⟩ := S.equivariant n n' m m' h k Φ hcn hcm hΦ
  have hη := (S.conjugate_symm n n' h hcn).1
  refine (en.comp_left (S.isEquivariantChainMap hΦ)).trans (.trans ?_
    (em.symm.comp_right (S.isEquivariantChainMap hΦ)))
  rw [← LinearMap.comp_assoc, LinearMap.comp_assoc Φ]
  refine ((S.homotopic_composite n' m _ _ (hΦn.trans hΦ) (hΘ.trans hΦm)).comp_right hη).trans ?_
  rw [LinearMap.comp_assoc]
  exact eΘ.comp_left (S.isEquivariantChainMap hΦm)

/-- A conjugation map squares to the identity up to homotopy. -/
theorem homotopic_sq {n : FloerVertex X f s} {ι : n.Chains →ₗ[ZMod 2] n.Chains}
    (hι : n.IsConjugationMap ι) : n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id := by
  obtain ⟨-, n', h, Φ, hc, hΦ, e⟩ := hι
  obtain ⟨hη, k, hk, hkη⟩ := S.conjugate_symm n n' h hc
  obtain ⟨Θ, hΘ, eΘ⟩ := S.equivariant n' n n n' k h Φ hk hc hΦ
  refine (e.comp e).trans ?_
  rw [show (Φ ∘ₗ n.conjugationIso n' h) ∘ₗ Φ ∘ₗ n.conjugationIso n' h =
    Φ ∘ₗ (n.conjugationIso n' h ∘ₗ Φ) ∘ₗ n.conjugationIso n' h from rfl]
  refine ((eΘ.symm.comp_right hη).comp_left (S.isEquivariantChainMap hΦ)).trans ?_
  rw [LinearMap.comp_assoc, hkη, LinearMap.comp_id]
  exact S.homotopic_composite n n _ _ (hΘ.trans hΦ) (.refl n)

end IsConjugationSystem

end FloerAnalysis
