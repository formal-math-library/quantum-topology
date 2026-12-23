/-
Conjugate vertices and the maps of complexes that correspond under conjugation.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.HeegaardFloer.Conjugation.CanonicalVertex
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.HeegaardFloer.Conjugation.Relabel

/-!
# Maps of conjugate complexes

Every vertex of the system of complexes at a structure `s` has a conjugate at the conjugate of `s`,
and the identity of the intersection points is an isomorphism `η` between the two complexes.  So a
map of complexes gives one of the conjugate complexes.  This respects composites and homotopies, and
carries a map given by coefficients to the map with the same coefficients.

## Main definitions

* `FurtherProofs.FloerNaturality.conjugateVertex`: the conjugate of a vertex.
* `FurtherProofs.FloerNaturality.conjugationEquiv`: the isomorphism `η`.
* `FurtherProofs.FloerNaturality.conjugateMap`: the map of conjugate complexes.

## Main results

* `FurtherProofs.FloerNaturality.areHomotopic_conjugateMap`: homotopies are kept.
* `FurtherProofs.FloerNaturality.conjugateMap_levelMap`: maps given by coefficients.
-/

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour}
  {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hs : SmoothEulerStructure.conj s = s')

include hs in
/-- Conjugation of structures is symmetric. -/
theorem conj_symm : SmoothEulerStructure.conj s' = s :=
  hs ▸ conj_conj_class s

/-- The conjugate of a vertex: the conjugate diagram with the conjugate path. -/
def conjugateVertex (n : FloerVertex X f s) : FloerVertex X f s' :=
  n.conjugate (hs ▸ isAdmissibleFor_conjugateDiagram n.diagram n.isAdmissible)
    (FloerAnalysis.GenericPaths.conjPath_mem n.mem_generic)

/-- The conjugate of a vertex is one. -/
theorem isConjugate_conjugateVertex (n : FloerVertex X f s) :
    n.IsConjugate (conjugateVertex hs n) (conjugateHomeomorph n.diagram) :=
  n.isConjugate_conjugate _ _

/-- The isomorphism `η` from a complex to that of the conjugate vertex. -/
def conjugationEquiv (n : FloerVertex X f s) :
    n.Chains ≃ₗ[ZMod 2] (conjugateVertex hs n).Chains :=
  have hn := isConjugate_conjugateVertex hs n
  have h₁ := hn.conjugationIso_eq hs
  have h₂ := hn.symm.conjugationIso_eq (conj_symm hs)
  .ofLinearMap (n.carryTuples (conjugateVertex hs n) (conjugateHomeomorph n.diagram))
    ((conjugateVertex hs n).carryTuples n (conjugateHomeomorph n.diagram).symm)
    ((congrArg₂ (· ∘ₗ ·) h₁ h₂).symm.trans (hn.symm.conjugationIso_comp (conj_symm hs) hs))
    ((congrArg₂ (· ∘ₗ ·) h₂ h₁).symm.trans (hn.conjugationIso_comp hs (conj_symm hs)))

/-- The isomorphism `η` as a linear map. -/
theorem conjugationEquiv_toLinearMap (n : FloerVertex X f s) : (conjugationEquiv hs n).toLinearMap =
    n.conjugationIso (conjugateVertex hs n) (conjugateHomeomorph n.diagram) :=
  ((isConjugate_conjugateVertex hs n).conjugationIso_eq hs).symm

/-- The isomorphism `η` is a chain map. -/
theorem isEquivariantChainMap_conjugationEquiv (n : FloerVertex X f s) :
    IsEquivariantChainMap n.chainU n.chainDifferential (conjugateVertex hs n).chainU
      (conjugateVertex hs n).chainDifferential (conjugationEquiv hs n).toLinearMap := by
  rw [conjugationEquiv_toLinearMap]
  exact (isConjugate_conjugateVertex hs n).isEquivariantChainMap_conjugationIso hs (conj_symm hs)

/-- The inverse of `η` is a chain map. -/
theorem isEquivariantChainMap_conjugationEquiv_symm (n : FloerVertex X f s) :
    IsEquivariantChainMap (conjugateVertex hs n).chainU (conjugateVertex hs n).chainDifferential
      n.chainU n.chainDifferential (conjugationEquiv hs n).symm.toLinearMap := by
  have hn := (isConjugate_conjugateVertex hs n).symm
  rw [show (conjugationEquiv hs n).symm.toLinearMap = _ from
    (hn.conjugationIso_eq (conj_symm hs)).symm]
  exact hn.isEquivariantChainMap_conjugationIso (conj_symm hs) hs

variable {n m l : FloerVertex X f s}

/-- The map of conjugate complexes that corresponds to a map of complexes under `η`. -/
def conjugateMap (φ : n.Chains →ₗ[ZMod 2] m.Chains) :
    (conjugateVertex hs n).Chains →ₗ[ZMod 2] (conjugateVertex hs m).Chains :=
  (conjugationEquiv hs m).toLinearMap ∘ₗ φ ∘ₗ (conjugationEquiv hs n).symm.toLinearMap

/-- The map of conjugate complexes commutes with `η`. -/
theorem conjugateMap_comp_conjugationEquiv (φ : n.Chains →ₗ[ZMod 2] m.Chains) :
    conjugateMap hs φ ∘ₗ (conjugationEquiv hs n).toLinearMap =
      (conjugationEquiv hs m).toLinearMap ∘ₗ φ := by
  ext v
  simp [conjugateMap]

/-- The same with `η` read from the two vertices. -/
theorem conjugateMap_comp_conjugationIso (φ : n.Chains →ₗ[ZMod 2] m.Chains) :
    conjugateMap hs φ ∘ₗ n.conjugationIso (conjugateVertex hs n) (conjugateHomeomorph n.diagram) =
      m.conjugationIso (conjugateVertex hs m) (conjugateHomeomorph m.diagram) ∘ₗ φ := by
  rw [← conjugationEquiv_toLinearMap, ← conjugationEquiv_toLinearMap]
  exact conjugateMap_comp_conjugationEquiv hs φ

/-- The identity gives the identity. -/
theorem conjugateMap_id : conjugateMap hs (LinearMap.id : n.Chains →ₗ[ZMod 2] n.Chains) =
    LinearMap.id := by
  ext v
  simp [conjugateMap]

/-- Composites give composites. -/
theorem conjugateMap_comp (ψ : m.Chains →ₗ[ZMod 2] l.Chains) (φ : n.Chains →ₗ[ZMod 2] m.Chains) :
    conjugateMap hs (ψ ∘ₗ φ) = conjugateMap hs ψ ∘ₗ conjugateMap hs φ := by
  ext v
  simp [conjugateMap]

/-- Homotopic maps give homotopic maps of the conjugate complexes. -/
theorem areHomotopic_conjugateMap {φ ψ : n.Chains →ₗ[ZMod 2] m.Chains}
    (h : n.AreHomotopic m φ ψ) : (conjugateVertex hs n).AreHomotopic (conjugateVertex hs m)
      (conjugateMap hs φ) (conjugateMap hs ψ) :=
  (h.comp_right (isEquivariantChainMap_conjugationEquiv_symm hs n)).comp_left
    (isEquivariantChainMap_conjugationEquiv hs m)

/-- Homotopy inverses give homotopy inverses. -/
theorem isHomotopyInverse_conjugateMap {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    {ψ : m.Chains →ₗ[ZMod 2] n.Chains} (h : n.IsHomotopyInverse m φ ψ) :
    (conjugateVertex hs n).IsHomotopyInverse (conjugateVertex hs m) (conjugateMap hs φ)
      (conjugateMap hs ψ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨(areHomotopic_conjugateMap hs h₁.homotopic).1,
    (areHomotopic_conjugateMap hs h₂.homotopic).1, ?_, ?_⟩
  · rw [← conjugateMap_comp, ← conjugateMap_id hs]
    exact areHomotopic_conjugateMap hs h₃
  · rw [← conjugateMap_comp, ← conjugateMap_id hs]
    exact areHomotopic_conjugateMap hs h₄

/-- **Maps given by coefficients** correspond to the maps with the same coefficients at conjugate
generators. -/
theorem conjugateMap_levelMap
    {c : n.diagram.spinGenerators s → m.diagram.spinGenerators s → ℤ → ZMod 2}
    {c' : (conjugateVertex hs n).diagram.spinGenerators s' →
      (conjugateVertex hs m).diagram.spinGenerators s' → ℤ → ZMod 2}
    (hc : ∀ x y x' y', Carries (conjugateHomeomorph n.diagram) x.1.1 x'.1.1 →
      Carries (conjugateHomeomorph m.diagram) y.1.1 y'.1.1 → ∀ i, c' x' y' i = c x y i) :
    conjugateMap hs (levelMap c f.levels : n.Chains →ₗ[ZMod 2] m.Chains) =
      levelMap c' f.levels := by
  have h := (isConjugate_conjugateVertex hs n).levelMap_comp_conjugationIso
    (isConjugate_conjugateVertex hs m) hs (conj_symm hs) hs (conj_symm hs) hc
  rw [← conjugationEquiv_toLinearMap, ← conjugationEquiv_toLinearMap] at h
  ext1 v
  obtain ⟨v, rfl⟩ := (conjugationEquiv hs n).surjective v
  exact (LinearMap.congr_fun (conjugateMap_comp_conjugationEquiv hs _) v).trans
    (LinearMap.congr_fun h v).symm

end FurtherProofs.FloerNaturality

end
