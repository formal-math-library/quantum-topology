/-
The conjugation involution from the existence and uniqueness of naturality maps.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.NaturalitySystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.Proofs.NaturalityMaps

/-!
# The conjugation involution from naturality

Two conjugates of one vertex are joined by a naturality map, that of the identity of the manifold,
under which the maps `η` correspond.  So, when naturality maps exist and are unique up to homotopy,
the maps `ι = Φ ∘ η` exist and are unique up to homotopy.  As conjugation carries naturality maps to
naturality maps, they commute with the maps `ι`, and `ι` is its own inverse, up to homotopy.

## Main results

* `FurtherProofs.FloerNaturality.exists_isConjugationInvolution`: existence.
* `FurtherProofs.FloerNaturality.areHomotopic_of_isConjugationInvolution`: uniqueness.
* `FurtherProofs.FloerNaturality.areHomotopic_comp_isConjugationInvolution`: compatibility with
  naturality maps.
* `FurtherProofs.FloerNaturality.areHomotopic_id_of_isConjugationInvolution`: the involution.
-/

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis StatementNotions

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  (hs : SmoothEulerStructure.conj s = s')

section Conjugates

variable {n : FloerVertex X f s} {n' n'' : FloerVertex X f s'}
  {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} {k : n.diagram.Surface ≃ₜ n''.diagram.Surface}
include hs

/-- The relabelling between two conjugates of one vertex is `η` back and then `η`. -/
theorem conjugationIso_trans (hc : n.IsConjugate n' h) (hc' : n.IsConjugate n'' k) :
    n'.carryTuples n'' (h.symm.trans k) =
      n.conjugationIso n'' k ∘ₗ n'.conjugationIso n h.symm := by
  obtain ⟨e, he, he'⟩ := hc.symm.exists_equiv (conj_symm hs) hs
  obtain ⟨d, hd, hd'⟩ := hc'.exists_equiv hs (conj_symm hs)
  have hed : ∀ y z, Carries (h.symm.trans k) y.1.1 z.1.1 ↔ z = e.trans d y := fun y z => by
    have hy : Carries (k ∘ h.symm) y.1.1 (d (e y)).1.1 :=
      ((he y _).2 rfl).trans ((hd _ _).2 rfl)
    refine ⟨fun hyz => Subtype.ext (Subtype.ext (Carries.unique hyz hy)), ?_⟩
    rintro rfl
    exact hy
  rw [he', hd', FloerVertex.carryTuples_eq_lmapDomain (e.trans d) hed]
  exact Finsupp.lmapDomain_comp (ZMod 2) (ZMod 2) (Prod.map (⇑e) id) (Prod.map (⇑d) id)

/-- **Two conjugates of one vertex** are joined by a naturality map, that of the identity of the
manifold, which carries the one map `η` to the other. -/
theorem exists_isNaturalityMap_conjugationIso (hc : n.IsConjugate n' h)
    (hc' : n.IsConjugate n'' k) :
    ∃ Θ, IsNaturalityMap n' n'' Θ ∧
      Θ ∘ₗ n.conjugationIso n' h = n.conjugationIso n'' k := by
  have hΘ : IsEquivariantChainMap n'.chainU n'.chainDifferential n''.chainU n''.chainDifferential
      (n'.carryTuples n'' (h.symm.trans k)) := by
    rw [conjugationIso_trans hs hc hc']
    exact (hc'.isEquivariantChainMap_conjugationIso hs (conj_symm hs)).comp
      (hc.symm.isEquivariantChainMap_conjugationIso (conj_symm hs) hs)
  refine ⟨_, .diffeomorphism (BasedDiffeomorphism.id X) (BasedDiffeomorphism.isIsotopicToId_id X) _
    (hc.isTransport hc') _ hΘ.homotopic, ?_⟩
  rw [conjugationIso_trans hs hc hc', LinearMap.comp_assoc,
    hc.conjugationIso_comp hs (conj_symm hs), LinearMap.comp_id]

end Conjugates

variable {n k : FloerVertex X f s} {m l : FloerVertex X f s'}

include hs in
/-- A conjugation involution is homotopic to `η` to the conjugate vertex and a naturality map. -/
theorem exists_areHomotopic_conjugationEquiv {ι : n.Chains →ₗ[ZMod 2] m.Chains}
    (h : IsConjugationInvolution n m ι) :
    ∃ Φ, IsNaturalityMap (conjugateVertex hs n) m Φ ∧
      n.AreHomotopic m ι (Φ ∘ₗ (conjugationEquiv hs n).toLinearMap) := by
  obtain ⟨-, -, n', h, Φ, hc, hΦ, e⟩ := h
  obtain ⟨Θ, hΘ, eΘ⟩ :=
    exists_isNaturalityMap_conjugationIso hs (isConjugate_conjugateVertex hs n) hc
  rw [← eΘ, ← conjugationEquiv_toLinearMap] at e
  exact ⟨Φ ∘ₗ Θ, hΘ.trans hΦ, e⟩

variable (S' : HasNaturalityMaps f s')
include hs S'

/-- **Conjugation involutions exist** where naturality maps do. -/
theorem exists_isConjugationInvolution
    (hnm : (⟨m.diagram, m.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
      ⟨n.diagram, n.path⟩) : ∃ ι, IsConjugationInvolution n m ι := by
  obtain ⟨Φ, hΦ⟩ := S'.exists_map (conjugateVertex hs n) m
  have h := isEquivariantChainMap_conjugationEquiv hs n
  rw [conjugationEquiv_toLinearMap] at h
  exact ⟨_, hs, hnm, _, _, Φ, isConjugate_conjugateVertex hs n, hΦ,
    ((S'.isEquivariantChainMap hΦ).comp h).homotopic⟩

/-- **Conjugation involutions are unique** up to homotopy. -/
theorem areHomotopic_of_isConjugationInvolution {ι ι' : n.Chains →ₗ[ZMod 2] m.Chains}
    (h : IsConjugationInvolution n m ι) (h' : IsConjugationInvolution n m ι') :
    n.AreHomotopic m ι ι' := by
  obtain ⟨Φ, hΦ, e⟩ := exists_areHomotopic_conjugationEquiv hs h
  obtain ⟨Φ', hΦ', e'⟩ := exists_areHomotopic_conjugationEquiv hs h'
  exact e.trans (((S'.areHomotopic _ _ _ _ hΦ hΦ').comp_right
    (isEquivariantChainMap_conjugationEquiv hs n)).trans e'.symm)

/-- **Naturality maps commute with conjugation involutions** up to homotopy. -/
theorem areHomotopic_comp_isConjugationInvolution (S : HasNaturalityMaps f s)
    {ι : n.Chains →ₗ[ZMod 2] m.Chains} {ι' : k.Chains →ₗ[ZMod 2] l.Chains}
    (h : IsConjugationInvolution n m ι) (h' : IsConjugationInvolution k l ι')
    {Φ : n.Chains →ₗ[ZMod 2] k.Chains} (hΦ : IsNaturalityMap n k Φ)
    {Ψ : m.Chains →ₗ[ZMod 2] l.Chains} (hΨ : IsNaturalityMap m l Ψ) :
    n.AreHomotopic l (Ψ ∘ₗ ι) (ι' ∘ₗ Φ) := by
  obtain ⟨Θ, hΘ, e⟩ := exists_areHomotopic_conjugationEquiv hs h
  obtain ⟨Θ', hΘ', e'⟩ := exists_areHomotopic_conjugationEquiv hs h'
  have h₁ := e.comp_left (S'.isEquivariantChainMap hΨ)
  have h₂ := e'.comp_right (S.isEquivariantChainMap hΦ)
  have h₃ := (S'.areHomotopic _ _ _ _ (hΘ.trans hΨ) ((isNaturalityMap_conjugate hs hΦ).trans
    hΘ')).comp_right (isEquivariantChainMap_conjugationEquiv hs n)
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, conjugateMap_comp_conjugationEquiv] at h₃
  exact h₁.trans (h₃.trans h₂.symm)

/-- **A conjugation involution is inverse to the one back**, up to homotopy. -/
theorem areHomotopic_id_of_isConjugationInvolution {ι : m.Chains →ₗ[ZMod 2] n.Chains}
    {ι' : n.Chains →ₗ[ZMod 2] m.Chains} (h : IsConjugationInvolution m n ι)
    (h' : IsConjugationInvolution n m ι') : m.AreHomotopic m (ι' ∘ₗ ι) LinearMap.id := by
  obtain ⟨Θ, hΘ, e⟩ := exists_areHomotopic_conjugationEquiv (conj_symm hs) h
  obtain ⟨Θ', hΘ', e'⟩ := exists_areHomotopic_conjugationEquiv hs h'
  obtain ⟨Ξ, hΞ, eΞ⟩ := exists_isNaturalityMap_conjugationIso hs
    (isConjugate_conjugateVertex (conj_symm hs) m).symm
    (isConjugate_conjugateVertex hs (conjugateVertex (conj_symm hs) m))
  rw [← conjugationEquiv_toLinearMap,
    (isConjugate_conjugateVertex (conj_symm hs) m).symm.conjugationIso_eq hs] at eΞ
  refine (e'.comp e).trans ?_
  have key : (Θ' ∘ₗ (conjugationEquiv hs n).toLinearMap) ∘ₗ
      Θ ∘ₗ (conjugationEquiv (conj_symm hs) m).toLinearMap = (Θ' ∘ₗ conjugateMap hs Θ) ∘ₗ Ξ := by
    refine LinearMap.ext fun v => congrArg Θ' ?_
    have h₁ := LinearMap.congr_fun (conjugateMap_comp_conjugationEquiv hs Θ)
      (conjugationEquiv (conj_symm hs) m v)
    have h₂ := LinearMap.congr_fun eΞ (conjugationEquiv (conj_symm hs) m v)
    refine h₁.symm.trans (congrArg (conjugateMap hs Θ) (h₂.symm.trans (congrArg Ξ ?_)))
    exact (conjugationEquiv (conj_symm hs) m).symm_apply_apply v
  rw [key]
  exact S'.areHomotopic _ _ _ _ (hΞ.trans ((isNaturalityMap_conjugate hs hΘ).trans hΘ')) (.refl m)

end FurtherProofs.FloerNaturality

end
