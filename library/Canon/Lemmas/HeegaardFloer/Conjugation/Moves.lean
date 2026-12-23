/-
A conjugation system from naturality and the equivariance of triangle maps.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.HeegaardFloer.Conjugation.Composite
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.Deformation
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.HeegaardFloer.Conjugation.StabilisationMove
import Canon.Lemmas.HeegaardFloer.Conjugation.Tautological

/-!
# Conjugation and the elementary moves

Generic paths stay generic under conjugation and long necks stay long, so `η` carries every
elementary move other than the triangle maps to a composite between the canonical conjugates of
its ends.  So transitivity up to homotopy and the equivariance of the triangle maps are all that a
conjugation system needs.

## Main results

* `FloerAnalysis.IsConjugationSystem.of_triangles`: the conjugation system.
-/

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **A conjugation system from naturality and triangles.**  For a self-conjugate `s` it is
enough that composites exist and are unique up to homotopy and that `η` carries to composites the
maps of the moves of the upper and of the lower circles. -/
theorem IsConjugationSystem.of_triangles (hs : SmoothEulerStructure.conj s = s)
    (hex : ∀ n n' : FloerVertex X f s, ∃ Φ, IsChainMoveComposite n n' Φ)
    (huniq : ∀ (n n' : FloerVertex X f s) Φ Φ', IsChainMoveComposite n n' Φ →
      IsChainMoveComposite n n' Φ' → n.AreHomotopic n' Φ Φ')
    (htri : ∀ (n m : FloerVertex X f s) (φ : n.Chains →ₗ[ZMod 2] m.Chains),
      ((∃ σ, IsUpperChainMap n m σ φ) ∨ ∃ σ, IsLowerChainMap n m σ φ) →
        ∃ (n' m' : FloerVertex X f s) (h : _) (k : _) (Φ' : n'.Chains →ₗ[ZMod 2] m'.Chains),
          n.IsConjugate n' h ∧ m.IsConjugate m' k ∧ IsChainMoveComposite n' m' Φ' ∧
            n.AreHomotopic m' (Φ' ∘ₗ n.conjugationIso n' h) (m.conjugationIso m' k ∘ₗ φ)) :
    IsConjugationSystem f s := by
  have hadm : ∀ n : FloerVertex X f s, (conjugateDiagram n.diagram).IsAdmissibleFor f s :=
    fun n => (congrArg _ hs).mp (isAdmissibleFor_conjugateDiagram n.diagram n.isAdmissible)
  have hmem : ∀ n : FloerVertex X f s,
      conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
        GenericPaths (conjugateDiagram n.diagram) := fun n =>
    GenericPaths.conjPath_mem n.mem_generic
  have hconj := fun n : FloerVertex X f s => n.isConjugate_conjugate (hadm n) (hmem n)
  refine of_moves hs hex huniq (fun n => ⟨_, _, hconj n⟩) fun n m μ φ hφ => ?_
  cases μ with
  | tautological _ _ d hd ht =>
    obtain ⟨ψ, hψ, e⟩ := exists_chainMove_tautological hs (hconj n) (hconj m) hd ht hφ
    exact ⟨_, _, _, _, ψ, hconj n, hconj m, hψ, e⟩
  | continuation _ J hJP =>
    have ht := isConjugateTriple_conjugateDiagram n.diagram
    obtain ⟨m', k, ψ, hm, hψ, e⟩ := exists_chainMove_continuation hs (hconj n) ht.marked_eq
      (fun x x' hx => by
        obtain rfl := (carries_iff_eq (conjugateHomeomorph n.diagram) x x').1 hx
        exact (symHomeomorph _ _).injective.mem_set_image)
      ht.metric_eq (fun _ h1 h2 => GenericPaths.mem_of_intertwinesPaths hJP h1 h2) hφ
    exact ⟨_, m', _, k, ψ, hconj n, hm, hψ, e⟩
  | deformation _ _ joined =>
    obtain ⟨ψ, hψ, e⟩ :=
      exists_chainMove_deformation hs hφ (hadm n) (hmem n) (hadm m) (hmem m)
    exact ⟨_, _, _, _, ψ, hconj n, hconj m, hψ, e⟩
  | upper _ _ σ => exact htri n m φ (.inl ⟨σ, hφ⟩)
  | lower _ _ σ => exact htri n m φ (.inr ⟨σ, hφ⟩)
  | stabilisation _ _ K ha hgen ε J' hst hlong =>
    obtain ⟨ψ, hψ, e⟩ := exists_chainMove_stabilisation (hadm n) (hmem n) (hadm m) (hmem m) hs ha
      hgen hst hlong hφ
    exact ⟨_, _, _, _, ψ, hconj n, hconj m, hψ, e⟩
  | destabilisation _ _ K ha hgen ε J' hst hlong =>
    obtain ⟨χ, hχ, hinv⟩ := hφ
    obtain ⟨ψ, hψ, e⟩ := exists_chainMove_destabilisation (hadm m) (hmem m) (hadm n) (hmem n) hs
      ha hgen hst hlong hχ hinv
    exact ⟨_, _, _, _, ψ, hconj n, hconj m, hψ, e⟩

end FloerAnalysis
