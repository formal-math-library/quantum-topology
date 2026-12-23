/-
Stabilisation and destabilisation moves under conjugation.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.ContinuationModuli
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.Lemmas.HeegaardFloer.Conjugation.LongNeck
import Canon.Lemmas.HeegaardFloer.Conjugation.Stabilisation
import Canon.Lemmas.Supplements.Conjugation.PathComplexes
import Canon.Lemmas.Supplements.StripFamilies

/-!
# Conjugation carries stabilisation moves to stabilisation moves

The chain map of a stabilisation is `x ↦ x × {c}` followed by the strips of a regular family.
Both factors commute with `η`, the second for the conjugate family, and the conjugate of the
stretched stabilisation has a long neck again.  So `η` carries the chain maps of stabilisations,
and with them their homotopy inverses, to chain maps of moves of the same kinds.

## Main results

* `FloerAnalysis.IsStabilisationChainMap.exists_conjugate`: conjugate stabilisation maps.
* `FloerAnalysis.exists_chainMove_stabilisation`,
  `FloerAnalysis.exists_chainMove_destabilisation`: equivariance for the two moves.
-/

open Set
open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

namespace FloerVertex.IsConjugate

variable {n n' m m' : FloerVertex X f s} {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
  {k : m.diagram.Surface ≃ₜ m'.diagram.Surface} {φ φ₀ : n.Chains →ₗ[ZMod 2] m.Chains}
  {ψ : n'.Chains →ₗ[ZMod 2] m'.Chains}

/-- The map `η` after the `η` back is the identity. -/
theorem conjugationIso_comp_symm (hn : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s) :
    n.conjugationIso n' h ∘ₗ n'.conjugationIso n h.symm = LinearMap.id := by
  simpa using hn.symm.conjugationIso_comp hs hs

/-- The map `η` of a self-conjugate structure is inverse to the `η` back. -/
theorem isHomotopyInverse_conjugationIso (hn : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s) :
    n.IsHomotopyInverse n' (n.conjugationIso n' h) (n'.conjugationIso n h.symm) := by
  have h₁ := hn.isEquivariantChainMap_conjugationIso hs hs
  have h₂ := hn.symm.isEquivariantChainMap_conjugationIso hs hs
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [hn.conjugationIso_comp hs hs]
    exact IsEquivariantChainMap.id.homotopic
  · rw [hn.conjugationIso_comp_symm hs]
    exact IsEquivariantChainMap.id.homotopic

/-- A map of conjugate vertices that commutes with `η` and a map homotopic to `φ` is a chain map
and commutes with `η` and `φ` up to homotopy. -/
theorem homotopic_of_comp_eq (hn : n.IsConjugate n' h) (hm : m.IsConjugate m' k)
    (hs : SmoothEulerStructure.conj s = s)
    (key : ψ ∘ₗ n.conjugationIso n' h = m.conjugationIso m' k ∘ₗ φ₀)
    (hφ : n.AreHomotopic m φ φ₀) :
    n'.AreHomotopic m' ψ ψ ∧
      n.AreHomotopic m' (ψ ∘ₗ n.conjugationIso n' h) (m.conjugationIso m' k ∘ₗ φ) := by
  have ηm := hm.isEquivariantChainMap_conjugationIso hs hs
  refine ⟨?_, key ▸ (hφ.comp_left ηm).symm⟩
  have h₁ := (ηm.comp hφ.2.1).comp (hn.symm.isEquivariantChainMap_conjugationIso hs hs)
  rw [← key, LinearMap.comp_assoc, hn.conjugationIso_comp_symm hs, LinearMap.comp_id] at h₁
  exact h₁.homotopic

end FloerVertex.IsConjugate

variable {n n' : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
  {J' : n'.diagram.StructurePath}
  (hadm : (conjugateDiagram n.diagram).IsAdmissibleFor f s)
  (hP : conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
    GenericPaths (conjugateDiagram n.diagram))
  (hadm' : (conjugateDiagram n'.diagram).IsAdmissibleFor f s)
  (hP' : conjPath (isAntiBiholomorphic_conjugateHomeomorph n'.diagram) n'.path ∈
    GenericPaths (conjugateDiagram n'.diagram))

/-- **Conjugate stabilisation maps**: `η` carries a stabilisation map of complexes to one of the
conjugate datum and the conjugate stretched path. -/
theorem IsStabilisationChainMap.exists_conjugate (hs : SmoothEulerStructure.conj s = s)
    (hg : n'.diagram.genus = n.diagram.genus + 1) {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : IsStabilisationChainMap n n' K ε J' φ) :
    ∃ ψ, IsStabilisationChainMap (n.conjugate hadm hP) (n'.conjugate hadm' hP') K.conjugate ε
        (conjPath (isAntiBiholomorphic_conjugateHomeomorph n'.diagram) J') ψ ∧
      n.AreHomotopic (n'.conjugate hadm' hP')
        (ψ ∘ₗ n.conjugationIso (n.conjugate hadm hP) (conjugateHomeomorph n.diagram))
        (n'.conjugationIso (n'.conjugate hadm' hP') (conjugateHomeomorph n'.diagram) ∘ₗ φ) := by
  obtain ⟨hε, h, _, σ, hh, rfl, hσ, T, L, hL, hreg, hhom⟩ := hφ
  have hn := n.isConjugate_conjugate hadm hP
  have hm := n'.isConjugate_conjugate hadm' hP'
  have H := isConjugateCurves_conjugateDiagram n'.diagram
  have ht := isConjugateTriple_conjugateDiagram n'.diagram
  obtain ⟨U', -, -, hL'⟩ := ht.exists_isStripFamily_conjFamily
    (J₀' := conjPath (isAntiBiholomorphic_conjugateHomeomorph n'.diagram) J')
    (J₁' := conjPath (isAntiBiholomorphic_conjugateHomeomorph n'.diagram) n'.path)
    (fun _ _ => rfl) (fun _ _ => rfl) isOpen_univ (mem_univ _) hL
  have keyA := hm.levelMap_comp_conjugationIso hm hs hs hs hs
    (c := fun x y : n'.diagram.spinGenerators s => continuationCount (range ∘ n'.diagram.lower)
      (range ∘ n'.diagram.upper) n'.diagram.basepoint L x.1.1 y.1.1)
    (c' := fun x y : (n'.conjugate hadm' hP').diagram.spinGenerators s =>
      continuationCount (range ∘ (conjugateDiagram n'.diagram).lower)
        (range ∘ (conjugateDiagram n'.diagram).upper) (conjugateDiagram n'.diagram).basepoint
        (conjFamily H.anti L) x.1.1 y.1.1)
    fun x y x' y' hx hy i => by
      have ex := (carries_iff_eq (conjugateHomeomorph n'.diagram) x.1.1 x'.1.1).1 hx
      have ey := (carries_iff_eq (conjugateHomeomorph n'.diagram) y.1.1 y'.1.1).1 hy
      have e := continuationCount_symHomeomorph H n'.diagram.basepoint hL.1 hL'.1
        (intertwinesConjugateFamily_conjFamily H.anti L) x.1.1 y.1.1 i
      exact ((congrArg₂ (fun a b => continuationCount _ _ _ (conjFamily H.anti L) a b i)
        ex ey).symm).trans e
  have keyB := hn.levelMap_comp_conjugationIso hm hs hs hs hs
    (c := pointCoefficient fun (x : n.diagram.spinGenerators s)
      (y : n'.diagram.spinGenerators s) => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1)
    (c' := pointCoefficient fun (x' : (n.conjugate hadm hP).diagram.spinGenerators s)
      (y' : (n'.conjugate hadm' hP').diagram.spinGenerators s) =>
        K.conjugate.AppendsCrossing ⟨ε, hε⟩
          (conjugateSurfaceMap h (toConj (K.ConnectedSum ⟨ε, hε⟩))
            (conjugateHomeomorph n'.diagram)) x'.1.1 y'.1.1)
    fun x y x' y' hx hy i => by
      classical
      exact if_congr (and_congr_right' (StabilisationDatum.appendsCrossing_conjugate_iff hx hy))
        rfl rfl
  obtain ⟨hchain, hcomm⟩ := hn.homotopic_of_comp_eq hm hs
    ((LinearMap.comp_assoc _ _ _).trans ((congrArg (_ ∘ₗ ·) keyB).trans
      ((LinearMap.comp_assoc _ _ _).symm.trans
        ((congrArg (· ∘ₗ _) keyA).trans (LinearMap.comp_assoc _ _ _))))) hhom
  obtain ⟨σ', hσ'⟩ := Supplements.exists_inducesOnHomology_conjugate hs hs hn hm
    (Supplements.isAlmostComplexPath_of_isStripFamily hL)
    (Supplements.isAlmostComplexPath_of_isStripFamily hL') (intertwinesPaths_conjPath _ J')
    keyB hσ
  exact ⟨_, ⟨hε, _, _, σ', hh.conjugate hg hm.1 (intertwinesPaths_conjPath _ J'), rfl, hσ', T,
    conjFamily H.anti L,
    ⟨hL'.1, fun r hr t => ⟨⟨(hL'.2 r hr t).1.1, mem_univ _⟩, (hL'.2 r hr t).2⟩⟩,
    H.isRegularStripFamily_conjFamily hL.1 hreg, hchain⟩, hcomm⟩

/-- **Conjugation carries stabilisation moves to stabilisation moves.** -/
theorem exists_chainMove_stabilisation (hs : SmoothEulerStructure.conj s = s)
    (hadmm : n.diagram.IsAdmissibleFor Flavour.minus s) (hgen : K.IsGeneralPosition s)
    (stretched : IsStretchedStabilisation K ε n'.diagram J') (long : IsLongNeck K ε s J')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsStabilisationChainMap n n' K ε J' φ) :
    ∃ ψ, IsChainMoveComposite (n.conjugate hadm hP) (n'.conjugate hadm' hP') ψ ∧
      n.AreHomotopic (n'.conjugate hadm' hP')
        (ψ ∘ₗ n.conjugationIso (n.conjugate hadm hP) (conjugateHomeomorph n.diagram))
        (n'.conjugationIso (n'.conjugate hadm' hP') (conjugateHomeomorph n'.diagram) ∘ₗ φ) := by
  obtain ⟨hg, hε, h, hh⟩ := stretched
  obtain ⟨ψ, hψ, e⟩ := hφ.exists_conjugate hadm hP hadm' hP' hs hg
  have long' := long.conjugate n.mem_generic.1.1
  rw [hs] at long'
  exact ⟨ψ, .move (.stabilisation (n.conjugate hadm hP) (n'.conjugate hadm' hP') K.conjugate
    ((congrArg _ hs).mp (isAdmissibleFor_conjugateDiagram n.diagram hadmm))
    (hgen.conjugate hs hs) ε
    (conjPath (isAntiBiholomorphic_conjugateHomeomorph n'.diagram) J')
    ⟨hg, hε, _, hh.conjugate hg (isConjugateDiagram_conjugateDiagram n'.diagram)
      (intertwinesPaths_conjPath (isAntiBiholomorphic_conjugateHomeomorph n'.diagram) J')⟩
    long') ψ hψ, e⟩

/-- **Conjugation carries destabilisation moves to destabilisation moves.** -/
theorem exists_chainMove_destabilisation (hs : SmoothEulerStructure.conj s = s)
    (hadmm : n.diagram.IsAdmissibleFor Flavour.minus s) (hgen : K.IsGeneralPosition s)
    (stretched : IsStretchedStabilisation K ε n'.diagram J') (long : IsLongNeck K ε s J')
    {χ : n.Chains →ₗ[ZMod 2] n'.Chains} (hχ : IsStabilisationChainMap n n' K ε J' χ)
    {φ : n'.Chains →ₗ[ZMod 2] n.Chains} (hφ : n.IsHomotopyInverse n' χ φ) :
    ∃ ψ, IsChainMoveComposite (n'.conjugate hadm' hP') (n.conjugate hadm hP) ψ ∧
      n'.AreHomotopic (n.conjugate hadm hP)
        (ψ ∘ₗ n'.conjugationIso (n'.conjugate hadm' hP') (conjugateHomeomorph n'.diagram))
        (n.conjugationIso (n.conjugate hadm hP) (conjugateHomeomorph n.diagram) ∘ₗ φ) := by
  obtain ⟨hg, hε, h, hh⟩ := stretched
  obtain ⟨χ', hχ', e⟩ := hχ.exists_conjugate hadm hP hadm' hP' hs hg
  have long' := long.conjugate n.mem_generic.1.1
  rw [hs] at long'
  have hn := n.isConjugate_conjugate hadm hP
  have hm := n'.isConjugate_conjugate hadm' hP'
  have ηn := hn.isHomotopyInverse_conjugationIso hs
  have ηm := hm.isHomotopyInverse_conjugationIso hs
  let ψ := (n.conjugationIso (n.conjugate hadm hP) (conjugateHomeomorph n.diagram) ∘ₗ φ) ∘ₗ
    (n'.conjugate hadm' hP').conjugationIso n' (conjugateHomeomorph n'.diagram).symm
  have hinv := (ηn.symm.comp hφ).comp ηm
  have hnear : (n.conjugate hadm hP).AreHomotopic (n'.conjugate hadm' hP') χ'
      (n'.conjugationIso (n'.conjugate hadm' hP') (conjugateHomeomorph n'.diagram) ∘ₗ
        (χ ∘ₗ (n.conjugate hadm hP).conjugationIso n (conjugateHomeomorph n.diagram).symm)) :=
    (congrArg₂ (fun a b => (n.conjugate hadm hP).AreHomotopic (n'.conjugate hadm' hP') a b)
      ((LinearMap.comp_assoc _ _ _).trans
        ((congrArg (χ' ∘ₗ ·) (hn.conjugationIso_comp_symm hs)).trans (LinearMap.comp_id _)))
      (LinearMap.comp_assoc _ _ _)).mp (e.comp_right ηn.2.1)
  refine ⟨ψ, .move (.destabilisation (n.conjugate hadm hP) (n'.conjugate hadm' hP') K.conjugate
    ((congrArg _ hs).mp (isAdmissibleFor_conjugateDiagram n.diagram hadmm))
    (hgen.conjugate hs hs) ε
    (conjPath (isAntiBiholomorphic_conjugateHomeomorph n'.diagram) J')
    ⟨hg, hε, _, hh.conjugate hg (isConjugateDiagram_conjugateDiagram n'.diagram)
      (intertwinesPaths_conjPath (isAntiBiholomorphic_conjugateHomeomorph n'.diagram) J')⟩
    long') ψ
    ⟨χ', hχ', hnear.1, hinv.2.1, (hnear.comp_left hinv.2.1).trans hinv.2.2.1,
      (hnear.comp_right hinv.2.1).trans hinv.2.2.2⟩, ?_⟩
  exact (congrArg (fun a => n'.AreHomotopic (n.conjugate hadm hP) a _)
    ((LinearMap.comp_assoc _ _ _).trans
      ((congrArg (_ ∘ₗ ·) (hm.conjugationIso_comp hs hs)).trans (LinearMap.comp_id _)))).mpr
    ((hn.isEquivariantChainMap_conjugationIso hs hs).comp hφ.2.1).homotopic

end FloerAnalysis

end
