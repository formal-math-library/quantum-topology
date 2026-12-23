/-
Maps given by coefficients and the relabelling of generators by conjugation.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.Lemmas.HeegaardFloer.Conjugation.Vertices

/-!
# Maps given by coefficients on conjugate vertices

The maps of complexes of elementary moves are given by coefficients, one for every pair of
generators and level difference.  If the coefficients between the conjugates of two vertices are
those between the corresponding generators of the vertices, then the map that they give is a
chain map whenever the first one is, and it commutes with the two maps `η`.

## Main results

* `FloerAnalysis.levelMap_comp_lmapDomain`: coefficient maps under bijections of generators.
* `FloerAnalysis.FloerVertex.IsConjugate.homotopic_levelMap`: coefficient maps on conjugate
  vertices commute with `η`.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- A map given by coefficients is carried to the map given by relabelled coefficients by the
relabellings of the generators. -/
theorem levelMap_comp_lmapDomain {R G₀ G₁ H₀ H₁ : Type*} [CommRing R] (e : G₀ ≃ G₁)
    (e' : H₀ ≃ H₁) {c : G₀ → H₀ → ℤ → R} {c' : G₁ → H₁ → ℤ → R}
    (hc : ∀ x y i, c' (e x) (e' y) i = c x y i) (L : Set ℤ) :
    levelMap c' L ∘ₗ Finsupp.lmapDomain R R (Prod.map e id : G₀ × L → G₁ × L) =
      Finsupp.lmapDomain R R (Prod.map e' id : H₀ × L → H₁ × L) ∘ₗ levelMap c L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, levelMap,
    Finsupp.linearCombination_single, Finsupp.mapDomain_smul]
  refine congrArg (r • ·) (Eq.symm ?_)
  refine ((Finsupp.domLCongr_apply (e'.prodCongr (Equiv.refl L)) _).trans
    (Finsupp.equivMapDomain_eq_mapDomain _ _)).symm.trans
    ((ComplexTransport.domLCongr_finsum_single (e'.prodCongr (Equiv.refl L)) _).trans
      (finsum_congr fun q => congrArg (Finsupp.single q) ?_))
  obtain ⟨z, j⟩ := q
  obtain ⟨y, rfl⟩ := e'.surjective z
  simp [hc]

namespace FloerVertex.IsConjugate

variable {X X' : BasedThreeManifold} {f : Flavour}
  {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {t t' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}
   {n : FloerVertex X f s} {n' : FloerVertex X f s'}
  {m : FloerVertex X' f t} {m' : FloerVertex X' f t'}
  {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} {k : m.diagram.Surface ≃ₜ m'.diagram.Surface}

/-- Relabelled coefficients give a map that commutes with `η`. -/
theorem levelMap_comp_conjugationIso (hn : n.IsConjugate n' h) (hm : m.IsConjugate m' k)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s)
    (ht : SmoothEulerStructure.conj t = t') (ht' : SmoothEulerStructure.conj t' = t)
    {c : n.diagram.spinGenerators s → m.diagram.spinGenerators t → ℤ → ZMod 2}
    {c' : n'.diagram.spinGenerators s' → m'.diagram.spinGenerators t' → ℤ → ZMod 2}
    (hc : ∀ x y x' y', Carries h x.1.1 x'.1.1 → Carries k y.1.1 y'.1.1 →
      ∀ i, c' x' y' i = c x y i) :
    (levelMap c' f.levels : n'.Chains →ₗ[ZMod 2] m'.Chains) ∘ₗ n.conjugationIso n' h =
      m.conjugationIso m' k ∘ₗ (levelMap c f.levels : n.Chains →ₗ[ZMod 2] m.Chains) := by
  obtain ⟨e, he, hen⟩ := hn.exists_equiv hs hs'
  obtain ⟨e', he', hem⟩ := hm.exists_equiv ht ht'
  rw [hen, hem]
  exact levelMap_comp_lmapDomain e e'
    (fun x y i => hc x y _ _ ((he x _).2 rfl) ((he' y _).2 rfl) i) f.levels

/-- **Coefficient maps on conjugate vertices.**  When the coefficients `c'` between the conjugate
vertices are the coefficients `c` at corresponding generators, a map homotopic to that of `c` gives,
through `η`, a chain map given by `c'`. -/
theorem homotopic_levelMap (hn : n.IsConjugate n' h) (hm : m.IsConjugate m' k)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s)
    (ht : SmoothEulerStructure.conj t = t') (ht' : SmoothEulerStructure.conj t' = t)
    {c : n.diagram.spinGenerators s → m.diagram.spinGenerators t → ℤ → ZMod 2}
    {c' : n'.diagram.spinGenerators s' → m'.diagram.spinGenerators t' → ℤ → ZMod 2}
    (hc : ∀ x y x' y', Carries h x.1.1 x'.1.1 → Carries k y.1.1 y'.1.1 →
      ∀ i, c' x' y' i = c x y i)
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} (hφ : n.AreHomotopic m φ (levelMap c f.levels)) :
    n'.AreHomotopic m' (levelMap c' f.levels) (levelMap c' f.levels) ∧
      n.AreHomotopic m' (levelMap c' f.levels ∘ₗ n.conjugationIso n' h)
        (m.conjugationIso m' k ∘ₗ φ) := by
  have key := hn.levelMap_comp_conjugationIso hm hs hs' ht ht' hc
  have ηm := hm.isEquivariantChainMap_conjugationIso ht ht'
  have hinv : n.conjugationIso n' h ∘ₗ n'.conjugationIso n h.symm = LinearMap.id := by
    simpa using hn.symm.conjugationIso_comp hs' hs
  have h1 := hφ.comp_left ηm
  refine ⟨?_, key ▸ h1.symm⟩
  have h2 := (ηm.comp hφ.2.1).comp (hn.symm.isEquivariantChainMap_conjugationIso hs' hs)
  have h3 := (congrArg (fun l => l ∘ₗ n'.conjugationIso n h.symm) key).symm.trans
    ((LinearMap.comp_assoc _ _ _).trans ((congrArg _ hinv).trans (LinearMap.comp_id _)))
  exact (h3 ▸ h2).homotopic

end FloerVertex.IsConjugate

end FloerAnalysis
