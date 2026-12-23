/-
The chain map of a stabilisation is an isomorphism of complexes followed by a continuation map.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.KeepsClass

/-!
# The form of the chain map of a stabilisation

A placement of the connected sum of a stabilisation matches the generators `x` of the old diagram
with the generators `x × {c}` of the new one.  A chain map of the stabilisation is, up to homotopy,
the isomorphism of complexes `[x, i] ↦ [x × {c}, i]`, followed by the map of a regular family.

## Main results

* `FurtherProofs.FloerNaturality.isStabilisationChainMap_iff`: the chain maps of a stabilisation.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.NaturalityStabilisation
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}
  {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {J' : n'.diagram.StructurePath}

/-- **The chain maps of a stabilisation** are the maps of complexes that are homotopic to an
isomorphism of complexes `[x, i] ↦ [x × {c}, i]`, to the complex of the stretched path, followed by
the map of complexes of a regular family from this path to that of the new vertex. -/
theorem isStabilisationChainMap_iff {φ : n.Chains →ₗ[ZMod 2] n'.Chains} :
    IsStabilisationChainMap n n' K ε J' φ ↔
      ∃ (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ n'.diagram.Surface)
        (e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s)
        (ψ : n.Chains ≃ₗ[ZMod 2] n'.Chains),
        K.IsPlacedBy ⟨ε, hε⟩ n'.diagram J' h ∧
        (∀ x, K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 (e x).1.1) ∧
        (∀ x i, ψ (Finsupp.single (x, i) 1) = Finsupp.single (e x, i) 1) ∧
        IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU
          (levelDifferential (fun x y : n'.diagram.spinGenerators s =>
            levelCount SymmetricProductSpace.mk (range ∘ n'.diagram.lower)
              (range ∘ n'.diagram.upper) n'.diagram.basepoint J' x.1.1 y.1.1) f.levels)
          ψ.toLinearMap ∧
        ∃ (T : ℝ) (L : StripFamily 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)
            n'.diagram.SymProduct),
          IsStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) n'.diagram.marked
            n'.diagram.nearDiagonal n'.diagram.metric univ J' n'.path T L ∧
          IsRegularStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) L ∧
          n.AreHomotopic n' φ (continuationChainMap n'.diagram f s L ∘ₗ ψ.toLinearMap) := by
  -- the linear map of a bijection of generators is an isomorphism
  have hmap : ∀ (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ n'.diagram.Surface)
      (e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s),
      (∀ x y, K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1 ↔ y = e x) →
        levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
          (y : n'.diagram.spinGenerators s) => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) f.levels =
          (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
            (e.prodCongr (Equiv.refl f.levels))).toLinearMap := fun hε h e he => by
    rw [levelMap_pointCoefficient_equiv e he]
    refine LinearMap.ext fun v => ?_
    simp [Finsupp.equivMapDomain_eq_mapDomain, Equiv.prodCongr]
  constructor
  · rintro ⟨hε, h, ψ, σ, hp, rfl, hσ, T, L, hL, hreg, hhom⟩
    obtain ⟨e₀, he₀⟩ := exists_generatorEquiv hp
    let e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s :=
      e₀.subtypeEquiv fun x =>
        CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s ((he₀ x _).2 rfl)
    have he : ∀ x y, K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1 ↔ y = e x := fun x y =>
      (he₀ x.1 y.1).trans ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
    have key := hmap hε h e he
    exact ⟨hε, h, e, _, hp, fun x => (he x _).2 rfl, fun x i => Finsupp.domLCongr_single _ _ _,
      (congrArg (IsEquivariantChainMap _ _ _ _) key).mp ⟨hσ.2.1, hσ.1⟩, T, L, hL, hreg,
      (congrArg (fun ψ => n.AreHomotopic n' φ (continuationChainMap n'.diagram f s L ∘ₗ ψ)) key).mp
        hhom⟩
  · rintro ⟨hε, h, e, ψ, hp, happ, hψ, hch, T, L, hL, hreg, hhom⟩
    obtain ⟨e₀, he₀⟩ := exists_generatorEquiv hp
    have key := hmap hε h e fun x y => (he₀ x.1 y.1).trans <| by
      rw [← (he₀ x.1 _).1 (happ x)]
      exact Subtype.ext_iff.symm
    have hψ' : levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
        (y : n'.diagram.spinGenerators s) => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) f.levels =
          ψ.toLinearMap := by
      refine key.trans (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_)
      exact (Finsupp.domLCongr_single (R := ZMod 2) (e.prodCongr (Equiv.refl f.levels)) p
        (1 : ZMod 2)).trans (hψ p.1 p.2).symm
    obtain ⟨σ, hσ⟩ := exists_inducesOnHomology hch.2 hch.1
    exact ⟨hε, h, _, σ, hp, rfl, (congrArg (InducesOnHomology · σ) hψ').mpr hσ, T, L, hL, hreg,
      (congrArg (fun ψ => n.AreHomotopic n' φ (continuationChainMap n'.diagram f s L ∘ₗ ψ)) hψ').mpr
        hhom⟩

end FurtherProofs.FloerNaturality

end
