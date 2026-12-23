/-
Equal counts of discs make the stabilisation map an isomorphism.
-/
import Canon.Lemmas.FloerTheory.Naturality.InducedBijection
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.HeegaardFloer.Conjugation.Relabel

/-!
# The stabilisation map

The map `x ↦ x × {c}` does not depend on the placement of the connected sum, so there is at most
one stabilisation map.  If it carries the coefficients of the differential to those of the stretched
stabilisation, then it is an isomorphism of complexes that commutes with `U`, and the stabilisation
map is an isomorphism of Floer groups.  That it keeps the `Spin^c` class is a hypothesis.

## Main results

* `FloerTheory.NaturalityStabilisation.isStabilisationMap_unique`: there is at most one map.
* `FloerTheory.NaturalityStabilisation.exists_isStabilisationMap`: an isomorphism.
-/

open Set Function
open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NaturalityStabilisation

/-- A bijection of generators that keeps the coefficients of the differentials induces an
isomorphism of homology modules. -/
theorem exists_bijective_inducesOnHomology_equiv {R G G' : Type*} [CommRing R] (e : G ≃ G')
    {cG : G → G → ℤ → R} {cG' : G' → G' → ℤ → R} (hc : ∀ x y k, cG' (e x) (e y) k = cG x y k)
    (L : Set ℤ) :
    ∃ m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L,
      InducesOnHomology (Finsupp.lmapDomain R R (Prod.map e id : G × L → G' × L)) m ∧
        Bijective m := by
  have hU : Finsupp.lmapDomain R R (Prod.map e id : G × L → G' × L) ∘ₗ lowerLevel R G L =
      lowerLevel R G' L ∘ₗ Finsupp.lmapDomain R R (Prod.map e id : G × L → G' × L) := by
    refine Finsupp.lhom_ext fun p r => ?_
    simp only [LinearMap.comp_apply, lowerLevel, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.linearCombination_single, map_smul, Prod.map_snd, id_eq,
      Prod.map_fst]
    split_ifs with hl <;> simp
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (levelMap_comp_lmapDomain e e hc L).symm hU
  refine ⟨m, hm, FloerTheory.InducesOnHomology.bijective_of_bijective hm ?_⟩
  convert (Finsupp.domLCongr (R := R) (M := R) (e.prodCongr (Equiv.refl L))).bijective using 1
  funext v
  simp [Finsupp.equivMapDomain_eq_mapDomain]

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {K : StabilisationDatum D J}

/-- **There is at most one stabilisation map.** -/
theorem isStabilisationMap_unique {ε : ℝ}
    {σ σ' : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)}
    (hσ : IsStabilisationMap K ε f s D' J' σ) (hσ' : IsStabilisationMap K ε f s D' J' σ') :
    σ = σ' := by
  obtain ⟨-, hε, h, hh, hσ⟩ := hσ
  obtain ⟨-, hε', h', hh', hσ'⟩ := hσ'
  have e : (fun (x : D.spinGenerators s) (y : D'.spinGenerators s) =>
      K.AppendsCrossing ⟨ε, hε'⟩ h' x.1.1 y.1.1) = fun x y =>
        K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1 :=
    funext₂ fun x y => propext (appendsCrossing_iff hh' hh x.1 y.1.1)
  rw [e] at hσ'
  exact hσ.unique hσ'

/-- **Equal coefficients make the stabilisation map an isomorphism.** -/
theorem exists_isStabilisationMap {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
    (hg : D'.genus = D.genus + 1) (hh : K.IsPlacedBy ε D' J' h)
    (hclass : ∀ (x : D.Generator) (x' : D'.Generator), K.AppendsCrossing ε h x.1 x'.1 →
      (x ∈ D.spinGenerators s ↔ x' ∈ D'.spinGenerators s))
    (hcount : ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s, ∀ x' y' : D'.Generator,
      K.AppendsCrossing ε h x.1 x'.1 → K.AppendsCrossing ε h y.1 y'.1 → ∀ k,
        levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
            x'.1 y'.1 k =
          levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
            x.1 y.1 k) :
    ∃ σ : D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
        D'.homology J' f (D'.spinGenerators s),
      IsStabilisationMap K ε f s D' J' σ.toLinearMap := by
  obtain ⟨e₀, he₀⟩ := exists_generatorEquiv hh
  set e : D.spinGenerators s ≃ D'.spinGenerators s :=
    e₀.subtypeEquiv fun x => hclass x (e₀ x) ((he₀ x _).2 rfl)
  have he : ∀ (x : D.spinGenerators s) (y : D'.spinGenerators s),
      K.AppendsCrossing ε h x.1.1 y.1.1 ↔ y = e x := fun x y =>
    (he₀ x.1 y.1).trans ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
  obtain ⟨σ, hσ, hσb⟩ := exists_bijective_inducesOnHomology_equiv e
    (cG := fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J x.1.1 y.1.1)
    (cG' := fun x y : D'.spinGenerators s => levelCount SymmetricProductSpace.mk
      (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' x.1.1 y.1.1)
    (fun x y k => hcount x.1 x.2 y.1 y.2 _ _ ((he x _).2 rfl) ((he y _).2 rfl) k) f.levels
  refine ⟨.ofBijective σ hσb, hg, ε.2, h, hh, ?_⟩
  exact (congrArg (InducesOnHomology · σ) (levelMap_pointCoefficient_equiv e he f.levels)).mpr hσ

end FloerTheory.NaturalityStabilisation

end
