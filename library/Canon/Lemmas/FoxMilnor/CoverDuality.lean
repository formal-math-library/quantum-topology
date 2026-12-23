/-
Milnor duality for the infinite cyclic coverings of the Fox–Milnor theorem.
-/
import Canon.Lemmas.CyclicCover.SphereDuality
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# Milnor duality for the coverings of the Fox–Milnor theorem

The proof of the Fox–Milnor theorem uses Milnor duality
(`CyclicCovering.exists_finite_and_associated_charpoly_compl_range_sphere`,
`CyclicCovering.subsingleton_homology_rat_compl_range_sphere`) for two infinite cyclic coverings:
that of the complement of a locally flat `2`-sphere in the `4`-sphere, the double of a slice
disc, and that of the complement of the knot in the `3`-sphere.  With `t` the deck
transformation `y ↦ 1 +ᵥ y`:

* `FoxMilnor.exists_finite_and_associated_charpoly_sphere_four`: for a locally flat `2`-sphere in
  the `4`-sphere the characteristic polynomial of `t` on `H_2(E; ℚ)` is that of `t` on
  `H_1(E; ℚ)` with the variable inverted, up to a unit of `ℚ[T;T⁻¹]`;
* `FoxMilnor.exists_finite_and_associated_charpoly_knot`: for a locally flat knot in the
  `3`-sphere the characteristic polynomial of `t` on `H_1(E; ℚ)` is its own inverse in this
  sense;
* `FoxMilnor.subsingleton_homology_two_knot`: for a locally flat knot in the `3`-sphere,
  `H_2(E; ℚ)` vanishes.
-/

open CategoryTheory AlgebraicTopology Polynomial LaurentPolynomial Metric

namespace FoxMilnor

/-- **Milnor duality for a locally flat `2`-sphere in the `4`-sphere.**  Let `Z` be a closed
subset of the `4`-sphere with a flat chart at each of its points, the image of an embedding of
the `2`-sphere, and `p : E → Zᶜ` a quotient covering map for an action of the integers on a path
connected space `E`.  Then the first and the second rational homology of `E` are finite
dimensional, and the characteristic polynomial of the deck transformation `y ↦ 1 +ᵥ y` on the
second homology is that on the first homology with the variable inverted, up to a unit of
`ℚ[T;T⁻¹]`. -/
theorem exists_finite_and_associated_charpoly_sphere_four
    {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
    (hflat : ∀ x ∈ Z, TopManifold.HasFlatChartAt 4 2 Z x)
    (hσ : ∃ σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      Topology.IsEmbedding σ ∧ Set.range σ = Z)
    {E : Type} [TopologicalSpace E] [AddAction ℤ E] {p : E → ↥Zᶜ}
    (hp : IsAddQuotientCoveringMap p ℤ) [PathConnectedSpace E] :
    ∃ (_ : Module.Finite ℚ (((singularHomologyFunctor (ModuleCat ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of E)))
      (_ : Module.Finite ℚ (((singularHomologyFunctor (ModuleCat ℚ) 2).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of E))),
      Associated
        (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat ℚ) 2).obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom))
        (invert (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom))) := by
  obtain ⟨σ, hσe, rfl⟩ := hσ
  exact CyclicCovering.exists_finite_and_associated_charpoly_compl_range_sphere (k := 2)
    (γ := ⟨σ, hσe.continuous⟩) hσe.injective hflat hp le_rfl (by norm_num) rfl

/-- **Milnor duality for a locally flat knot in the `3`-sphere.**  Let `q : EY → S³ ∖ K` be a
quotient covering map for an action of the integers on a path connected space `EY`, over the
complement of a locally flat knot `K` in the `3`-sphere.  Then the first rational homology of
`EY` is finite dimensional, and the characteristic polynomial of the deck transformation
`y ↦ 1 +ᵥ y` on it is the same polynomial with the variable inverted, up to a unit of
`ℚ[T;T⁻¹]`. -/
theorem exists_finite_and_associated_charpoly_knot
    {K : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hK : TopManifold.IsLocallyFlatKnot K)
    {EY : Type} [TopologicalSpace EY] [AddAction ℤ EY] {q : EY → ↥(Set.range K)ᶜ}
    (hq : IsAddQuotientCoveringMap q ℤ) [PathConnectedSpace EY] :
    ∃ _ : Module.Finite ℚ (((singularHomologyFunctor (ModuleCat ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of EY)),
      Associated
        (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom ⟨fun y : EY => (1 : ℤ) +ᵥ y, hq.continuous_const_vadd 1⟩)).hom))
        (invert (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom ⟨fun y : EY => (1 : ℤ) +ᵥ y, hq.continuous_const_vadd 1⟩)).hom))) := by
  obtain ⟨hfin, _, h⟩ := CyclicCovering.exists_finite_and_associated_charpoly_compl_range_sphere
    (k := 1) (γ := ⟨K, hK.1.continuous⟩) hK.injective
    (fun _ hx => hK.isKnotImage_range.hasFlatChartAt hx) hq (q := 1) (q' := 1) le_rfl le_rfl rfl
  exact ⟨hfin, h⟩

/-- **The second rational homology of the infinite cyclic covering of a knot complement
vanishes.**  Let `q : EY → S³ ∖ K` be a quotient covering map for an action of the integers on a
path connected space `EY`, over the complement of a locally flat knot `K` in the `3`-sphere.
Then the second rational homology of `EY` vanishes. -/
theorem subsingleton_homology_two_knot
    {K : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hK : TopManifold.IsLocallyFlatKnot K)
    {EY : Type} [TopologicalSpace EY] [AddAction ℤ EY] {q : EY → ↥(Set.range K)ᶜ}
    (hq : IsAddQuotientCoveringMap q ℤ) [PathConnectedSpace EY] :
    Subsingleton (((singularHomologyFunctor (ModuleCat ℚ) 2).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of EY)) :=
  CyclicCovering.subsingleton_homology_rat_compl_range_sphere (k := 1)
    (γ := ⟨K, hK.1.continuous⟩) hK.injective
    (fun _ hx => hK.isKnotImage_range.hasFlatChartAt hx) hq

end FoxMilnor
