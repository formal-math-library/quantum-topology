/-
Lemmas only: composites of two changes of the lower circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.CornerComposites

/-!
# Composites of two changes of the lower circles

Let the products with two top generators in the first corners of the rectangles of four families of
circles be associative up to homotopy, and let the product of the two be a top generator.  Then the
composite of the triangle maps of two changes of the lower circles is that of the composite change.

## Main results

* `FurtherProofs.FloerNaturality.comp_lower_of_homotopic`: two changes of the lower circles.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (restrictCoeff convolve)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {i j l o : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o}
  {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o} {P R V : D.PathOn}

/-- **Composites of two changes of the lower circles** whose product is a top generator. -/
theorem comp_lower_of_homotopic {S₁ : Set (D.Generator l o)} {S₂ : Set (D.Generator j o)}
    {S₃ : Set (D.Generator i o)}
    (H₁ : IsProductSetting D m .minus f f (torsionGenerators D m i l) S₁ S₃)
    (H₂ : IsProductSetting D m .minus f f (torsionGenerators D m j l) S₁ S₂)
    (H₃ : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂ S₃)
    (hmem : ∀ z ∈ S₁, ∀ p, ∀ v ∈ S₃, ∀ y ∈ torsionGenerators D m j l,
      ∀ x ∈ torsionGenerators D m i j, Nonempty (D.TriClass y z p) → Nonempty (D.TriClass x p v) →
        p ∈ S₂)
    (he : ∀ {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
      {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
      {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2},
      IsRegularQuadruple Δ hij hjl hlo hil hjo hio J K₁ K₂ K₃ K₄ →
      IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t →
      IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) u →
      AreHomotopicCoefficients f (restrictCoeff (discs m (J l o)) S₁ S₁)
        (restrictCoeff (discs m (J i o)) S₃ S₃)
        (restrictCoeff (leftProduct m K₂ (levelMap (rightProduct m K₁ u) (Iic 0) t)) S₁ S₃)
        (restrictCoeff (convolve (leftProduct m K₃ u) (leftProduct m K₄ t)) S₁ S₃))
    (hunit : HasTopProduct Δ m hij hjl hil) (hR : Δ.IsRegularPath 3 l o hlo R)
    (hP : Δ.IsRegularPath 3 j o hjo P) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂ × f.levels →₀ ZMod 2)}
    {φ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    {φ'' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hjl R P φ) (hφ' : IsLowerMap Δ m f hij P V φ')
    (hφ'' : IsLowerMap Δ m f hil R V φ'') : AreHomotopicAt m R V (φ' ∘ₗ φ) φ'' := by
  have := (D.pair l o hlo).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  obtain ⟨Q₁, Q₂, Q₃, K₁, t, u, hQ₁, hQ₂, hQ₃, hK₁, ht, hu, htu⟩ := hunit
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo Q₁ Q₃ V Q₂ R P
  replace hK₁ : Δ.IsRegularFamily 3 J i j l K₁ := by
    rwa [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hjl,
      trianglePaths_snd _ _ _ hij, trianglePaths_top] at hK₁
  obtain ⟨K₂, hK₂⟩ := exists_regularFamily hQ₃ hR hV
  obtain ⟨K₃, hK₃⟩ := exists_regularFamily hQ₂ hR hP
  obtain ⟨K₄, hK₄⟩ := exists_regularFamily hQ₁ hP hV
  have e := he ⟨hQ₁, hQ₂, hR, hQ₃, hP, hV, hK₁, hK₂, hK₃, hK₄⟩ ht hu
  have hA := isLowerMap_leftProduct (S₂ := S₁) (S₃ := S₂) (f := f) hjl hlo hK₃ hu hQ₂
  have hB := isLowerMap_leftProduct (S₂ := S₂) (S₃ := S₃) (f := f) hij hjo hK₄ ht hQ₁
  have hC := isLowerMap_leftProduct (S₂ := S₁) (S₃ := S₃) (f := f) hil hlo hK₂ htu hQ₃
  have fA := hasFlavour_leftProduct hK₃ hu H₂
  have fB := hasFlavour_leftProduct hK₄ ht H₃
  have fC := hasFlavour_leftProduct hK₂ htu H₁
  have key : AreHomotopicAt m (J l o) (J i o)
      (levelMap (restrictCoeff (leftProduct m K₄ t) S₂ S₃) f.levels ∘ₗ
        levelMap (restrictCoeff (leftProduct m K₃ u) S₁ S₂) f.levels)
      (levelMap (restrictCoeff (leftProduct m K₂ (levelMap (rightProduct m K₁ u) (Iic 0) t)) S₁ S₃)
        f.levels) := by
    refine ⟨(hB.areHomotopicAt H₃ hP hV hB).1.comp (hA.areHomotopicAt H₂ hR hP hA).1,
      (hC.areHomotopicAt H₁ hR hV hC).1, ?_⟩
    rw [fA.levelMap_comp fB, convolve_restrictCoeff_of_mem fun z hz p v hv _ _ hn hn' => by
      obtain ⟨y, hy, ψ⟩ := exists_class_of_leftProduct_ne_zero
        (mem_torsionGenerators_of_isTopGenerator hu) hn
      obtain ⟨x, hx, ψ'⟩ := exists_class_of_leftProduct_ne_zero
        (mem_torsionGenerators_of_isTopGenerator ht) hn'
      exact hmem z hz p v hv y hy x hx ψ ψ']
    exact e.symm.exists_sub_eq fC (H₂.snd.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top
      H₁.one hR) (H₁.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H₁.one hV)
  exact ((hφ'.areHomotopicAt H₃ hP hV hB).comp (hφ.areHomotopicAt H₂ hR hP hA)).trans
    (key.trans (hC.areHomotopicAt H₁ hR hV hφ''))

end FurtherProofs.FloerNaturality
