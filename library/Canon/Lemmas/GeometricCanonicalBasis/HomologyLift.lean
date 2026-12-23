import Canon.Lemmas.GeometricCanonicalBasis.Line.SingleTarget

/-!
# Morphisms of complexes with a given effect on cohomology

If `K` has cohomology in degrees at most `n` and `L` has cohomology in degrees at least `n`, then
every morphism between their cohomology objects in degree `n` comes from a morphism `K ⟶ L`.
-/

open CategoryTheory DerivedCategory Plus.TStructure

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A morphism from the cohomology in the highest degree of `K` to that in the lowest degree of `L`
comes from a morphism of complexes. -/
theorem exists_homologyMap_eq_of_isGE {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {K L : Plus C} (n : ℤ) [K.IsLE n] [L.IsGE n]
    (φ : (Plus.homologyFunctor C n).obj K ⟶ (Plus.homologyFunctor C n).obj L) :
    ∃ f : K ⟶ L, (Plus.homologyFunctor C n).map f = φ := by
  have : ((t.truncLT (n + 1)).obj L).IsLE n := t.isLE_truncLT_obj L (n + 1) n (by lia)
  let H := Plus.homologyFunctor C n
  let ι := (t.truncLTι (n + 1)).app L
  have hι : IsIso (H.map ι) := isIso_homologyMap_truncLTι L (by lia)
  obtain ⟨f, hf⟩ := exists_homologyMap_eq n (φ ≫ inv (H.map ι))
  exact ⟨f ≫ ι, (H.map_comp f ι).trans ((congrArg (· ≫ _) hf).trans (by simp))⟩

end ComparisonTheorems.GeometricCanonicalBasis
