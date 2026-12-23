import Canon.AlgebraicTopology.Spectrum.LSpectrum.RigidUnits
import Canon.Lemmas.Topology.CompactlyGeneratedProd
import Canon.Lemmas.Topology.TopCatCoend

/-!
# Realizations of simplicial spaces

Among compactly generated spaces the realization of a simplicial space `B` is a quotient of
`⊔ₖ Bₖ × Δᵏ`, a disjoint union of compactly generated spaces because the simplices are compact.

## Main results

* `isQuotientMap_realizationMk`: `⊔ₖ Xₖ × Δᵏ → |X|` is a quotient map.
-/

universe u v w

open CategoryTheory Opposite Simplicial Topology CoordinateFree CoordinateFree.LSpace
  SimplicialObject Limits

noncomputable section

namespace AdditionalLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The realization of a simplicial space is a quotient of `⊔ₖ Xₖ × Δᵏ`. -/
theorem isQuotientMap_realizationMk (X : SimplicialObject TopCat.{w}) :
    IsQuotientMap fun p : Σ k : ℕ, X _⦋k⦌ × SimplexCategory.toTop.{w}.obj ⦋k⦌ =>
      realizationMk X p.1 p.2.1 p.2.2 := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s => ?_, fun p => ?_⟩
  · rw [isOpen_sigma_iff]
    have h := TopCat.isOpen_coend_iff
      ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X) s
    exact ⟨fun hs => h.2 fun j => hs j.len, fun hs k => h.1 hs ⦋k⦌⟩
  · obtain ⟨n, x, hx⟩ := TopCat.exists_coend_ι_eq
      ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X) p
    exact ⟨⟨n.len, x.1, x.2⟩, hx⟩

/-- The realization `|φ|` of a map of simplicial spaces sends `|x, t|` to `|φ x, t|`. -/
theorem geometricRealization_map_realizationMk {X Y : SimplicialObject TopCat.{w}} (φ : X ⟶ Y)
    (k : ℕ) (x : X _⦋k⦌) (t : SimplexCategory.toTop.{w}.obj ⦋k⦌) :
    (geometricRealization.map φ).hom (realizationMk X k x t) =
      realizationMk Y k ((φ.app (op ⦋k⦌)).hom x) t := by
  have h := coend.ι_map ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).map φ) ⦋k⦌
  exact ConcreteCategory.congr_hom h (x, t)

end AdditionalLemmas
