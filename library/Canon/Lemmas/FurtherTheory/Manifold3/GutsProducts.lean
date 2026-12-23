/-
Leaving product regions out of the guts does not change their negative Euler characteristic.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.TopManifold.FinProd
import Canon.Manifold3.CharacteristicSubmanifold

/-!
# Product regions and the negative Euler characteristic

The negative Euler characteristic of a set adds up over its components, so it does not change on
leaving out components of Euler characteristic zero, such as the product regions between adjoining
pieces of a characteristic submanifold.

## Main results

* `FurtherTheory.negEulerCharacteristic_setOf_component`: components of Euler characteristic zero
  can be left out.
* `FurtherTheory.eulerCharacteristic_of_isProductRegion`: product regions have Euler characteristic
  zero.
-/

open Set Topology AlgebraicTopology TopManifold Manifold3

universe u

namespace FurtherTheory

/-- A component of a set, seen in the set, has the Euler characteristic that it has in the space. -/
theorem eulerCharacteristic_connectedComponents {X : Type u} [TopologicalSpace X] {G : Set X}
    (x : ↥G) : eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}) =
      eulerCharacteristic ↥(connectedComponentIn G x) := by
  refine eulerCharacteristic_eq_of_homeomorph
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr ?_))
  rw [connectedComponents_preimage_singleton, connectedComponentIn_eq_image x.2]

/-- **Components of Euler characteristic zero can be left out** of a set without a change of its
negative Euler characteristic. -/
theorem negEulerCharacteristic_setOf_component {X : Type u} [TopologicalSpace X] {G : Set X}
    {Q : Set X → Prop} (hQ : ∀ K, Q K → eulerCharacteristic ↥K = 0) :
    negEulerCharacteristic ↥{x ∈ G | ¬ Q (connectedComponentIn G x)} =
      negEulerCharacteristic ↥G := by
  set G' := {x ∈ G | ¬ Q (connectedComponentIn G x)} with hG'
  have hsub : G' ⊆ G := fun x hx => hx.1
  -- a component of the smaller set is one of the larger
  have hcomp : ∀ x ∈ G', connectedComponentIn G' x = connectedComponentIn G x := fun x hx =>
    Subset.antisymm (connectedComponentIn_mono x hsub)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx.1) fun y hy =>
          ⟨connectedComponentIn_subset G x hy, connectedComponentIn_eq hy ▸ hx.2⟩)
  let φ : ConnectedComponents ↥G' → ConnectedComponents ↥G :=
    (continuous_inclusion hsub).connectedComponentsMap
  have hφ : ∀ x : ↥G', φ (ConnectedComponents.mk x) = ConnectedComponents.mk (inclusion hsub x) :=
    fun _ => rfl
  have hinj : Function.Injective φ := by
    intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    have h : connectedComponentIn G (x : X) = connectedComponentIn G (y : X) := by
      rw [connectedComponentIn_eq_image (hsub x.2), connectedComponentIn_eq_image (hsub y.2)]
      exact congrArg (Subtype.val '' ·) (ConnectedComponents.coe_eq_coe.1 hab)
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have hy : (x : X) ∈ connectedComponentIn G' (y : X) := by
      rw [hcomp y y.2, ← h]
      exact mem_connectedComponentIn (hsub x.2)
    rw [connectedComponentIn_eq_image y.2] at hy
    obtain ⟨z, hz, hzx⟩ := hy
    exact Subtype.ext hzx ▸ hz
  let f : ConnectedComponents ↥G → ℕ := fun c =>
    (-eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c})).toNat
  have hsupp : Function.support f ⊆ range φ := by
    intro c hc
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨ConnectedComponents.mk ⟨x, x.2, fun hx => hc ?_⟩, rfl⟩
    simp only [f]
    rw [eulerCharacteristic_connectedComponents, hQ _ hx]
    rfl
  have hf : negEulerCharacteristic ↥G' = ∑ᶠ c, f (φ c) := finsum_congr fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [f]
    rw [hφ, eulerCharacteristic_connectedComponents, eulerCharacteristic_connectedComponents,
      hcomp x x.2]
  rw [hf, ← finsum_mem_range hinj, finsum_mem_def, indicator_eq_self.2 hsupp]
  rfl

/-- A product region is a solid torus, so its Euler characteristic is zero. -/
theorem eulerCharacteristic_of_isProductRegion {X : Type} [TopologicalSpace X] {P C R : Set X}
    (h : IsProductRegion P C R) : eulerCharacteristic ↥R = 0 := by
  obtain ⟨g, hg, rfl, -⟩ := h
  let e : Fin 1 × (Circle × (unitInterval × unitInterval)) ≃ₜ
      (Circle × unitInterval) × unitInterval :=
    (Homeomorph.uniqueProd _ _).trans (Homeomorph.prodAssoc _ _ _).symm
  rw [← eulerCharacteristic_eq_of_homeomorph (e.trans hg.toHomeomorph)]
  exact eulerCharacteristic_fin_prod_circle_prod isTopologicalManifold_square 1

end FurtherTheory
