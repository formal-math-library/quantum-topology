import Canon.HigherCat.Duals.Witnesses.PicardSpace

/-!
# Morphisms of Segal's category `Γ`

The objects of Segal's category `Γ`, `HigherCat.SegalGamma`, stand for the pointed sets
`⟨m⟩ = {0, …, m}`. The bijection `HigherCat.SegalGamma.homEquiv` describes the morphisms from `⟨m⟩`
to `⟨k⟩` as the maps from `{0, …, m}` to `{0, …, k}` that send `0` to `0`. It gives the map of
pointed sets that a morphism is, and it respects identities and composition. So `Γ` is the category
of these sets and maps.

## Main results

* `Published.Links.SegalGamma.homEquiv_apply`: the bijection gives the underlying map of a morphism.
* `Published.Links.SegalGamma.homEquiv_id_and_comp`: it respects identities and composition.
-/

open CategoryTheory HigherCat HigherCat.SegalGamma

namespace Published.Links.SegalGamma

/-- The bijection `HigherCat.SegalGamma.homEquiv` sends a morphism of `HigherCat.SegalGamma` to its
underlying map, its image under the inclusion of the category into the pointed sets. -/
theorem homEquiv_apply {m k : ℕ} (f : ofNat m ⟶ ofNat k) :
    (homEquiv m k f).1 = ((inducedFunctor fun m : ℕ => (⟨Fin (m + 1), 0⟩ : Pointed)).map f).toFun :=
  rfl

/-- **Morphisms of `HigherCat.SegalGamma` are maps**: the bijections
`HigherCat.SegalGamma.homEquiv` from the morphisms of the category to the maps that send `0` to `0`
take the identities to the identity maps and the composites to the composite maps. -/
theorem homEquiv_id_and_comp :
    (∀ m : ℕ, (homEquiv m m (𝟙 (ofNat m))).1 = id) ∧
      ∀ {m k l : ℕ} (f : ofNat m ⟶ ofNat k) (g : ofNat k ⟶ ofNat l),
        (homEquiv m l (f ≫ g)).1 = (homEquiv k l g).1 ∘ (homEquiv m k f).1 :=
  ⟨homEquiv_id, homEquiv_comp⟩

end Published.Links.SegalGamma
