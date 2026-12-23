import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.NatIso

/-!
# Restriction to the diagonal and extension along unions

Let `B` stand for the sheaves on the pairs of finite subsets, `A` for those on finite subsets,
`D : B ⥤ A` for restriction to the diagonal and `U : A ⥤ B` for pullback along the union, let `N`
stand for the sheaves on the enlargements of pairs, with `src` and `tgt` the pullbacks along the
two ends, `s` the trivial enlargement and `σ` the enlargement of both members to the union.  If an
object is given with a map from `src` to `tgt` that is trivial on the trivial enlargement, as the
exterior product of two sheaves that extend along enlargements, and `src` is full, as it is by
contractibility, then maps from it to an object pulled back from the base are the same as maps
between the restrictions to the diagonal.  So homology on finite subsets takes tensor products
of extendable sheaves to tensor products.

## Main results

* `LanglandsSpectral.extensionToUnion`: the map to the pullback of the diagonal along the union.
* `LanglandsSpectral.bijective_map_of_extension`: the bijection.
-/

namespace LanglandsSpectral

open CategoryTheory

variable {A B N : Type*} [Category* A] [Category* B] [Category* N] {src tgt : B ⥤ N} {s σ : N ⥤ B}
  {D : B ⥤ A} {U : A ⥤ B} (a₀ : src ⋙ s ≅ 𝟭 B) (b₀ : tgt ⋙ s ≅ 𝟭 B) (a₁ : src ⋙ σ ≅ 𝟭 B)
  (b₁ : tgt ⋙ σ ≅ D ⋙ U)

/-- The map from an object that extends along enlargements to its restriction to the diagonal
pulled back along the union. -/
def extensionToUnion {X : B} (ξ : src.obj X ⟶ tgt.obj X) : X ⟶ U.obj (D.obj X) :=
  a₁.inv.app X ≫ σ.map ξ ≫ b₁.hom.app X

/-- A map between extendable objects commutes with the extensions to unions, when the extension
of the target is invertible. -/
theorem extensionToUnion_naturality [src.Full] {H K : B} (ξ : src.obj H ⟶ tgt.obj H)
    (κ : src.obj K ≅ tgt.obj K) (hξ : a₀.inv.app H ≫ s.map ξ ≫ b₀.hom.app H = 𝟙 H)
    (hκ : a₀.inv.app K ≫ s.map κ.hom ≫ b₀.hom.app K = 𝟙 K) (φ : H ⟶ K) :
    extensionToUnion a₁ b₁ ξ ≫ U.map (D.map φ) = φ ≫ extensionToUnion a₁ b₁ κ.hom := by
  obtain ⟨χ, hχ⟩ := src.map_surjective (ξ ≫ tgt.map φ ≫ κ.inv)
  have w : src.map χ ≫ κ.hom = ξ ≫ tgt.map φ := by simp [hχ]
  have key : ∀ {T : B ⥤ B} {s' : N ⥤ B} (a : src ⋙ s' ≅ 𝟭 B) (b : tgt ⋙ s' ≅ T),
      (a.inv.app H ≫ s'.map ξ ≫ b.hom.app H) ≫ T.map φ =
        χ ≫ a.inv.app K ≫ s'.map κ.hom ≫ b.hom.app K := by
    intro T s' a b
    have h₁ : b.hom.app H ≫ T.map φ = s'.map (tgt.map φ) ≫ b.hom.app K := by
      simpa using (b.hom.naturality φ).symm
    have h₂ : χ ≫ a.inv.app K = a.inv.app H ≫ s'.map (src.map χ) := by
      simpa using a.inv.naturality χ
    rw [reassoc_of% h₂, ← s'.map_comp_assoc, w]
    simp [h₁]
  have e := key a₀ b₀
  rw [hξ, hκ] at e
  obtain rfl : φ = χ := by simpa using e
  exact key a₁ b₁

include a₀ b₀ a₁ b₁ in
/-- **Restriction to the diagonal is bijective on maps into pullbacks from the base.** -/
theorem bijective_map_of_extension [src.Full] (γ : U ⋙ D ≅ 𝟭 A) {H K : B}
    (ξ : src.obj H ⟶ tgt.obj H) (κ : src.obj K ≅ tgt.obj K)
    (hξ : a₀.inv.app H ≫ s.map ξ ≫ b₀.hom.app H = 𝟙 H)
    (hκ : a₀.inv.app K ≫ s.map κ.hom ≫ b₀.hom.app K = 𝟙 K)
    (hξD : D.map (extensionToUnion a₁ b₁ ξ) ≫ γ.hom.app (D.obj H) = 𝟙 _)
    (hκD : D.map (extensionToUnion a₁ b₁ κ.hom) ≫ γ.hom.app (D.obj K) = 𝟙 _) :
    Function.Bijective (D.map : (H ⟶ K) → (D.obj H ⟶ D.obj K)) := by
  have : IsIso (extensionToUnion a₁ b₁ κ.hom) := by
    unfold extensionToUnion
    infer_instance
  refine ⟨fun φ φ' h => ?_, fun ψ => ?_⟩
  · rw [← cancel_mono (extensionToUnion a₁ b₁ κ.hom),
      ← extensionToUnion_naturality a₀ b₀ a₁ b₁ ξ κ hξ hκ,
      ← extensionToUnion_naturality a₀ b₀ a₁ b₁ ξ κ hξ hκ, h]
  · refine ⟨extensionToUnion a₁ b₁ ξ ≫ U.map ψ ≫ inv (extensionToUnion a₁ b₁ κ.hom), ?_⟩
    rw [← cancel_mono (D.map (extensionToUnion a₁ b₁ κ.hom)), D.map_comp, D.map_comp,
      Category.assoc, Category.assoc, ← D.map_comp, IsIso.inv_hom_id, D.map_id, Category.comp_id,
      ← cancel_mono (γ.hom.app (D.obj K)), Category.assoc, Category.assoc, hκD]
    simp only [Category.comp_id]
    have e : D.map (U.map ψ) ≫ γ.hom.app (D.obj K) = γ.hom.app (D.obj H) ≫ ψ :=
      γ.hom.naturality ψ
    rw [e, reassoc_of% hξD]

end LanglandsSpectral
