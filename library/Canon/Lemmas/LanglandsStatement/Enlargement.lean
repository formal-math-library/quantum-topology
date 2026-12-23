/-
Pullback is fully faithful along a map whose source has contractible spaces of enlargements.
-/
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.NatIso

/-!
# Pullback to a space with enlargements

Let `Q : A ⥤ B` be pullback to a space, for instance the space of pairs of a finite subset `T`
and points of the closed union of `T`, from the space of those points. Let `M` stand for the
sheaves on the space of enlargements `T ⊆ U`, with the pullbacks `src` and `tgt` along `T` and
along `U`, and two sections: `s₀`, the trivial enlargement, and `s₁`, an enlargement whose larger
end is `S ∘ R` for a map to a space `P` and a map back, for instance adding the points to `T`.
If `src` is full, as it is when the enlargements form contractible spaces, then maps
between pullbacks from `A` are unchanged by `S ∘ R`, so `R` is injective on them, and `Q` is
fully faithful as soon as its composite with `R` is.

This shows that the homology of the space of finite subsets with marked points in their closed
union is that of the marked points, with no descent along closed covers; it is the combinatorial
heart of the full faithfulness of the right adjoint of spectral localisation.

## Main results

* `CategoryTheory.map_eq_of_enlargement`: invariance under the second section.
* `CategoryTheory.full_and_faithful_of_enlargement`: full faithfulness.
-/

namespace CategoryTheory

open Category

variable {A B M P : Type*} [Category* A] [Category* B] [Category* M] [Category* P]
  {Q : A ⥤ B} {src tgt : B ⥤ M} [src.Full] {s₀ s₁ : M ⥤ B} {R : B ⥤ P}
  {S : P ⥤ B} (a₀ : src ⋙ s₀ ≅ 𝟭 B) (a₁ : src ⋙ s₁ ≅ 𝟭 B) (b₀ : tgt ⋙ s₀ ≅ 𝟭 B)
  (b₁ : tgt ⋙ s₁ ≅ R ⋙ S) (κ : Q ⋙ src ≅ Q ⋙ tgt)

/-- A map between pullbacks is its image under the second section, moved back by the
isomorphisms of the enlargements, if the trivial section carries these to identities. -/
theorem map_eq_of_enlargement
    (h₀ : ∀ X, a₀.inv.app (Q.obj X) ≫ s₀.map (κ.hom.app X) ≫ b₀.hom.app (Q.obj X) = 𝟙 _)
    {X Y : A} (φ : Q.obj X ⟶ Q.obj Y) :
    (a₁.inv.app (Q.obj X) ≫ s₁.map (κ.hom.app X) ≫ b₁.hom.app (Q.obj X)) ≫ S.map (R.map φ) =
      φ ≫ a₁.inv.app (Q.obj Y) ≫ s₁.map (κ.hom.app Y) ≫ b₁.hom.app (Q.obj Y) := by
  obtain ⟨χ, hχ⟩ := src.map_surjective (κ.hom.app X ≫ tgt.map φ ≫ κ.inv.app Y)
  have w : src.map χ ≫ κ.hom.app Y = κ.hom.app X ≫ tgt.map φ := by simp [hχ]
  have key : ∀ {T : B ⥤ B} {s : M ⥤ B} (a : src ⋙ s ≅ 𝟭 B) (b : tgt ⋙ s ≅ T),
      (a.inv.app (Q.obj X) ≫ s.map (κ.hom.app X) ≫ b.hom.app (Q.obj X)) ≫ T.map φ =
        χ ≫ a.inv.app (Q.obj Y) ≫ s.map (κ.hom.app Y) ≫ b.hom.app (Q.obj Y) := by
    intro T s a b
    have h₁ : b.hom.app (Q.obj X) ≫ T.map φ = s.map (tgt.map φ) ≫ b.hom.app (Q.obj Y) := by
      simpa using (b.hom.naturality φ).symm
    have h₂ : χ ≫ a.inv.app (Q.obj Y) = a.inv.app (Q.obj X) ≫ s.map (src.map χ) := by
      simpa using a.inv.naturality χ
    rw [reassoc_of% h₂, ← s.map_comp_assoc, w]
    simp [h₁]
  have e : χ = φ := by simpa [reassoc_of% h₀, h₀] using (key a₀ b₀).symm
  subst e
  exact key a₁ b₁

include a₀ a₁ b₀ b₁ κ in
/-- A pullback to a space with contractible enlargements is fully faithful as soon as its
composite with the map to the auxiliary space is. -/
theorem full_and_faithful_of_enlargement
    (h₀ : ∀ X, a₀.inv.app (Q.obj X) ≫ s₀.map (κ.hom.app X) ≫ b₀.hom.app (Q.obj X) = 𝟙 _)
    [(Q ⋙ R).Full] [(Q ⋙ R).Faithful] : Q.Full ∧ Q.Faithful := by
  refine ⟨⟨fun {X Y} φ => ?_⟩, Functor.Faithful.of_comp Q R⟩
  obtain ⟨ψ, hψ⟩ := (Q ⋙ R).map_surjective (R.map φ)
  refine ⟨ψ, ?_⟩
  rw [← cancel_mono (a₁.inv.app (Q.obj Y) ≫ s₁.map (κ.hom.app Y) ≫ b₁.hom.app (Q.obj Y)),
    ← map_eq_of_enlargement a₀ a₁ b₀ b₁ κ h₀, ← map_eq_of_enlargement a₀ a₁ b₀ b₁ κ h₀]
  exact congrArg (fun f => _ ≫ S.map f) hψ

end CategoryTheory
