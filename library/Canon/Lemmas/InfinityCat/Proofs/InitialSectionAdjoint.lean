import Canon.Bridge.Proofs.InfinityCat.SectionKan.Adjunction
import Canon.InfinityCat.RelativeLeftAdjoint

/-!
# Relative left adjoints from relatively initial vertices

In the setting of `InfinityCat.SectionKan.exists_adjunction`, over a base over which the
transformation is constant, the left adjoint is a left adjoint relative to this base.

## Main results

* `InfinityCat.SectionKan.exists_isRelativeLeftAdjoint`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open HomologyTheories InfinityCat.KanExtensions

namespace InfinityCat.SectionKan

/-- **Relatively initial preimages and a coreflection over a base give a relative left adjoint.** -/
theorem exists_isRelativeLeftAdjoint {A B : SSet.QCat.{u}} {M S : SSet.{u}} [Quasicategory M]
    {a : A.obj ⟶ S} {b : B.obj ⟶ S} (ρ : M ⟶ A.obj) (j : M ⟶ B.obj) (r : B.obj ⟶ M)
    (T : M ⊗ Δ[1] ⟶ M) (hρ : ∀ v : A.obj _⦋0⦌, ∃ m : M _⦋0⦌, ρ.app _ m = v ∧ IsInitialOver ρ m)
    (hr : r ≫ j = 𝟙 _) (T₀ : ι₀ ≫ T = 𝟙 M) (T₁ : ι₁ ≫ T = j ≫ r) (hTj : T ≫ j = fst _ _ ≫ j)
    (hrT : r ▷ Δ[1] ≫ T = fst _ _ ≫ r) (hjb : j ≫ b = ρ ≫ a)
    (hT : T ≫ ρ ≫ a = fst _ _ ≫ ρ ≫ a) {G : B ⟶ A} (hG : G.hom = r ≫ ρ) :
    ∃ F, IsRelativeLeftAdjoint a b G F := by
  have := A.property
  obtain ⟨L, hL, hLi⟩ := exists_initial_section ρ hρ
  obtain ⟨ε, ε₀, ε₁, Lε₀, Lε₁, hερ, hLε⟩ := exists_counit_of_section ρ L hL hLi
  obtain ⟨adj, hadj⟩ := exists_adjunction_of_section ρ L j r ε T hL hr ε₀ ε₁ T₀ T₁
    (by rw [hερ, ι₀_fst_assoc]) (by rw [hερ, ι₁_fst_assoc]) Lε₀ Lε₁
    (cylinderHom_eq_id_of_eq hερ _ _) hLε hTj hrT (ObjectProperty.homMk (L ≫ j)) G rfl hG
  refine ⟨_, ?_, ?_, adj, ?_⟩
  · rw [hG, Category.assoc, ← hjb, ← Category.assoc, hr, Category.id_comp]
  · exact (Category.assoc _ _ _).trans (by rw [hjb, ← Category.assoc, hL, Category.id_comp])
  · rw [hadj, Category.assoc, Category.assoc, hT, whiskerRight_fst_assoc, ← Category.assoc L, hL,
      Category.id_comp]

end InfinityCat.SectionKan
