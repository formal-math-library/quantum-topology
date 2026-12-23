/-
The order of the regions around a line is no choice.
-/
import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.FurtherTheory.RTDefect.RegionProductUnique

/-!
# The order of the regions in a product

A line lives in the product of its regions in some order.  In every other order they have an
equivalent product (`FurtherTheory.RTDefect.exists_braidedEquivalence_regionProduct`).
-/

open CategoryTheory DefectTQFT.RTDefect

universe v

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- Between the product of the regions in `S` and the product of the same regions in any other
order, each once, there is a linear braided equivalence that carries the functors of the regions and
the twist of one to those of the other. -/
theorem exists_braidedEquivalence_regionProduct {S : Finset ι} {n : ℕ} {f : Fin n → ι}
    (hf : f.Injective) (hS : Set.range f = S) :
    ∃ (F : (regionProduct E S).carrier ⥤ (E f).carrier) (_ : F.Braided) (_ : F.Additive)
      (_ : F.Linear k), F.IsEquivalence ∧
        (∀ {i} (hi : i ∈ S) {a} (ha : f a = i),
          Nonempty (regionFunctor E S hi ⋙ F ≅ factorFunctor E f a ha)) ∧
        ∀ Z, F.map ((regionProduct E S).twist.hom.app Z) = (E f).twist.hom.app (F.obj Z) := by
  have hg : S.toList.get.Injective := S.nodup_toList.injective_get
  have hr : Set.range f = Set.range S.toList.get := by ext i; simp [hS]
  obtain ⟨σ, rfl⟩ : ∃ σ : Fin n ≃ Fin S.toList.length, S.toList.get ∘ σ = f :=
    ⟨(Equiv.ofInjective f hf).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective _ hg).symm),
      funext fun b => Equiv.apply_ofInjective_symm hg _⟩
  obtain ⟨F, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_braidedEquivalence σ (regionProduct E S)
    (E (S.toList.get ∘ σ))
  refine ⟨F, h₁, h₂, h₃, h₄, fun {i} hi {a} ha => ?_, h₆⟩
  have key {b} (hb : S.toList.get b = i) :
      Nonempty (factorFunctor E S.toList.get b hb ⋙ F ≅ factorFunctor E _ a ha) := by
    subst ha
    obtain rfl := hg hb
    exact h₅ a
  exact key _

end FurtherTheory.RTDefect
