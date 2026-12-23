import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Comma categories are fibred over their starts

An arrow from `L a` to `G b` can be restricted along any arrow to `a`, so the comma category of `L`
and `G` is fibred over the source of `L`.

## Main results

* `InfinityCat.KanRestriction.isFibered_fst`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory

namespace InfinityCat.KanRestriction

variable {A : Type u₁} {O : Type u₂} {P : Type u₃} [Category.{v₁} A] [Category.{v₂} O]
  [Category.{v₃} P] (L : A ⥤ O) (G : P ⥤ O)

/-- The arrows from values of `L` to values of `G` are fibred over the source of `L`. -/
instance isFibered_fst : (Comma.fst L G).IsFibered :=
  .of_exists_isStronglyCartesian fun a R f => by
    let b : Comma L G := ⟨R, a.right, L.map f ≫ a.hom⟩
    let φ : b ⟶ a := ⟨f, 𝟙 _, by simp [b]⟩
    have hφ : (Comma.fst L G).IsHomLift f φ := .map φ
    refine ⟨b, φ, ⟨fun {a'} g φ' _ => ?_⟩⟩
    have e : g ≫ f = φ'.left := IsHomLift.eq_of_isHomLift (Comma.fst L G) (g ≫ f) φ'
    let χ₀ : a' ⟶ b := ⟨g, φ'.right, by simpa [b, ← e] using φ'.w⟩
    have hχ₀ : (Comma.fst L G).IsHomLift g χ₀ := .map χ₀
    refine ⟨χ₀, ⟨hχ₀, ?_⟩, fun χ ⟨_, h⟩ => ?_⟩
    · ext
      · exact e
      · exact Category.comp_id _
    · ext
      · exact (IsHomLift.eq_of_isHomLift (Comma.fst L G) g χ).symm
      · exact (Category.comp_id _).symm.trans (congrArg CommaMorphism.right h)

end InfinityCat.KanRestriction
