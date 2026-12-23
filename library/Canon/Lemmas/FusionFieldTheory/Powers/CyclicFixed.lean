/-
Transposition back along an adjunction.
-/
import Canon.Lemmas.FusionFieldTheory.Extension.CyclicHom

/-!
# Transposition back along an adjunction

A morphism out of or into a right adjoint transposes back by whiskering with the unit or the
counit, and pairs of different points with a property go along equivalences carrying it.

## Main results

* `FusionFieldTheory.idHomCompEquiv_symm_eq`, `compHomIdEquiv_symm_eq`: the transposes back.
* `FusionFieldTheory.exists_pair_congr`: pairs along an equivalence.
-/

open CategoryTheory Bicategory

namespace FusionFieldTheory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {d : a ⟶ b} {e : b ⟶ a} (adj : d ⊣ e)

/-- Transposition back of a morphism out of the right adjoint. -/
theorem idHomCompEquiv_symm_eq {h : b ⟶ a} (γ : e ⟶ h) :
    (Extension.idHomCompEquiv adj h).symm γ = adj.unit ≫ d ◁ γ := by
  simp [Extension.idHomCompEquiv, Adjunction.homEquiv₁_symm_apply, Iso.refl]

/-- Transposition back of a morphism into the right adjoint. -/
theorem compHomIdEquiv_symm_eq {h : b ⟶ a} (γ : h ⟶ e) :
    (Extension.compHomIdEquiv adj h).symm γ = γ ▷ d ≫ adj.counit := by
  simp [Extension.compHomIdEquiv, Adjunction.homEquiv₂_symm_apply, Iso.refl]

/-- Pairs of different points with a property go along an equivalence carrying the property. -/
theorem exists_pair_congr {α β : Type*} (f : α ≃ β) {p : α → Prop} {q : β → Prop}
    (h : ∀ a, p a ↔ q (f a)) :
    (∃ a a', a ≠ a' ∧ p a ∧ p a') ↔ ∃ b b', b ≠ b' ∧ q b ∧ q b' :=
  ⟨fun ⟨a, a', hne, ha, ha'⟩ => ⟨f a, f a', f.injective.ne hne, (h a).1 ha, (h a').1 ha'⟩,
    fun ⟨b, b', hne, hb, hb'⟩ => ⟨f.symm b, f.symm b', f.symm.injective.ne hne,
      (h _).2 (by simpa using hb), (h _).2 (by simpa using hb')⟩⟩

end FusionFieldTheory
