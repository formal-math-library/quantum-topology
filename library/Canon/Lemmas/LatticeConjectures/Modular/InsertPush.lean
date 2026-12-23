/-
Pushes of single points as interleavings, and a pair pushed into cups.
-/
import Canon.Lemmas.LatticeConjectures.Modular.InsertPair
import Canon.Lemmas.LatticeConjectures.Modular.SheetState

/-!
# Pushes of single points

A point put in place by `pushPast` or `pushInto` is inserted by an interleaving of one point, so
a pair whose points are pushed into cups one after the other gives the cups of the longer word.

## Main results

* `LatticeConjectures.Modular.IsShuffle.pushPast`, `LatticeConjectures.Modular.IsShuffle.pushInto`
* `LatticeConjectures.Modular.IsCups.insert_pushes`
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {obj : α → C}

/-- A push past a prefix inserts the point behind the prefix. -/
theorem IsShuffle.pushPast {k : α} {v v' : List α} {m : obj k ⊗ wordObj obj v ⟶ wordObj obj v'}
    (s : IsShuffle obj [k] v v' ((ρ_ (obj k)).hom ▷ wordObj obj v ≫ m)) (P : List α) :
    IsShuffle obj [k] (P ++ v) (P ++ v') ((ρ_ (obj k)).hom ▷ wordObj obj (P ++ v) ≫
      Modular.pushPast (appendIso obj P v) m (appendIso obj P v')) := by
  refine (congrArg (IsShuffle obj [k] (P ++ v) (P ++ v')) ?_).mp (s.single_prefix P)
  change (obj k ⊗ 𝟙_ C) ◁ _ ≫ _ ≫ (β_ (obj k ⊗ 𝟙_ C) _).hom ▷ _ ≫ _ = _
  rw [Modular.pushPast, BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left]
  monoidal

/-- A push in front of a suffix inserts the point in front of it. -/
theorem IsShuffle.pushInto {k : α} {v v' : List α} {m : obj k ⊗ wordObj obj v ⟶ wordObj obj v'}
    (s : IsShuffle obj [k] v v' ((ρ_ (obj k)).hom ▷ wordObj obj v ≫ m)) (S : List α) :
    IsShuffle obj [k] (v ++ S) (v' ++ S) ((ρ_ (obj k)).hom ▷ wordObj obj (v ++ S) ≫
      Modular.pushInto (appendIso obj v S) m (appendIso obj v' S)) := by
  refine (congrArg (IsShuffle obj [k] (v ++ S) (v' ++ S)) ?_).mp (s.single_suffix S)
  change (obj k ⊗ 𝟙_ C) ◁ _ ≫ _ = _
  rw [Modular.pushInto]
  monoidal

section Pair

variable [Preadditive C] {R : Type*} [Semiring R] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C] [DecidableEq α] {σ : α → α} {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)}

/-- A pair at the left, its points pushed into cups one after the other, gives the cups of the
longer word, times the scalar of the exchange of the pair if the second point comes first there. -/
theorem IsCups.insert_pushes (hσ : Function.Involutive σ) {z y : α} (hy : σ z = y)
    {w w₁ w₂ : List α} {c : R}
    (hc : cup z ≫ (β_ (obj z) (obj (σ z))).hom =
      c • (cup (σ z) ≫ obj (σ z) ◁ eqToHom (congrArg obj (hσ z))))
    {m₁ : obj y ⊗ wordObj obj w ⟶ wordObj obj w₁}
    {m₂ : obj z ⊗ wordObj obj w₁ ⟶ wordObj obj w₂}
    (s₁ : IsShuffle obj [y] w w₁ ((ρ_ (obj y)).hom ▷ wordObj obj w ≫ m₁))
    (s₂ : IsShuffle obj [z] w₁ w₂ ((ρ_ (obj z)).hom ▷ wordObj obj w₁ ≫ m₂)) (hw : w₂.Nodup)
    {f : 𝟙_ C ⟶ wordObj obj w} {k : 𝟙_ C ⟶ wordObj obj w₂}
    (hf : IsCups σ cup w f) (hk : IsCups σ cup w₂ k) :
    (λ_ (𝟙_ C)).inv ≫ ((cup z ≫ obj z ◁ eqToHom (congrArg obj hy)) ⊗ₘ f) ≫
        (α_ (obj z) (obj y) (wordObj obj w)).hom ≫ obj z ◁ m₁ ≫ m₂ =
      (if w₂.idxOf y < w₂.idxOf z then c else 1) • k := by
  subst hy
  rw [← IsCups.insert_singles hσ hc s₁ s₂ hw hf hk]
  change _ = (λ_ (𝟙_ C)).inv ≫ ((cup z ≫ ((ρ_ (obj z)).inv ⊗ₘ (ρ_ (obj (σ z))).inv)) ⊗ₘ f) ≫
    (α_ (obj z ⊗ 𝟙_ C) (obj (σ z) ⊗ 𝟙_ C) (wordObj obj w)).hom ≫ (obj z ⊗ 𝟙_ C) ◁ _ ≫ _ ▷ _ ≫ _
  simp only [tensorHom_def, eqToHom_refl]
  monoidal

end Pair

end LatticeConjectures.Modular
