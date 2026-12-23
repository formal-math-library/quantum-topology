import Canon.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.KanReplacementFunctor

/-!
# Homotopy pullback squares of simplicial sets: basic properties

A homotopy pullback square commutes. Whether a commuting square is a homotopy pullback square
can be tested on any replacement of its two sides into the base by a weakly equivalent pair of
maps of Kan complexes; over Kan complexes no replacement is needed, and the property says that
the comparison map into the homotopy fibre product of the two sides is a weak homotopy
equivalence. Homotopy pullback squares are invariant under weak homotopy equivalences of
commuting squares.

## Main statements

* `HigherCat.isHomotopyPullback_iff_of_replacement`: independence of the Kan replacement.
* `HigherCat.isHomotopyPullback_iff`: the squares over Kan complexes.
* `HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence`: invariance under weak homotopy
  equivalences of commuting squares.
* `HigherCat.exists_functor_isHomotopyPullback_map_iff`: a square is a homotopy pullback square
  exactly when its image under a functorial Kan replacement is one.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

variable {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- A homotopy pullback square commutes. -/
theorem IsHomotopyPullback.w (h : IsHomotopyPullback a b f g) : a ≫ f = b ≫ g :=
  h.1

/-- A functor `R` on simplicial sets with a natural weak homotopy equivalence `ι` from the
identity preserves weak homotopy equivalences. -/
theorem isWeakEquivalence_map_of_natural (R : SSet.{u} ⥤ SSet.{u})
    (ι : ∀ K : SSet.{u}, K ⟶ R.obj K)
    (nat : ∀ {K L : SSet.{u}} (k : K ⟶ L), k ≫ ι L = ι K ≫ R.map k)
    (hι : ∀ K, IsWeakEquivalence (ι K)) {K L : SSet.{u}} {k : K ⟶ L}
    (hk : IsWeakEquivalence k) : IsWeakEquivalence (R.map k) := by
  refine IsWeakEquivalence.of_comp_left (hι K) ?_
  rw [← nat k]
  exact hk.comp (hι L)

/-- Comparison with a functorial Kan replacement. Let `R` be a functor on simplicial sets with
values in Kan complexes and `ι` a natural weak homotopy equivalence from the identity to `R`.
Let the two sides `f`, `g` into the base of a square be replaced by a weakly equivalent pair
`f₁`, `g₁` of maps of Kan complexes. Then the comparison map of the square into the homotopy
fibre product of `f₁` and `g₁` is a weak homotopy equivalence exactly when the comparison map
into the homotopy fibre product of `R f` and `R g` is one. -/
theorem isWeakEquivalence_hoPullback_lift_iff_of_natural (R : SSet.{u} ⥤ SSet.{u})
    (ι : ∀ K : SSet.{u}, K ⟶ R.obj K)
    (nat : ∀ {K L : SSet.{u}} (k : K ⟶ L), k ≫ ι L = ι K ≫ R.map k)
    (hR : ∀ K, SSet.KanComplex (R.obj K)) (hι : ∀ K, IsWeakEquivalence (ι K))
    {X₁ Y₁ Z₁ : SSet.{u}} [SSet.KanComplex X₁] [SSet.KanComplex Y₁] [SSet.KanComplex Z₁]
    {α₁ : X ⟶ X₁} {β₁ : Y ⟶ Y₁} {γ₁ : Z ⟶ Z₁} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁}
    (hα₁ : IsWeakEquivalence α₁) (hβ₁ : IsWeakEquivalence β₁) (hγ₁ : IsWeakEquivalence γ₁)
    (hf₁ : f ≫ γ₁ = α₁ ≫ f₁) (hg₁ : g ≫ γ₁ = β₁ ≫ g₁)
    (w₁ : (a ≫ α₁) ≫ f₁ = (b ≫ β₁) ≫ g₁) (w₀ : (a ≫ ι X) ≫ R.map f = (b ≫ ι Y) ≫ R.map g) :
    IsWeakEquivalence (hoPullback.lift w₁) ↔ IsWeakEquivalence (hoPullback.lift w₀) := by
  have hmap : ∀ {K L : SSet.{u}} {k : K ⟶ L}, IsWeakEquivalence k →
      IsWeakEquivalence (R.map k) := fun hk => isWeakEquivalence_map_of_natural R ι nat hι hk
  have := hR X
  have := hR Y
  have := hR Z
  have := hR X₁
  have := hR Y₁
  have := hR Z₁
  -- the square transported to the replacement of the replacement, in two ways
  have w₁' : ((a ≫ α₁) ≫ ι X₁) ≫ R.map f₁ = ((b ≫ β₁) ≫ ι Y₁) ≫ R.map g₁ := by
    rw [Category.assoc, ← nat f₁, ← Category.assoc, w₁, Category.assoc, nat g₁,
      ← Category.assoc]
  have ea : (a ≫ α₁) ≫ ι X₁ = (a ≫ ι X) ≫ R.map α₁ := by
    rw [Category.assoc, nat α₁, Category.assoc]
  have eb : (b ≫ β₁) ≫ ι Y₁ = (b ≫ ι Y) ≫ R.map β₁ := by
    rw [Category.assoc, nat β₁, Category.assoc]
  have w₀' : ((a ≫ ι X) ≫ R.map α₁) ≫ R.map f₁ = ((b ≫ ι Y) ≫ R.map β₁) ≫ R.map g₁ := by
    rw [← ea, ← eb]
    exact w₁'
  have h₁ := isWeakEquivalence_hoPullback_lift_comp_iff (hι X₁) (hι Y₁) (hι Z₁) (nat f₁)
    (nat g₁) w₁ w₁'
  have h₀ := isWeakEquivalence_hoPullback_lift_comp_iff (hmap hα₁) (hmap hβ₁) (hmap hγ₁)
    (by rw [← R.map_comp, hf₁, R.map_comp]) (by rw [← R.map_comp, hg₁, R.map_comp]) w₀ w₀'
  rw [← h₁, ← h₀, hoPullback.lift_congr w₁' ea eb]

/-- Independence of the Kan replacement. Let the two sides `f`, `g` into the base of a
commuting square be replaced in two ways by a weakly equivalent pair of maps of Kan complexes.
The comparison map of the square into the homotopy fibre product of the first pair is a weak
homotopy equivalence exactly when the comparison map into that of the second pair is one. -/
theorem isWeakEquivalence_hoPullback_lift_iff_of_replacements (w : a ≫ f = b ≫ g)
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.{u}} [SSet.KanComplex X₁] [SSet.KanComplex Y₁]
    [SSet.KanComplex Z₁] [SSet.KanComplex X₂] [SSet.KanComplex Y₂] [SSet.KanComplex Z₂]
    {α₁ : X ⟶ X₁} {β₁ : Y ⟶ Y₁} {γ₁ : Z ⟶ Z₁} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {α₂ : X ⟶ X₂}
    {β₂ : Y ⟶ Y₂} {γ₂ : Z ⟶ Z₂} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} (hα₁ : IsWeakEquivalence α₁)
    (hβ₁ : IsWeakEquivalence β₁) (hγ₁ : IsWeakEquivalence γ₁) (hf₁ : f ≫ γ₁ = α₁ ≫ f₁)
    (hg₁ : g ≫ γ₁ = β₁ ≫ g₁) (hα₂ : IsWeakEquivalence α₂) (hβ₂ : IsWeakEquivalence β₂)
    (hγ₂ : IsWeakEquivalence γ₂) (hf₂ : f ≫ γ₂ = α₂ ≫ f₂) (hg₂ : g ≫ γ₂ = β₂ ≫ g₂)
    (w₁ : (a ≫ α₁) ≫ f₁ = (b ≫ β₁) ≫ g₁) (w₂ : (a ≫ α₂) ≫ f₂ = (b ≫ β₂) ≫ g₂) :
    IsWeakEquivalence (hoPullback.lift w₁) ↔ IsWeakEquivalence (hoPullback.lift w₂) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  have nat : ∀ {K L : SSet.{u}} (k : K ⟶ L), k ≫ η.app L = η.app K ≫ R.map k :=
    fun k => η.naturality k
  have w₀ : (a ≫ η.app X) ≫ R.map f = (b ≫ η.app Y) ≫ R.map g := by
    rw [Category.assoc, ← nat f, Category.assoc, ← nat g, ← Category.assoc, w, Category.assoc]
  rw [isWeakEquivalence_hoPullback_lift_iff_of_natural R (fun K => η.app K) nat hR hη hα₁ hβ₁
      hγ₁ hf₁ hg₁ w₁ w₀,
    isWeakEquivalence_hoPullback_lift_iff_of_natural R (fun K => η.app K) nat hR hη hα₂ hβ₂
      hγ₂ hf₂ hg₂ w₂ w₀]

/-- A commuting square is a homotopy pullback square exactly when, for any one replacement of
its two sides into the base by a weakly equivalent pair of maps of Kan complexes, the
comparison map into the homotopy fibre product of the replacement is a weak homotopy
equivalence. -/
theorem isHomotopyPullback_iff_of_replacement (w : a ≫ f = b ≫ g) {X₁ Y₁ Z₁ : SSet.{u}}
    [SSet.KanComplex X₁] [SSet.KanComplex Y₁] [SSet.KanComplex Z₁] {α₁ : X ⟶ X₁} {β₁ : Y ⟶ Y₁}
    {γ₁ : Z ⟶ Z₁} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} (hα₁ : IsWeakEquivalence α₁)
    (hβ₁ : IsWeakEquivalence β₁) (hγ₁ : IsWeakEquivalence γ₁) (hf₁ : f ≫ γ₁ = α₁ ≫ f₁)
    (hg₁ : g ≫ γ₁ = β₁ ≫ g₁) (w₁ : (a ≫ α₁) ≫ f₁ = (b ≫ β₁) ≫ g₁) :
    IsHomotopyPullback a b f g ↔ IsWeakEquivalence (hoPullback.lift w₁) := by
  constructor
  · rintro ⟨-, X₂, Y₂, Z₂, α₂, β₂, γ₂, f₂, g₂, w₂, hX₂, hY₂, hZ₂, hα₂, hβ₂, hγ₂, hf₂, hg₂, h⟩
    exact (isWeakEquivalence_hoPullback_lift_iff_of_replacements w hα₁ hβ₁ hγ₁ hf₁ hg₁ hα₂ hβ₂
      hγ₂ hf₂ hg₂ w₁ w₂).2 h
  · intro h
    exact ⟨w, X₁, Y₁, Z₁, α₁, β₁, γ₁, f₁, g₁, w₁, inferInstance, inferInstance, inferInstance,
      hα₁, hβ₁, hγ₁, hf₁, hg₁, h⟩

/-- A commuting square over Kan complexes is a homotopy pullback square exactly when its
comparison map into the homotopy fibre product is a weak homotopy equivalence. -/
theorem isHomotopyPullback_iff [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    (w : a ≫ f = b ≫ g) :
    IsHomotopyPullback a b f g ↔ IsWeakEquivalence (hoPullback.lift w) := by
  have w₁ : (a ≫ 𝟙 X) ≫ f = (b ≫ 𝟙 Y) ≫ g := by rw [Category.comp_id, Category.comp_id, w]
  rw [isHomotopyPullback_iff_of_replacement w (isWeakEquivalence_id X) (isWeakEquivalence_id Y)
    (isWeakEquivalence_id Z) ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm) w₁,
    hoPullback.lift_congr w₁ (Category.comp_id a) (Category.comp_id b)]

/-- In a homotopy pullback square over Kan complexes the comparison map into the homotopy fibre
product is a weak homotopy equivalence. -/
theorem IsHomotopyPullback.isWeakEquivalence_lift [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] (h : IsHomotopyPullback a b f g) :
    IsWeakEquivalence (hoPullback.lift h.w) :=
  (isHomotopyPullback_iff h.w).1 h

/-- A commuting square over Kan complexes whose comparison map into the homotopy fibre product
is a weak homotopy equivalence is a homotopy pullback square. -/
theorem IsHomotopyPullback.of_isWeakEquivalence_lift [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] (w : a ≫ f = b ≫ g) (h : IsWeakEquivalence (hoPullback.lift w)) :
    IsHomotopyPullback a b f g :=
  (isHomotopyPullback_iff w).2 h

/-- Invariance of homotopy pullback squares under weak homotopy equivalences. Let a map from
one commuting square to another have weak homotopy equivalences `ω`, `α`, `β`, `γ` as its four
components. Then the first square is a homotopy pullback square exactly when the second one
is. -/
theorem isHomotopyPullback_iff_of_isWeakEquivalence {W' X' Y' Z' : SSet.{u}} {a' : W' ⟶ X'}
    {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {ω : W ⟶ W'} {α : X ⟶ X'} {β : Y ⟶ Y'}
    {γ : Z ⟶ Z'} (hω : IsWeakEquivalence ω) (hα : IsWeakEquivalence α)
    (hβ : IsWeakEquivalence β) (hγ : IsWeakEquivalence γ) (ha : a ≫ α = ω ≫ a')
    (hb : b ≫ β = ω ≫ b') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') (w : a ≫ f = b ≫ g)
    (w' : a' ≫ f' = b' ≫ g') :
    IsHomotopyPullback a b f g ↔ IsHomotopyPullback a' b' f' g' := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  have nat : ∀ {K L : SSet.{u}} (k : K ⟶ L), k ≫ η.app L = η.app K ≫ R.map k :=
    fun k => η.naturality k
  have := hR X'
  have := hR Y'
  have := hR Z'
  let ι : ∀ K : SSet.{u}, K ⟶ R.obj K := fun K => η.app K
  have hι : ∀ K, IsWeakEquivalence (ι K) := hη
  have natι : ∀ {K L : SSet.{u}} (k : K ⟶ L), k ≫ ι L = ι K ≫ R.map k := nat
  -- the replacement of the second square, and the induced replacement of the first
  have w₂ : (a' ≫ ι X') ≫ R.map f' = (b' ≫ ι Y') ≫ R.map g' := by
    rw [Category.assoc, ← natι f', Category.assoc, ← natι g', ← Category.assoc, w',
      Category.assoc]
  have w₁ : (a ≫ α ≫ ι X') ≫ R.map f' = (b ≫ β ≫ ι Y') ≫ R.map g' := by
    simp only [Category.assoc] at w₂ ⊢
    rw [reassoc_of% ha, reassoc_of% hb, w₂]
  rw [isHomotopyPullback_iff_of_replacement w' (hι X') (hι Y') (hι Z') (natι f') (natι g') w₂,
    isHomotopyPullback_iff_of_replacement w (hα.comp (hι X')) (hβ.comp (hι Y'))
      (hγ.comp (hι Z')) (by rw [← Category.assoc, hf, Category.assoc, natι f', Category.assoc])
      (by rw [← Category.assoc, hg, Category.assoc, natι g', Category.assoc]) w₁]
  have e : hoPullback.lift w₁ = ω ≫ hoPullback.lift w₂ := by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (by rw [← Category.assoc, ha, Category.assoc])
      (by rw [← Category.assoc, hb, Category.assoc])
  rw [e]
  exact ⟨fun h => IsWeakEquivalence.of_comp_left hω h, fun h => hω.comp h⟩

/-- A functor `R` on simplicial sets with a natural weak homotopy equivalence `ι` from the
identity reflects weak homotopy equivalences. -/
theorem isWeakEquivalence_of_map_of_natural (R : SSet.{u} ⥤ SSet.{u})
    (ι : ∀ K : SSet.{u}, K ⟶ R.obj K)
    (nat : ∀ {K L : SSet.{u}} (k : K ⟶ L), k ≫ ι L = ι K ≫ R.map k)
    (hι : ∀ K, IsWeakEquivalence (ι K)) {K L : SSet.{u}} {k : K ⟶ L}
    (hk : IsWeakEquivalence (R.map k)) : IsWeakEquivalence k := by
  refine IsWeakEquivalence.of_comp_right (hι L) ?_
  rw [nat k]
  exact (hι K).comp hk

/-- Reduction to squares of Kan complexes. There is a functor `R` on simplicial sets with
values in Kan complexes that preserves and reflects weak homotopy equivalences, such that a
commuting square is a homotopy pullback square exactly when its image under `R`, a square of
Kan complexes, is one. -/
theorem exists_functor_isHomotopyPullback_map_iff :
    ∃ R : SSet.{u} ⥤ SSet.{u},
      (∀ K, SSet.KanComplex (R.obj K)) ∧
        (∀ {K L : SSet.{u}} (k : K ⟶ L), IsWeakEquivalence (R.map k) ↔ IsWeakEquivalence k) ∧
        ∀ {W X Y Z : SSet.{u}} (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
          a ≫ f = b ≫ g →
          (IsHomotopyPullback a b f g ↔
            IsHomotopyPullback (R.map a) (R.map b) (R.map f) (R.map g)) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  have nat : ∀ {K L : SSet.{u}} (k : K ⟶ L), k ≫ η.app L = η.app K ≫ R.map k :=
    fun k => η.naturality k
  refine ⟨R, hR, fun k => ⟨fun h => isWeakEquivalence_of_map_of_natural R (fun K => η.app K)
    nat hη h, fun h => isWeakEquivalence_map_of_natural R (fun K => η.app K) nat hη h⟩,
    fun {W X Y Z} a b f g w => ?_⟩
  exact isHomotopyPullback_iff_of_isWeakEquivalence (hη W) (hη X) (hη Y) (hη Z)
    (η.naturality a) (η.naturality b) (η.naturality f) (η.naturality g) w
    (by rw [← R.map_comp, w, R.map_comp])

end HigherCat
