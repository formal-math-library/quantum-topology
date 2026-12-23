/-
The corner of a homotopy pullback square.
-/
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# The corner of a homotopy pullback square

A homotopy pullback square over a cospan of simplicial sets determines its corner: it is weakly
equivalent to the homotopy fibre product of any weakly equivalent cospan of Kan complexes.

## Main results

* `HigherCat.IsHomotopyPullback.exists_isWeakEquivalence`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

/-- Two weak equivalences with the same source, the second one to a Kan complex, give a weak
equivalence between their targets. -/
theorem IsWeakEquivalence.exists_of_span {A B K : SSet.{u}} [SSet.KanComplex K] {f : B ⟶ A}
    (hf : IsWeakEquivalence f) {g : B ⟶ K} (hg : IsWeakEquivalence g) :
    ∃ h : A ⟶ K, IsWeakEquivalence h := by
  obtain ⟨⟨h⟩, hh⟩ := (hf K).2 (HomotopyClass.mk g)
  exact ⟨h, hf.of_comp_left (hg.of_homotopyClass_eq hh.symm)⟩

variable {W X Y Z X' Y' Z' X₁ Y₁ Z₁ : SSet.{u}} [SSet.KanComplex X₁] [SSet.KanComplex Y₁]
  [SSet.KanComplex Z₁] {a : W ⟶ X'} {b : W ⟶ Y'} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
  {g' : Y' ⟶ Z'} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {α' : X ⟶ X'} {β' : Y ⟶ Y'} {γ' : Z ⟶ Z'}
  {α₁ : X ⟶ X₁} {β₁ : Y ⟶ Y₁} {γ₁ : Z ⟶ Z₁}

/-- The corner of a homotopy pullback square is the homotopy fibre product of any weakly equivalent
pair of maps of Kan complexes. -/
theorem IsHomotopyPullback.exists_isWeakEquivalence (h : IsHomotopyPullback a b f' g')
    (hα' : IsWeakEquivalence α') (hβ' : IsWeakEquivalence β') (hγ' : IsWeakEquivalence γ')
    (hf' : f ≫ γ' = α' ≫ f') (hg' : g ≫ γ' = β' ≫ g')
    (hα₁ : IsWeakEquivalence α₁) (hβ₁ : IsWeakEquivalence β₁) (hγ₁ : IsWeakEquivalence γ₁)
    (hf₁ : f ≫ γ₁ = α₁ ≫ f₁) (hg₁ : g ≫ γ₁ = β₁ ≫ g₁) :
    ∃ φ : W ⟶ hoPullback f₁ g₁, IsWeakEquivalence φ := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  let ι (K : SSet.{u}) : K ⟶ R.obj K := η.app K
  have hι : ∀ K, IsWeakEquivalence (ι K) := hη
  have nat : ∀ {K L : SSet.{u}} (k : K ⟶ L), k ≫ ι L = ι K ≫ R.map k := fun k => η.naturality k
  have hmap : ∀ {K L : SSet.{u}} {k : K ⟶ L}, IsWeakEquivalence k → IsWeakEquivalence (R.map k) :=
    fun hk => isWeakEquivalence_map_of_natural R ι nat hι hk
  have w : (a ≫ ι X') ≫ R.map f' = (b ≫ ι Y') ≫ R.map g' := by
    rw [Category.assoc, ← nat f', Category.assoc, ← nat g', ← Category.assoc, h.w, Category.assoc]
  have h₀ := (isHomotopyPullback_iff_of_replacement h.w (hι X') (hι Y') (hι Z') (nat f') (nat g')
    w).1 h
  have h' := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hmap hα') (hmap hβ') (hmap hγ')
    (f := R.map f) (g := R.map g) (by rw [← R.map_comp, hf', R.map_comp])
    (by rw [← R.map_comp, hg', R.map_comp])
  have h₁ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hmap hα₁) (hmap hβ₁) (hmap hγ₁)
    (f := R.map f) (g := R.map g) (by rw [← R.map_comp, hf₁, R.map_comp])
    (by rw [← R.map_comp, hg₁, R.map_comp])
  have := kanComplex_hoPullback f₁ g₁
  have := kanComplex_hoPullback (R.map f₁) (R.map g₁)
  obtain ⟨φ, hφ⟩ := h'.exists_of_span h₁
  obtain ⟨ψ, hψ⟩ := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hι X₁) (hι Y₁) (hι Z₁)
    (nat f₁) (nat g₁)).exists_of_span (isWeakEquivalence_id _)
  exact ⟨_, h₀.comp (hφ.comp hψ)⟩

end HigherCat
