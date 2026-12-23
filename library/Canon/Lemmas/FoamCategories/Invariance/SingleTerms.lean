/-
Layers with one term.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Complexes.HorizontalLaws
import Canon.Lemmas.FoamCategories.Invariance.CompletedComposition
import Canon.Lemmas.FoamCategories.Link.StageWeight

/-!
# Layers with one term

A layer given by a word is one product of divided powers in degree `0`, and the composite of two
such layers is one product in degree `0`.

* `FoamCat.nonempty_hcompComplex_single`: composites of complexes alone in degree `0`.
* `FoamCat.nonempty_layerComplex_word`: a layer given by a word.
* `FoamCat.nonempty_pathComplex_pair`: two layers with one term each that compose to an identity.
-/

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Limits KacMoody HomologicalComplex

namespace FoamCat

section Single

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [∀ a b : B, HasZeroObject (a ⟶ b)]
  [LocallyPreadditive B]

/-- The composite of two complexes alone in degree `0` is the composite of their terms alone in
degree `0`. -/
theorem nonempty_hcompComplex_single {a b c : B} {K : BoundedHomComplex a b}
    {L : BoundedHomComplex b c} {X : a ⟶ b} {Y : b ⟶ c}
    (eK : Nonempty (HomotopyEquiv K.1 ((single _ (ComplexShape.up ℤ) 0).obj X)))
    (eL : Nonempty (HomotopyEquiv L.1 ((single _ (ComplexShape.up ℤ) 0).obj Y))) :
    Nonempty (HomotopyEquiv (hcompComplex K L).1
      ((single _ (ComplexShape.up ℤ) 0).obj (X ≫ Y))) := by
  obtain ⟨eK⟩ := eK
  obtain ⟨eL⟩ := eL
  have := precomposing_additive a b c
  have : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c)
    (isBounded_single X 0) (isBounded_single Y 0)
  let e : (hcompComplex ⟨_, isBounded_single X 0⟩ ⟨_, isBounded_single Y 0⟩).1 ≅
      (single _ (ComplexShape.up ℤ) 0).obj (X ≫ Y) :=
    (mapBifunctorSingleIso (precomposing a b c) X
      ((single (b ⟶ c) (ComplexShape.up ℤ) 0).obj Y)).symm ≪≫
      (singleMapHomologicalComplex ((precomposing a b c).obj X) (ComplexShape.up ℤ) 0).app Y
  exact ⟨(hcompComplexHomotopyEquiv (K' := ⟨_, isBounded_single X 0⟩)
    (L' := ⟨_, isBounded_single Y 0⟩) eK eL).trans (.ofIso e)⟩

/-- Two layers with one term each whose terms compose to an identity have the complex of no
layers. -/
theorem nonempty_pathComplex_pair {n : ℕ} (o : List (Strand n) → B)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim))) {l₁ l₂ : LinkLayer n} {u w : List (Strand n)}
    (h₁ : l₁.dom Strand.reverse PEmpty.elim = u) (h₂ : l₁.cod Strand.reverse PEmpty.elim = w)
    (h₃ : l₂.dom Strand.reverse PEmpty.elim = w) (h₄ : l₂.cod Strand.reverse PEmpty.elim = u)
    (h : IsTanglePath u [l₁, l₂] u) {X : o u ⟶ o w} {Y : o w ⟶ o u}
    (e₁ : Nonempty (HomotopyEquiv
      (castHomComplex (congrArg o h₁) (congrArg o h₂) (piece l₁)).1
      ((single _ (ComplexShape.up ℤ) 0).obj X)))
    (e₂ : Nonempty (HomotopyEquiv
      (castHomComplex (congrArg o h₃) (congrArg o h₄) (piece l₂)).1
      ((single _ (ComplexShape.up ℤ) 0).obj Y)))
    (hXY : Nonempty (X ≫ Y ≅ 𝟙 (o u))) :
    Nonempty (HomotopyEquiv (pathComplex o piece [l₁, l₂] u u h).1
      (pathComplex o piece [] u u rfl).1) := by
  have key : ∀ {a b a₁ b₁ b₂ c₂ : B} (K : BoundedHomComplex a₁ b₁) (L : BoundedHomComplex b₂ c₂)
      (p₁ : a₁ = a) (p₂ : b₁ = b) (p₃ : b₂ = b) (p₄ : c₂ = a) (q₁ : b₂ = b₁) (q₂ : c₂ = a)
      {X : a ⟶ b} {Y : b ⟶ a},
      Nonempty (HomotopyEquiv (castHomComplex p₁ p₂ K).1
        ((single _ (ComplexShape.up ℤ) 0).obj X)) →
      Nonempty (HomotopyEquiv (castHomComplex p₃ p₄ L).1
        ((single _ (ComplexShape.up ℤ) 0).obj Y)) →
      Nonempty (X ≫ Y ≅ 𝟙 a) →
      Nonempty (HomotopyEquiv (hcompComplex (castHomComplex p₁ rfl K)
        (hcompComplex (castHomComplex q₁ rfl L) (castHomComplex rfl q₂ (identityComplex c₂)))).1
          (identityComplex a).1) := by
    intro a b a₁ b₁ b₂ c₂ K L p₁ p₂ p₃ p₄ q₁ q₂ X Y eK eL eXY
    subst p₁ p₂ p₃ p₄
    obtain ⟨e⟩ := eXY
    obtain ⟨f⟩ := nonempty_hcompComplex_single eK
      (nonempty_hcompComplex_single eL ⟨HomotopyEquiv.refl ((single _ (ComplexShape.up ℤ) 0).obj
        (𝟙 c₂))⟩ (K := L) (L := ⟨_, isBounded_single _ 0⟩))
    exact ⟨f.trans (.ofIso ((single _ (ComplexShape.up ℤ) 0).mapIso
      ((whiskerLeftIso X (ρ_ Y)) ≪≫ e)))⟩
  exact key (piece l₁) (piece l₂) (congrArg o h₁) (congrArg o h₂) (congrArg o h₃) (congrArg o h₄)
    (congrArg o h.2.1.symm) (congrArg o h.2.2) e₁ e₂ hXY

end Single

section Layers

variable {k : Type w} [CommRing k] {n s : ℕ} {C : Type u} [Bicategory.{w, v} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, HasFiniteBiproducts (a ⟶ b)]
  [LocallyPreadditive C] (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) C)
  (hΦ : ∀ a b : CategorifiedGl k (2 * s), (Φ.mapFunctor a b).Additive)
  (hbd : RickardBounded Φ)

/-- The complex of a layer given by a word is its product of divided powers in degree `0`. -/
theorem nonempty_layerComplex_word {l : LinkLayer n} {u w : List (Strand n)}
    (h₁ : l.dom Strand.reverse PEmpty.elim = u) (h₂ : l.cod Strand.reverse PEmpty.elim = w)
    {word : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    (hl : glLayerComplex (k := k) s l = glWordComplex word _ _)
    (hw : stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) word = stageWeight s w)
    [∀ a b : LocalIdempotentCompletion C, HasZeroObject (a ⟶ b)] :
    Nonempty (HomotopyEquiv
      (castHomComplex (congrArg (fun x => completedObj Φ (stageWeight s x)) h₁)
        (congrArg (fun x => completedObj Φ (stageWeight s x)) h₂)
        (layerComplex Φ hΦ hbd l)).1
      ((single (completedObj Φ (stageWeight s u) ⟶ completedObj Φ (stageWeight s w))
        (ComplexShape.up ℤ) 0).obj ((completedFunctor Φ _ _).obj (glDividedPower word _
            _ hw)))) := by
  subst h₁ h₂
  have := completedFunctor_additive Φ hΦ (stageWeight s (l.dom Strand.reverse PEmpty.elim))
    (stageWeight s (l.cod Strand.reverse PEmpty.elim))
  change Nonempty (HomotopyEquiv (((completedFunctor Φ _ _).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (glLayerComplex (k := k) s l)) _)
  rw [hl, glWordComplex, dif_pos hw]
  exact ⟨.ofIso ((singleMapHomologicalComplex _ (ComplexShape.up ℤ) 0).app _)⟩

end Layers

end FoamCat

end
