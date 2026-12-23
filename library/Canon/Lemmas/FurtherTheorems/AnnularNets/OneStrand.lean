import Canon.Lemmas.FurtherTheorems.AnnularNets.Box

/-!
# Rectangles with one strand on each side

The values of a rectangle with one strand `X` on its left and one strand `Y` on its right are the
same as the morphisms `X ⊗ V ⟶ W ⊗ Y`, where `V` is the line above and `W` the line below.

## Main definitions and results

* `FurtherTheorems.AnnularNets.strandEquiv`: the morphism of such a rectangle.
* `FurtherTheorems.AnnularNets.exists_strandVal`: a morphism `X ⟶ Y` on the left or on the right.
* `FurtherTheorems.AnnularNets.cutClass_strand`: the net on the annulus when `X = Y`.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Autonomous
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The object of a line with one strand. -/
def strandIso (X : C) : lineObj [(X, true)] ≅ X :=
  ρ_ X

/-- The values of a rectangle with one strand on each side and its morphisms correspond linearly. -/
noncomputable def strandEquiv (X Y : C) (V W : List (C × Bool)) {L : List (C × Bool)}
    (h : L = (W ++ [(Y, true)]) ++ oppositeLine ([(X, true)] ++ V)) :
    (𝟙_ C ⟶ lineObj L) ≃ₗ[k] (X ⊗ lineObj V ⟶ lineObj W ⊗ Y) :=
  (squareEquiv k [(X, true)] V W [(Y, true)] h).trans
    (Linear.homCongr k (appIso lineLetter [(X, true)] V ≪≫ whiskerRightIso (strandIso X) _)
      (appIso lineLetter W [(Y, true)] ≪≫ whiskerLeftIso _ (strandIso Y)))

theorem strandEquiv_apply {X Y : C} {V W L : List (C × Bool)}
    (h : L = (W ++ [(Y, true)]) ++ oppositeLine ([(X, true)] ++ V)) (c : 𝟙_ C ⟶ lineObj L) :
    strandEquiv k X Y V W h c = (strandIso X).inv ▷ lineObj V ≫
      splitHom [(X, true)] V W [(Y, true)] (squareHom [(X, true)] V W [(Y, true)] h c) ≫
        lineObj W ◁ (strandIso Y).hom := by
  rw [strandEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply]
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerLeftIso_hom, Category.assoc,
    splitHom]
  rfl

/-- The net on the annulus of a rectangle with one strand on each side. -/
theorem cutClass_strand {X : C} {V W L : List (C × Bool)}
    (h : L = (W ++ [(X, true)]) ++ oppositeLine ([(X, true)] ++ V)) (c : 𝟙_ C ⟶ lineObj L) :
    cutClass k [(X, true)] V W h c = TensorCat.Tube.mk k X (strandEquiv k X X V W h c) := by
  rw [strandEquiv_apply]
  exact (TensorCat.Tube.mk_conj k (strandIso X) _).symm

/-- **A morphism between the strands on the sides** of two rectangles side by side. -/
theorem exists_strandVal {X Y : C} (φ : X ⟶ Y) :
    ∃ c₀ : 𝟙_ C ⟶ lineObj ([] ++ ([(Y, true)] ++ ([] ++ [(X, false)]))),
      (∀ {V W t l : List (C × Bool)} (e : l = oppositeLine [(Y, true)])
        (hc : W ++ ([(X, true)] ++ (t ++ l)) =
          (W ++ [(X, true)]) ++ oppositeLine ([(Y, true)] ++ V))
        (h : ([] ++ W) ++ ([(X, true)] ++ ((t ++ []) ++ [(X, false)])) =
          (W ++ [(X, true)]) ++ oppositeLine ([(X, true)] ++ V))
        (c : 𝟙_ C ⟶ lineObj (W ++ ([(X, true)] ++ (t ++ l)))),
          strandEquiv k X X V W h (hGlue e c₀ c) = φ ▷ lineObj V ≫ strandEquiv k Y X V W hc c) ∧
      ∀ {V W t l : List (C × Bool)} (e : [(X, false)] = oppositeLine [(X, true)])
        (hc : W ++ ([(X, true)] ++ (t ++ l)) =
          (W ++ [(X, true)]) ++ oppositeLine ([(Y, true)] ++ V))
        (h : (W ++ []) ++ ([(Y, true)] ++ (([] ++ t) ++ l)) =
          (W ++ [(Y, true)]) ++ oppositeLine ([(Y, true)] ++ V))
        (c : 𝟙_ C ⟶ lineObj (W ++ ([(X, true)] ++ (t ++ l)))),
          strandEquiv k Y Y V W h (hGlue e c c₀) = strandEquiv k Y X V W hc c ≫ lineObj W ◁ φ := by
  have h₀ : ([] : List (C × Bool)) ++ ([(Y, true)] ++ ([] ++ [(X, false)])) =
    ([] ++ [(Y, true)]) ++ oppositeLine ([(X, true)] ++ []) := rfl
  refine ⟨(strandEquiv k X Y [] [] h₀).symm ((ρ_ X).hom ≫ φ ≫ (λ_ Y).inv), ?_⟩
  set c₀ := (strandEquiv k X Y [] [] h₀).symm ((ρ_ X).hom ≫ φ ≫ (λ_ Y).inv)
  have key : strandsHom h₀ c₀ = (strandIso X).hom ≫ φ ≫ (strandIso Y).inv := by
    have e := ((strandEquiv k X Y [] [] h₀).apply_symm_apply _).symm.trans
      (strandEquiv_apply k h₀ c₀)
    rw [strandsHom]
    generalize splitHom [(X, true)] [] [] [(Y, true)]
      (squareHom [(X, true)] [] [] [(Y, true)] h₀ c₀) = g at e ⊢
    have e' : (ρ_ X).hom ≫ φ ≫ (λ_ Y).inv = (strandIso X).inv ▷ 𝟙_ C ≫
      (g : lineObj [(X, true)] ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ lineObj [(Y, true)]) ≫ 𝟙_ C ◁ (strandIso Y).hom := e
    have e'' : (g : lineObj [(X, true)] ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ lineObj [(Y, true)]) =
        (strandIso X).hom ▷ 𝟙_ C ≫ ((ρ_ X).hom ≫ φ ≫ (λ_ Y).inv) ≫
          𝟙_ C ◁ (strandIso Y).inv := by
      rw [e']
      simp
    refine (congrArg (fun g : lineObj [(X, true)] ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ lineObj [(Y, true)] =>
      (ρ_ _).inv ≫ g ≫ (λ_ _).hom) e'').trans ?_
    simp
  constructor
  · intro V W t l e hc h c
    rw [strandEquiv_apply, strandEquiv_apply, splitHom_hGlue_left h₀ hc, key]
    simp
  · intro V W t l e hc h c
    rw [strandEquiv_apply, strandEquiv_apply, splitHom_hGlue_right h₀ hc, key]
    simp

end FurtherTheorems.AnnularNets
