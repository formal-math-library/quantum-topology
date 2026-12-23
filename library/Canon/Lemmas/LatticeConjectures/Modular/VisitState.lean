/-
An open vertex of words while the end of a visit runs through it.
-/
import Canon.Lemmas.LatticeConjectures.Modular.PointCorner
import Canon.Lemmas.LatticeConjectures.Modular.VisitSheet

/-!
# An open vertex of words with the end of a visit

Between the entry of a visit and its exit the points that have been passed are the points of six
words and the end stands in front of the legs in the sheet of the chord that it runs along.  The
cups of that sheet have the partner of the end among them, those of the other sheet are complete.

## Main definitions

* `LatticeConjectures.Modular.endIso`: the end as the string in its sheet.
* `LatticeConjectures.Modular.sheetState`, `LatticeConjectures.Modular.endVertex`: the cups of
  both sheets and the open vertex with the end.
* `LatticeConjectures.Modular.capRoot`: the root side capped with the bundle of the root edge.
* `LatticeConjectures.Modular.singleBundle`: one point as a bundle.

## Main results

* `LatticeConjectures.Modular.wordFamily_eq_capRoot`, `LatticeConjectures.Modular.capRoot_comp`.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ τ : α → α}

variable (T pt) in
/-- An end as a word of the two sheets. -/
noncomputable def endPair (z : α) : Bool → T.Obj × T.Obj
  | true => (𝟙_ T.Obj, pointObj T (pt z))
  | false => (pointObj T (pt z), 𝟙_ T.Obj)

/-- An end as a string with a given label and direction, in either sheet. -/
noncomputable def endIso {z : α} {p : M × Bool} (hz : pt z = p) :
    ∀ t : Bool, (tensor T.Obj).obj (endPair T pt z t) ≅ pointObj T p
  | true => λ_ _ ≪≫ pointEq hz
  | false => ρ_ _ ≪≫ pointEq hz

/-- The words with one point, in the sheet `t`. -/
def singleWords (t : Bool) (x : α) (top : Bool) : List α :=
  bif top == t then [x] else []

variable (T pt) in
/-- One point as a bundle. -/
noncomputable def singleBundle (x : α) :
    ∀ t : Bool, pointObj T (pt x) ≅ wordBundle T pt (singleWords t x)
  | true => (ρ_ _).symm ≪≫ (λ_ _).symm
  | false => (ρ_ _).symm ≪≫ (ρ_ _).symm

variable (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hτ : ∀ a, pt (τ a) = opposite (pt a))
  (B : T.Braiding) (W : VertexWords α)

/-- The cups of the two sheets of six words with the end `z` in the sheet `t`. -/
noncomputable def sheetState [DecidableEq α] (z : α) : ∀ t : Bool,
    𝟙_ (T.Obj × T.Obj) ⟶ pointsPair T pt (fun top => ((W.root top).map σ).reverse) ⊗
      (endPair T pt z t ⊗ (pointsPair T pt (W.cornerIn σ 0) ⊗ (pointsPair T pt W.fst ⊗
        (pointsPair T pt (W.cornerIn σ 1) ⊗ (pointsPair T pt W.snd ⊗
          pointsPair T pt (W.cornerIn σ 2))))))
  | true =>
    letI := B.braidedCategory
    ((closedSheet hτ (W.word σ false) (sixIso _ _ _ _ _ _ _),
      openSheet hτ z (W.word σ true) (sixIso _ _ _ _ _ _ _)) :
        ((𝟙_ T.Obj, 𝟙_ T.Obj) : T.Obj × T.Obj) ⟶ (_, _))
  | false =>
    letI := B.braidedCategory
    (((letI := reverseBraiding T.Obj; openSheet hτ z (W.word σ false) (sixIso _ _ _ _ _ _ _)),
      closedSheet hτ (W.word σ true) (sixIso _ _ _ _ _ _ _)) :
        ((𝟙_ T.Obj, 𝟙_ T.Obj) : T.Obj × T.Obj) ⟶ (_, _))

/-- The open vertex of six words with the end `z` in the sheet `t` in front of the legs. -/
noncomputable def endVertex [DecidableEq α] {z : α} {p : M × Bool} (hz : pt z = p) (t : Bool)
    (a b : T.Obj) :
    letI := B.braidedCategory
    a ⊗ b ⟶ (tensor T.Obj).obj (pointsPair T pt (fun top => ((W.root top).map σ).reverse)) ⊗
      (pointObj T p ⊗ ((wordBundle T pt W.fst ⊗ a) ⊗
        ((wordBundle T pt W.snd ⊗ b) ⊗ 𝟙_ T.Obj))) :=
  letI := B.braidedCategory
  frontVertex (K₀ := pointsPair T pt (W.cornerIn σ 0)) (A := pointsPair T pt W.fst)
    (K₁ := pointsPair T pt (W.cornerIn σ 1)) (B := pointsPair T pt W.snd)
    (K₂ := pointsPair T pt (W.cornerIn σ 2)) (endIso hz t) (sheetState (σ := σ) hτ B W z t)
    (rimCap hσ B (W.corner 0)) (rimCap hσ B (W.corner 1)) (rimCap hσ B (W.corner 2)) a b

/-- The root side of a vertex capped with the bundle of the root edge. -/
noncomputable def capRoot (w : Bool → List α) {X Y : T.Obj}
    (f : letI := B.braidedCategory
      X ⟶ (tensor T.Obj).obj (pointsPair T pt (fun top => ((w top).map σ).reverse)) ⊗ Y) :
    wordBundle T pt w ⊗ X ⟶ Y :=
  letI := B.braidedCategory
  wordBundle T pt w ◁ f ≫ (α_ _ _ _).inv ≫ bundleCap hσ B w ▷ Y ≫ (λ_ Y).hom

/-- What is done behind the root side is done after capping it. -/
theorem capRoot_comp (w : Bool → List α) {X Y Y' : T.Obj}
    (f : letI := B.braidedCategory
      X ⟶ (tensor T.Obj).obj (pointsPair T pt (fun top => ((w top).map σ).reverse)) ⊗ Y)
    (g : Y ⟶ Y') :
    capRoot hσ B w f ≫ g = capRoot hσ B w (f ≫ (_ ◁ g)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ {U V : T.Obj} (e : U ⊗ V ⟶ 𝟙_ T.Obj) (f : X ⟶ V ⊗ Y),
      (U ◁ f ≫ (α_ _ _ _).inv ≫ e ▷ Y ≫ (λ_ Y).hom) ≫ g =
        U ◁ (f ≫ V ◁ g) ≫ (α_ _ _ _).inv ≫ e ▷ Y' ≫ (λ_ Y').hom := fun e f => by
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  exact key _ f

/-- The open vertex of six words is capped at its root side. -/
theorem wordFamily_eq_capRoot (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B W).app a b = capRoot hσ B W.root (openVertex
      (R := pointsPair T pt fun top => ((W.root top).map σ).reverse)
      (K₀ := pointsPair T pt (W.cornerIn σ 0)) (A := pointsPair T pt W.fst)
      (K₁ := pointsPair T pt (W.cornerIn σ 1)) (B := pointsPair T pt W.snd)
      (K₂ := pointsPair T pt (W.cornerIn σ 2))
      (((wordCups hτ (W.word σ false) ≫ sixSplit _ _ _ _ _ _ _,
        wordCups hτ (W.word σ true) ≫ sixSplit _ _ _ _ _ _ _)) :
          ((𝟙_ T.Obj, 𝟙_ T.Obj) : T.Obj × T.Obj) ⟶ (_, _))
      (rimCap hσ B (W.corner 0)) (rimCap hσ B (W.corner 1)) (rimCap hσ B (W.corner 2)) a b) :=
  rfl

end LatticeConjectures.Modular
