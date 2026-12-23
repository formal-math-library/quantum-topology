/-
The start of a visit at a fusion vertex joined to the moves of its point.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitPoints
import Canon.Lemmas.LatticeConjectures.Modular.PointLegs

/-!
# The start of a visit at a fusion vertex

Bringing in the end that runs against the string is the open vertex of the entry alone, for any
way of writing the bundles as words of points, given by equations.

## Main results

* `LatticeConjectures.Modular.endVertex_pointEnter_fst`,
  `LatticeConjectures.Modular.endVertex_pointEnter_snd`,
  `LatticeConjectures.Modular.endVertex_pointEnter_root`.
-/

open CategoryTheory MonoidalCategory FusionTheory FusionTheory.SplittingVertex BraidSlide

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ τ : α → α}

variable (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hτ : ∀ a, pt (τ a) = opposite (pt a))
  (B : T.Braiding) [DecidableEq α] (hτi : Function.Involutive τ) {x x' z : α} {s : M}
  (hz : pt z = (s, false)) (t : Bool) {R F S : Bool → List α} {C : Fin 3 → List α}

variable (hzx : τ z = x) (hC : C = fun _ => []) (A X : T.Obj)

include hzx hC in
/-- The end brought in at the first leg. -/
theorem endVertex_pointEnter_fst (hx : pt x = (s, true)) (hR : R = fun _ => [])
    (hF : F = singleWords t x) (hS : S = fun _ => []) {er : 𝟙_ T.Obj ⟶ wordBundle T pt R}
    {ef : simpleObj T s ⟶ wordBundle T pt F} {es : 𝟙_ T.Obj ⟶ wordBundle T pt S}
    (her : er ≫ eqToHom (congrArg (wordBundle T pt) hR) = emptyBundle pt rfl)
    (hef : ef ≫ eqToHom (congrArg (wordBundle T pt) hF) =
      (pointEq hx).inv ≫ (singleBundle T pt x t).hom)
    (hes : es ≫ eqToHom (congrArg (wordBundle T pt) hS) = emptyBundle pt rfl) :
    letI := B.braidedCategory
    pointEnter s .fst A X ≫ insMap (simpleObj T (T.dual s)) (ef ▷ A) (es ▷ X) 0 =
      er ▷ (A ⊗ X) ≫ capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
        (place t (simpleObj T (T.dual s)) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom :=
  cupInsert_endVertex_fst hσ hτ B hz t hzx hC A X hx hR hF hS her hef hes

include hzx hC in
/-- The end brought in at the second leg. -/
theorem endVertex_pointEnter_snd (hx : pt x = (s, true)) (hR : R = fun _ => [])
    (hF : F = fun _ => []) (hS : S = singleWords t x) {er : 𝟙_ T.Obj ⟶ wordBundle T pt R}
    {ef : 𝟙_ T.Obj ⟶ wordBundle T pt F} {es : simpleObj T s ⟶ wordBundle T pt S}
    (her : er ≫ eqToHom (congrArg (wordBundle T pt) hR) = emptyBundle pt rfl)
    (hef : ef ≫ eqToHom (congrArg (wordBundle T pt) hF) = emptyBundle pt rfl)
    (hes : es ≫ eqToHom (congrArg (wordBundle T pt) hS) =
      (pointEq hx).inv ≫ (singleBundle T pt x t).hom) :
    letI := B.braidedCategory
    pointEnter s .snd A X ≫ insMap (simpleObj T (T.dual s)) (ef ▷ A) (es ▷ X) 1 =
      er ▷ (A ⊗ X) ≫ capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
        (place t (simpleObj T (T.dual s)) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 1).hom :=
  cupInsert_endVertex_snd hσ hτ B hz t hzx hC A X hx hR hF hS her hef hes

include hzx hC in
/-- The end brought in from the root: with the twist of a start on the root. -/
theorem endVertex_pointEnter_root (hxx : σ x' = x) (hx' : pt x' = (s, false))
    (hR : R = singleWords t x') (hF : F = fun _ => []) (hS : S = fun _ => [])
    {er : simpleObj T (T.dual s) ⟶ wordBundle T pt R} {ef : 𝟙_ T.Obj ⟶ wordBundle T pt F}
    {es : 𝟙_ T.Obj ⟶ wordBundle T pt S}
    (her : er ≫ eqToHom (congrArg (wordBundle T pt) hR) =
      (pointEq hx').inv ≫ (singleBundle T pt x' t).hom)
    (hef : ef ≫ eqToHom (congrArg (wordBundle T pt) hF) = emptyBundle pt rfl)
    (hes : es ≫ eqToHom (congrArg (wordBundle T pt) hS) = emptyBundle pt rfl) {c : ℂ}
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z)))) :
    letI := B.braidedCategory
    c • (pointEnter s .root A X ≫ insMap (simpleObj T (T.dual s)) (ef ▷ A) (es ▷ X) 0) =
      er ▷ (A ⊗ X) ≫ capRoot hσ B R (endVertex hσ hτ B ⟨R, F, S, C⟩ hz t A X) ≫
        (place t (simpleObj T (T.dual s)) [wordBundle T pt F ⊗ A, wordBundle T pt S ⊗ X] 0).hom :=
  insert_endVertex_root hσ hτ B hτi hz t hzx hC A X hxx hx' hR hF hS her hef hes hc

end LatticeConjectures.Modular
