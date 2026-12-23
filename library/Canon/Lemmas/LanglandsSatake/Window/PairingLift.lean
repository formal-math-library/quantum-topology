import Canon.Lemmas.LanglandsSatake.Window.Pairing

/-!
# Maps to the products given by classes

Let the classes of a pairing of windows be represented by products.  A class gives a map to the
product: an isomorphism when the class is universal, and natural or associated maps when the classes
are.

## Main results

* `LanglandsSatake.Window.Pairing.Universal.isIso_lift`,
  `LanglandsSatake.Window.Pairing.Universal.comp_lift`,
  `LanglandsSatake.Window.Pairing.Universal.comp_lift_comp_wl`
-/

noncomputable section

universe w v u

open CategoryTheory

namespace LanglandsSatake.Window.Pairing.Universal

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] {Q : Pairing.{w} S} (U : Q.Universal)
  {a b c d : ℕ}

/-- The map to the representing object given by a universal class is an isomorphism. -/
theorem isIso_lift {Z : S a c} {X : S b c} {Y : S a b} {p : Q.Two Z X Y}
    (hp : ∀ Z', Function.Bijective fun f : Z' ⟶ Z => Q.pre f p) : IsIso (U.lift p) := by
  obtain ⟨g, hg⟩ := (hp _).2 (U.class' X Y)
  dsimp only at hg
  refine ⟨g, (hp Z).1 ?_, (U.bijective X Y _).1 ?_⟩ <;> dsimp only
  · rw [Q.pre_comp, hg, U.pre_lift, Q.pre_id]
  · rw [Q.pre_comp, U.pre_lift, hg, Q.pre_id]

/-- The maps to the representing objects given by natural classes are natural. -/
theorem comp_lift {Z Z' : S a c} {X X' : S b c} {Y Y' : S a b} {p : Q.Two Z X Y}
    {p' : Q.Two Z' X' Y'} {t : Z ⟶ Z'} {s : X ⟶ X'} {r : Y ⟶ Y'}
    (h : Q.pre t p' = Q.postR r (Q.postL s p)) :
    t ≫ U.lift p' = U.lift p ≫ U.product.wr s Y ≫ U.product.wl X' r := by
  refine (U.bijective X' Y' Z).1 ?_
  change Q.pre (t ≫ U.lift p') _ = Q.pre (U.lift p ≫ U.mapL s Y ≫ U.mapR X' r) _
  rw [Q.pre_comp, U.pre_lift, h, Q.pre_comp, Q.pre_comp, U.pre_lift, Q.pre_postR, U.pre_lift,
    Q.pre_postR, Q.pre_postL, U.pre_lift]

/-- The maps to the representing objects given by associated classes are associated. -/
theorem comp_lift_comp_wl {A : S c d} {B : S b c} {C : S a b} {T : S b d} {T' : S a c}
    {Z Z' : S a d} {q : Q.Two T A B} {q' : Q.Two T' B C} {p : Q.Two Z T C} {p' : Q.Two Z' A T'}
    {f : Z ⟶ Z'}
    (h : Q.compL p q = Q.pre₃ f (Q.compR p' q')) :
    f ≫ U.lift p' ≫ U.product.wl A (U.lift q') =
      U.lift p ≫ U.product.wr (U.lift q) C ≫ (U.product.assoc a b c d A B C).hom := by
  refine U.injective_compR A B C Z ?_
  change Q.pre₃ (f ≫ U.lift p' ≫ U.mapR A (U.lift q')) _ =
    Q.pre₃ (U.lift p ≫ U.mapL (U.lift q) C ≫ (U.assoc A B C).hom) _
  rw [Q.pre₃_comp, Q.pre₃_comp, Q.pre₃_comp, Q.pre₃_comp, U.pre₃_assoc, ← Q.compL_pre, U.pre_lift,
    Q.compL_postL, U.pre_lift, ← Q.compL_pre, U.pre_lift, ← Q.compR_pre (U.mapR A (U.lift q')),
    U.pre_lift, Q.compR_postR, U.pre_lift, ← Q.compR_pre, U.pre_lift, h]

end LanglandsSatake.Window.Pairing.Universal

end
