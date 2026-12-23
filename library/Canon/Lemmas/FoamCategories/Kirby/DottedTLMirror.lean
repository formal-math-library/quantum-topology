/-
The mirror image of the shifted dotted Temperley–Lieb category.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLLift

/-!
# The mirror image of diagrams

Reading the strands from the right exchanges the strands on the two sides of every generator, and
respects the relations of the dotted Temperley–Lieb category.

## Main definitions

* `FoamCat.ShiftedDottedTL.flipMap`: a morphism, or its mirror image.

## Main results

* `FoamCat.ShiftedDottedTL.flipMap_gen`: the image of a generator.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.ShiftedDottedTL

variable {k : Type} [CommRing k]

/-- The generators with the strands on their two sides exchanged. -/
abbrev mirrorValues (R : Type) [CommRing R] : DottedTLValues R (ShiftedDottedTL R) where
  obj t n := obj R t n
  gen g t s a b n m hn hm hd :=
    gen g b a (by omega) (by omega) hd.symm
  interchange g g' p q r t s s' u n m m' l h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ _ _ _ :=
    Subtype.ext <| Eq.symm <| DottedTL.gen_interchange g' g (a := r) (b := p + g.dom + q)
      (a' := q + g'.cod + r) (b' := p) (c := q + g'.dom + r) (d := p) (c' := r)
      (d' := p + g.cod + q) q p (by omega) (by omega) rfl (by omega) rfl rfl
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  zigzag t a b n m h₁ h₂ h₃ h₄ :=
    Subtype.ext <| DottedTL.cup_cap_right (a := 1 + b) (b := a) (c := b) (d := a + 1)
      (Nat.add_comm 1 b) rfl (by omega) (by omega) (by omega) (by omega)
  zigzag' t a b n m h₁ h₂ h₃ h₄ :=
    Subtype.ext <| DottedTL.cup_cap_left (a := b) (b := a + 1) (c := 1 + b) (d := a)
      (Nat.add_comm 1 b) rfl (by omega) (by omega) (by omega) (by omega)
  dotCap t s a b n m h₁ h₁' h₂ h₂' h₃ h₄ _ :=
    Subtype.ext <| Eq.symm <| DottedTL.dot_slide_cap (a := b) (b := a) (a₁ := b) (b₁ := a + 1)
      (a₂ := 1 + b) (b₂ := a) rfl rfl (Nat.add_comm 1 b) rfl
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dotCup t s a b n m h₁ h₁' h₂ h₂' h₃ h₄ _ :=
    Subtype.ext <| Eq.symm <| DottedTL.dot_slide_cup (a := b) (b := a) (a₁ := b) (b₁ := a + 1)
      (a₂ := 1 + b) (b₂ := a) rfl rfl (Nat.add_comm 1 b) rfl
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  circle t a b n m h₁ h₂ h₃ h₄ :=
    Subtype.ext <| DottedTL.cup_cap_self (a := b) (b := a) (c := b) (d := a) rfl rfl
      (by omega) (by omega) (by omega) (by omega)
  dotSq t s u a b n h₁ h₂ _ _ :=
    Subtype.ext <| DottedTL.dot_dot_self (a := b) (b := a) (by omega) (by omega)
  neck t s a b n m h₁ h₁' h₂ h₂' h₃ h₄ h₅ h₆ _ := by
    refine Subtype.ext ?_
    have hn := DottedTL.neck_cut (k := R) (a := b) (b := a) (a₁ := b) (b₁ := a + 1) (a₂ := 1 + b)
      (b₂ := a) (n := n) (m := m) rfl rfl (Nat.add_comm 1 b) rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hs := DottedTL.dot_slide_cap (k := R) (a := b) (b := a) (a₁ := b) (b₁ := a + 1)
      (a₂ := 1 + b) (b₂ := a) (n := n) (m := m) rfl rfl (Nat.add_comm 1 b) rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hs' := DottedTL.dot_slide_cup (k := R) (a := b) (b := a) (a₁ := b) (b₁ := a + 1)
      (a₂ := 1 + b) (b₂ := a) (n := m) (m := n) rfl rfl (Nat.add_comm 1 b) rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [reassoc_of% hs, hs', add_comm] at hn
    exact hn

/-- The mirror image has the same objects. -/
theorem mirror_obj (t : ℤ) (n : ℕ) : (mirrorValues k).lift.obj (obj k t n) = obj k t n :=
  (mirrorValues k).lift_obj t n

/-- A morphism, or its mirror image if `mirror` is true. -/
def flipMap {t s : ℤ} {n m : ℕ} (mirror : Bool) (f : obj k t n ⟶ obj k s m) :
    obj k t n ⟶ obj k s m :=
  bif mirror then eqToHom (mirror_obj t n).symm ≫ (mirrorValues k).lift.map f ≫
    eqToHom (mirror_obj s m) else f

/-- The image of the identity. -/
@[simp]
theorem flipMap_id (mirror : Bool) (t : ℤ) (n : ℕ) : flipMap mirror (𝟙 (obj k t n)) = 𝟙 _ := by
  cases mirror <;> simp [flipMap]

/-- The image of a composite. -/
theorem flipMap_comp {t s u : ℤ} {n m p : ℕ} (mirror : Bool) (f : obj k t n ⟶ obj k s m)
    (g : obj k s m ⟶ obj k u p) :
    flipMap mirror (f ≫ g) = flipMap mirror f ≫ flipMap mirror g := by
  cases mirror <;> simp [flipMap]

/-- The image of a generator has the strands on its two sides exchanged. -/
theorem flipMap_gen {t s : ℤ} {n m : ℕ} (mirror : Bool) (g : DottedTLGen) {a b a' b' : ℕ}
    (ha : a' = bif mirror then b else a) (hb : b' = bif mirror then a else b)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - s)
    (hn' : a' + g.dom + b' = n) (hm' : a' + g.cod + b' = m) :
    flipMap mirror (gen (k := k) g a b hn hm hd) = gen g a' b' hn' hm' hd := by
  cases mirror <;> subst ha hb
  · rfl
  · simp only [flipMap, cond_true, DottedTLValues.lift_map_gen, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]

end FoamCat.ShiftedDottedTL

end
