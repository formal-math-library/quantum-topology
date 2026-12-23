/-
Pushes of a point into a part of a word read in parts.
-/
import Canon.Lemmas.LatticeConjectures.Modular.InsertPush
import Canon.Lemmas.LatticeConjectures.Modular.MarkedCorner

/-!
# Pushes into a part of a word read in parts

A word read as the product of several parts: a point that passes the parts before one of them and
is put in its place there is inserted into the whole word.  The two steps below nest, one for each
part passed and one for the part it goes into.

## Main results

* `LatticeConjectures.Modular.IsShuffle.pastPart`, `LatticeConjectures.Modular.IsShuffle.intoPart`.
* `LatticeConjectures.Modular.pushPast_conj`: the outermost step as a push.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {obj : α → C}

/-- A push past a part, the parts read by isomorphisms. -/
theorem pushPast_conj {Y W W₁ R V V' : C} (a : W ≅ R ⊗ V) (h : Y ⊗ V ⟶ V') (b : W₁ ≅ R ⊗ V') :
    Y ◁ a.hom ≫ pushPast (Iso.refl _) h (Iso.refl _) ≫ b.inv = pushPast a h b := by
  simp [pushPast]

omit [BraidedCategory C] in
/-- A push into a part, the parts read by isomorphisms. -/
theorem pushInto_conj {Y W W₁ R R' V : C} (a : W ≅ R ⊗ V) (h : Y ⊗ R ⟶ R') (b : W₁ ≅ R' ⊗ V) :
    Y ◁ a.hom ≫ pushInto (Iso.refl _) h (Iso.refl _) ≫ b.inv = pushInto a h b := by
  simp [pushInto]

/-- A point inserted into the rest of a word, read in parts, goes past the part before. -/
theorem IsShuffle.pastPart {k : α} {v v' : List α} {U U' : C} {φ : wordObj obj v ≅ U}
    {φ' : wordObj obj v' ≅ U'} {h : obj k ⊗ U ⟶ U'}
    (s : IsShuffle obj [k] v v' ((ρ_ (obj k)).hom ▷ wordObj obj v ≫ obj k ◁ φ.hom ≫ h ≫ φ'.inv))
    (P : List α) :
    IsShuffle obj [k] (P ++ v) (P ++ v') ((ρ_ (obj k)).hom ▷ wordObj obj (P ++ v) ≫
      obj k ◁ (appendIso obj P v ≪≫ whiskerLeftIso _ φ).hom ≫
        Modular.pushPast (Iso.refl _) h (Iso.refl _) ≫
          (appendIso obj P v' ≪≫ whiskerLeftIso _ φ').inv) := by
  rw [pushPast_conj, pushPast_trans]
  exact s.pushPast P

/-- A point inserted into a part at the front, the rest read in parts. -/
theorem IsShuffle.intoPart {k : α} {v v' : List α} {m : obj k ⊗ wordObj obj v ⟶ wordObj obj v'}
    (s : IsShuffle obj [k] v v' ((ρ_ (obj k)).hom ▷ wordObj obj v ≫ m)) (S : List α) {U : C}
    (ψ : wordObj obj S ≅ U) :
    IsShuffle obj [k] (v ++ S) (v' ++ S) ((ρ_ (obj k)).hom ▷ wordObj obj (v ++ S) ≫
      obj k ◁ (appendIso obj v S ≪≫ whiskerLeftIso _ ψ).hom ≫
        Modular.pushInto (Iso.refl _) m (Iso.refl _) ≫
          (appendIso obj v' S ≪≫ whiskerLeftIso _ ψ).inv) := by
  rw [pushInto_conj, pushInto_trans]
  exact s.pushInto S

end LatticeConjectures.Modular
