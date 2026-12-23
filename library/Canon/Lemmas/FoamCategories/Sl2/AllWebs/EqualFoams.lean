/-
Equality of foams between ladders as equality of foams between webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Biequivalence

/-!
# Equal foams between ladders are equal foams between webs

* `FoamCat.Sl2.FoamZero.equal_iff_map₂_toWebs_eq`: two combinations of foams between ladders are
  equal in the sense of `FoamCat.Sl2.FoamZero.Equal` exactly if the foams between their webs are the
  same 2-morphism of `FoamCat.Sl2.AllWebs`.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {a b : FoamZeroDiagrams m} {f g : a ⟶ b}
  {ρ ρ' : cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1}

/-- **Equality of foams.** Two combinations of foams between the ladders `f` and `g` are equal
exactly if they are the same 2-morphism between the webs of `f` and `g` in the 2-category of all
enhanced webs and foams, where the sphere with three dots is zero. -/
theorem FoamZero.equal_iff_map₂_toWebs_eq (hb : b.as ≠ none) :
    FoamZero.Equal a.as f.1 g.1 ρ ρ' ↔
      (FoamZeroDiagrams.toWebs m ℤ).map₂ (cell f g ρ.1 ρ.2) =
        (FoamZeroDiagrams.toWebs m ℤ).map₂ (cell f g ρ'.1 ρ'.2) := by
  have h : Function.Bijective fun η : f ⟶ g => (FoamZeroDiagrams.toWebs m ℤ).map₂ η :=
    (InducedLinear.homEquiv _ _).symm.bijective.comp
      (AllWebs.bijective_map₂_ladderTranslation _ _ hb)
  exact cell_eq_cell_iff.symm.trans h.1.eq_iff.symm

end FoamCat.Sl2
