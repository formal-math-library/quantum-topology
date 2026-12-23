/-
The linear category of the webs that leave one sequence of labels.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Congruence
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The category of webs out of a sequence

All words of webs out of a fixed sequence `o`, whether or not they fit, are the objects of a
linear category; the morphisms are the foams between them modulo the relations. A word that does
not fit is a zero object.

* `FoamCat.WebsFrom`: the category; `FoamCat.WebsFrom.hom`: the class of a foam.
* `FoamCat.WebsFrom.hom_eq_hom_iff`: two classes agree exactly when the foams are `FoamEq`.
-/

universe u

open CategoryTheory PresentedBicategory

namespace FoamCat

/-- A word of webs, regarded as starting at the sequence `o`. -/
structure WebsFrom (k : Type u) [CommRing k] (n : ℕ) (o : Option (List ℕ)) : Type where
  /-- The word. -/
  word : List WebStep

variable {k : Type u} [CommRing k] {n : ℕ} {o : Option (List ℕ)}

namespace WebsFrom

/-- Foams up to the relations are the morphisms between words. -/
noncomputable instance : Category.{u} (WebsFrom k n o) where
  Hom x y := Hom₂ k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n) o x.word y.word
  id x := Hom₂.one _ o x.word
  comp f g := Hom₂.comp f g
  id_comp := Hom₂.one_comp
  comp_id := Hom₂.comp_one
  assoc := Hom₂.comp_assoc

/-- The morphisms between two words form a group. -/
noncomputable instance : Preadditive (WebsFrom k n o) where
  homGroup x y := Hom₂.addCommGroup k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
    (foamRel k n) o x.word y.word
  add_comp _ _ _ := Hom₂.add_comp
  comp_add _ _ _ := Hom₂.comp_add

/-- The morphisms between two words form a module over the ring of scalars. -/
noncomputable instance : Linear k (WebsFrom k n o) where
  homModule x y := Hom₂.module k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
    (foamRel k n) o x.word y.word
  smul_comp _ _ _ := Hom₂.smul_comp
  comp_smul _ _ _ f r g := Hom₂.comp_smul r f g

variable {x y z : WebsFrom k n o}

/-- The class of a foam between two words. -/
noncomputable def hom (m : FoamCell k) (hm : m ∈ foamCells k n o x.word y.word) : x ⟶ y :=
  Hom₂.mk _ m hm

/-- Two classes agree exactly when the foams differ by a relation. -/
theorem hom_eq_hom_iff {m m' : FoamCell k} {hm : m ∈ foamCells k n o x.word y.word}
    {hm' : m' ∈ foamCells k n o x.word y.word} :
    hom m hm = hom m' hm' ↔ FoamEq k n o x.word y.word m m' :=
  Hom₂.mk_eq_mk_iff

/-- A class is zero exactly when the foam is a relation. -/
theorem hom_eq_zero_iff {m : FoamCell k} {hm : m ∈ foamCells k n o x.word y.word} :
    hom m hm = 0 ↔ FoamEq k n o x.word y.word m 0 := by
  rw [FoamEq, sub_zero]
  exact Hom₂.mk_eq_zero_iff

/-- Every morphism is the class of a foam. -/
theorem exists_hom (f : x ⟶ y) : ∃ m hm, f = hom m hm :=
  Hom₂.exists_mk f

/-- The identity is the class of the empty diagram. -/
theorem id_eq_hom : 𝟙 x = hom 1 (one_mem_cells o x.word) :=
  rfl

/-- Composites are classes of products. -/
theorem hom_comp_hom {m m' : FoamCell k} (hm : m ∈ foamCells k n o x.word y.word)
    (hm' : m' ∈ foamCells k n o y.word z.word) :
    hom m hm ≫ hom m' hm' = hom (m * m') (mul_mem_cells hm hm') :=
  rfl

/-- Multiples are classes of multiples. -/
theorem smul_hom (c : k) {m : FoamCell k} (hm : m ∈ foamCells k n o x.word y.word) :
    c • hom m hm = hom (c • m) (Submodule.smul_mem _ c hm) :=
  rfl

end WebsFrom

end FoamCat
