import Canon.Lemmas.Subfactor.InnerProductBimoduleCat
import Canon.Published2.HilbertBimodule

/-!
# Bimodules with inner products

The proofs about even parts use the category of the bimodules of a class that are equipped with an
inner product with a finite frame. It is the official category of Hilbert bimodules of finite type.

## Main definitions and results

* `Published2.Links.Subfactor.formBimodEquivalence`: the equivalence of the two categories.
* `Published2.Links.Subfactor.formBimodEquivalence_comp_forget`: the forgetful functors agree.
-/

open CategoryTheory Subfactor

universe u

namespace Published2.Links.Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] (K : ObjectProperty (BimodCatB ℂ A))

/-- For every class `K` of bimodules, the category of the bimodules of `K` with inner products is
equivalent to the official one; the equivalence is bijective on objects and keeps the bimodule, the
inner product and the maps. -/
def formBimodEquivalence : FormBimod K ≌ HilbertBimodule fun X => K (X : BimodCatB ℂ A) where
  functor :=
    { obj X := ⟨X.obj.obj, X.obj.property, X.form⟩
      map f := InducedCategory.homMk f.hom.hom }
  inverse :=
    { obj X := ⟨⟨X.bimodule, X.property⟩, X.form⟩
      map f := InducedCategory.homMk (ObjectProperty.homMk f.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The forgetful functors to bimodules agree. -/
theorem formBimodEquivalence_comp_forget :
    (formBimodEquivalence K).functor ⋙ HilbertBimodule.forget (fun X => K (X : BimodCatB ℂ A)) =
      FormBimod.forget K ⋙ K.ι :=
  rfl

end Published2.Links.Subfactor
