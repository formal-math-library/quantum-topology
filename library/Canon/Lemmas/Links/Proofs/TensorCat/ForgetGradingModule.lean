/-
The coordinate functor of graded vector spaces is the forgetful functor.
-/
import Canon.Lemmas.TensorCat.VecG.Fibre
import Canon.Published.TensorCategory.ForgetGradingMonoidal

/-!
# The coordinate functor of graded vector spaces, with values in all modules

The coordinate functor from the `G`-graded vector spaces with associator `ω` to the modules over `k`
is the forgetful functor to the finitely generated modules, followed by their inclusion into all
modules. The comparison of the tensor products is the same, and so is the monoidal structure for the
trivial cocycle.

* `Published.Links.ForgetGradingModule.toModuleCat_eq`: the functors.
* `Published.Links.ForgetGradingModule.toModuleCatμ_eq`: the comparison of the tensor products.
* `Published.Links.ForgetGradingModule.toModuleCatCoreMonoidal_eq`: the monoidal structures.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology Published.TensorCategory

namespace Published.Links.ForgetGradingModule

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The coordinate functor `TensorCat.VecG.toModuleCat` is the forgetful functor
`Published.TensorCategory.forgetGrading`, followed by the inclusion of the finitely generated
modules into all modules. -/
theorem toModuleCat_eq :
    TensorCat.VecG.toModuleCat ω = forgetGrading k ω ⋙ (ModuleCat.isFG k).ι :=
  rfl

/-- The comparison `TensorCat.VecG.toModuleCatμ` of the tensor product of the coordinate modules of
two graded vector spaces with the coordinate module of their tensor product is the component of
`Published.TensorCategory.forgetGradingTensor`, read in the category of all modules. -/
theorem toModuleCatμ_eq (X Y : TensorCat.VecG k ω) :
    TensorCat.VecG.toModuleCatμ ω X Y =
      (ModuleCat.isFG k).ι.mapIso ((forgetGradingTensor ω).app (X, Y)) :=
  rfl

variable {ω}

/-- A 3-cocycle with all its values equal to `1` is the trivial one. -/
theorem eq_one (hω : ∀ a b c : G, ω.1 a b c = 1) : ω = 1 :=
  Subtype.ext (funext fun a => funext fun b => funext fun c => hω a b c)

/-- For the trivial cocycle the monoidal structure `TensorCat.VecG.toModuleCatCoreMonoidal` of the
coordinate functor is that of the composite of the forgetful functor, with the monoidal structure
`Published.TensorCategory.forgetGradingMonoidal`, and the inclusion of the finitely generated
modules into all modules. -/
theorem toModuleCatCoreMonoidal_eq (hω : ∀ a b c : G, ω.1 a b c = 1) :
    (TensorCat.VecG.toModuleCatCoreMonoidal hω).toMonoidal =
      letI := forgetGradingMonoidal (eq_one hω)
      inferInstanceAs (forgetGrading k ω ⋙ (ModuleCat.isFG k).ι).Monoidal := by
  refine Functor.Monoidal.ext ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact funext fun X => funext fun Y => (Category.id_comp _).symm
  · exact (Category.comp_id _).symm
  · exact funext fun X => funext fun Y => (Category.comp_id _).symm

end Published.Links.ForgetGradingModule
