/-
Bimodule transformations between semisimple bimodule categories in both directions.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.Bimodule
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Non-zero transformations go both ways

Bimodule transformations between functors of semisimple bimodule categories over separable tensor
categories are von Neumann regular, so two different ones from `F` to `G` give two different ones
from `G` to `F`.

* `FusionFieldTheory.Dualizable.nontrivial_bimodule_hom_symm`.
-/

open CategoryTheory TensorCat

namespace FusionFieldTheory.Dualizable

universe w v

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v + 1} k} {M N : FinBimodCat k C D}

/-- Two different bimodule transformations one way give two different ones back. -/
theorem nontrivial_bimodule_hom_symm (hC : IsSeparable k C.carrier) (hD : IsSeparable k D.carrier)
    [IsSemisimple M.carrier] [IsSemisimple N.carrier] {F G : M ⟶ N} (h : Nontrivial (F ⟶ G)) :
    Nontrivial (G ⟶ F) := by
  obtain ⟨f, hf⟩ := exists_ne (0 : F ⟶ G)
  obtain ⟨g, hg⟩ := exists_bimodule_regular hC hD f
  refine nontrivial_of_ne g 0 fun h0 => hf ?_
  rw [← hg, h0, Limits.zero_comp, Limits.comp_zero]

end FusionFieldTheory.Dualizable
