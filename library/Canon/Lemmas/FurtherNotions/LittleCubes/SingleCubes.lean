/-
The little cubes in their symmetric monoidal envelope.
-/
import Canon.ChainFactorization.CubeNerve
import Canon.Lemmas.FurtherTheory.CubeNerve.SingleCubes
import Canon.Lemmas.FurtherNotions.LittleCubes.Comparison

/-!
# Operadic nerves on families of single cubes

The symmetric monoidal envelope of the little `k`-cubes is the operadic nerve of unions of cubes, by
the isomorphism `ChainFactorization.cubesAsNerve k`.  On families of single cubes this isomorphism
is the one of the infinity-operad of little cubes with the operadic nerve of the simplicial operad
of rectilinear embeddings.

## Main definitions and results

* `FurtherNotions.LittleCubes.toFamilies k`: the operadic nerve as the families of single cubes in the
  envelope, with `toFamilies_app_injective`, `exists_toFamilies_eq` and `toFamilies_comp_proj`.

See more: Lurie, *Higher algebra*, 5.1.0.3 and 5.1.0.5.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology FurtherTheory
open FurtherNotions.SimplicialOperad (operadicNerve)

noncomputable section

namespace FurtherNotions.LittleCubes

/-- The isomorphism `nerveIso k` in the universe `u`. -/
def liftNerveIso (k : ℕ) :
    SSet.uliftFunctor.{u, 0}.obj (operadicNerve (operad k)) ≅ LittleCubesOperad.lift.{u} k :=
  SSet.uliftFunctor.{u, 0}.mapIso (nerveIso k)

/-- The operadic nerve of the simplicial operad of rectilinear embeddings in the envelope of the
little cubes: the restriction of the isomorphism `ChainFactorization.cubesAsNerve k` to families of
single cubes. -/
def toFamilies (k : ℕ) :
    SSet.uliftFunctor.{1, 0}.obj (operadicNerve (operad k)) ⟶ (cubeFamilies.{1} k : SSet.{1}) :=
  (liftNerveIso k).hom ≫ SingleCubes.nerveMap k ≫ (ChainFactorization.cubesAsNerve k).inv

/-- In every dimension the map from the operadic nerve to the envelope of the little cubes is
injective. -/
theorem toFamilies_app_injective {k : ℕ} (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((toFamilies k).app d) := by
  have h₁ : Function.Injective ((ChainFactorization.cubesAsNerve k).inv.app d) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  have h₂ : Function.Injective ((liftNerveIso.{1} k).hom.app d) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  exact h₁.comp ((SingleCubes.nerveMap_app_injective d).comp h₂)

/-- The image consists of the simplices all of whose vertices are families of single cubes. -/
theorem exists_toFamilies_eq {k : ℕ} {d : SimplexCategoryᵒᵖ}
    (S : (cubeFamilies.{1} k : SSet.{1}).obj d) :
    (∃ x, (toFamilies k).app d x = S) ↔ ∀ i c, (S.1.obj i).piece c = Sum.inl 1 := by
  have h₁ : Function.Bijective ((ChainFactorization.cubesAsNerve k).inv.app d) :=
    (isIso_iff_bijective _).1 inferInstance
  have h₂ : Function.Surjective ((liftNerveIso.{1} k).hom.app d) :=
    ((isIso_iff_bijective _).1 inferInstance).2
  obtain ⟨T, rfl⟩ := h₁.2 S
  refine Iff.trans ⟨?_, ?_⟩ ((SingleCubes.exists_nerveMap_eq T).trans ?_)
  · rintro ⟨x, hx⟩
    exact ⟨_, h₁.1 hx⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := h₂ x
    exact ⟨y, rfl⟩
  · exact forall₂_congr fun i c => ⟨fun h => congrArg Sum.inl h, fun h => Sum.inl.inj h⟩

/-- It lies over the nerve of pointed finite sets. -/
theorem toFamilies_comp_proj (k : ℕ) :
    toFamilies k ≫ cubeFamilies.proj.{1} k =
      (liftNerveIso k).hom ≫ LittleCubesOperad.liftProj.{1} k := by
  have h : (ChainFactorization.cubesAsNerve k).inv ≫ cubeFamilies.proj.{1} k =
      OperadicNerve.proj _ _ := CubeUnions.iso_inv_comp_proj k
  rw [toFamilies, Category.assoc, Category.assoc, h, SingleCubes.nerveMap_comp_proj]

end FurtherNotions.LittleCubes
