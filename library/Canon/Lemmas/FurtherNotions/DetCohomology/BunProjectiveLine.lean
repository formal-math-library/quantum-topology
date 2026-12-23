import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PerfectTwist
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.TorsorOfLine
import Canon.Lemmas.FurtherNotions.DetCohomology.ProjectiveLine

/-!
# Determinants of cohomology of families of bundles on the projective line

Every line bundle on `ℙ¹ × S` is the line of a family of bundles of the multiplicative group. For
the inverse image of a line bundle `N` of the base the determinants of cohomology with twists `O`,
`O(-1)` and `O(-2)` are `N`, `O` and the dual of `N`.

## Main statements

* `FurtherNotions.exists_detCohomologyModule_projectiveLine`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry ClassicalLanglands
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open AlgebraicGeometry.DetCohomology (isInvertible_idealModule_point)

namespace FurtherNotions

open Scheme (LineClass)

/-- For every line bundle `N` of a base there is a family of bundles of the multiplicative group on
the projective line, with line the inverse image of `N`, whose determinants of cohomology with
twists `O`, `O(-1)` and `O(-2)` are `N`, `O` and the dual of `N`. -/
theorem exists_detCohomologyModule_projectiveLine {k : Type u} [Field k] [IsAlgClosed k]
    {S : Over (Spec (.of k))} {N : S.left.Modules} (hN : N.IsInvertible)
    {y : Spec (.of k) ⟶ (projectiveLine k).left} (hy : y ≫ (projectiveLine k).hom = 𝟙 _) :
    ∃ F : SchemeTorsor (multiplicativeGroup k) (projectiveLine k ⊗ S),
      Nonempty (F.associatedBundle (FDComod.character k (1 : ℤ)) ≅
        (Scheme.Modules.pullback (pullback.snd (projectiveLine k).hom S.hom)).obj N) ∧
      Nonempty ((Bun.detCohomologyModule (FDComod.character k (1 : ℤ))
        (Scheme.Modules.structureModule (projectiveLine k).left)).obj ⟨S, F⟩ ≅ N) ∧
      Nonempty ((Bun.detCohomologyModule (FDComod.character k (1 : ℤ))
        (Scheme.Modules.idealModule y)).obj ⟨S, F⟩ ≅ Scheme.Modules.structureModule S.left) ∧
      Nonempty ((Bun.detCohomologyModule (FDComod.character k (1 : ℤ)) (Scheme.Modules.tensorObj
        (Scheme.Modules.idealModule y) (Scheme.Modules.idealModule y))).obj ⟨S, F⟩ ≅
          Scheme.Modules.dual N) := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  obtain ⟨F, ⟨e⟩⟩ := SchemeTorsor.exists_characterLine_iso (k := k) (Y := projectiveLine k ⊗ S)
    (hN.pullback (pullback.snd (projectiveLine k).hom S.hom))
  have hI := isInvertible_idealModule_point hy
  have hO := Scheme.Modules.isInvertible_unit (projectiveLine k).left
  have obj := fun {L : (projectiveLine k).left.Modules} (hL : L.IsInvertible) =>
    (Bun.isPerfectTwist_curve (C := projectiveLine k)
      (Scheme.Modules.IsInvertible.isVectorBundle hL)).detCohomologyModule_obj
        (FDComod.character k (1 : ℤ)) ⟨S, F⟩
  refine ⟨F, ⟨e⟩, ?_, ?_, ?_⟩
  · obtain ⟨_, h⟩ := mk_detCohomology_tensor_projectiveLine hy hO (n := 0) (zpow_zero _).symm hN e
    rw [Scheme.Modules.structureModule, obj hO]
    exact LineClass.mk_eq_mk_iff.1 (h.trans (zpow_one (LineClass.mk N hN)))
  · obtain ⟨_, h⟩ := mk_detCohomology_tensor_projectiveLine hy hI (n := 1) (zpow_one _).symm hN e
    rw [obj hI]
    exact LineClass.mk_eq_one_iff.1 (h.trans (zpow_zero _))
  · obtain ⟨_, h⟩ := mk_detCohomology_tensor_projectiveLine hy (hI.tensorObj hI) (n := 2)
      (zpow_two (LineClass.mk _ hI)).symm hN e
    rw [obj (hI.tensorObj hI)]
    exact LineClass.mk_eq_mk_iff.1 (h.trans ((zpow_neg_one _).trans (LineClass.inv_mk hN)))

end FurtherNotions
