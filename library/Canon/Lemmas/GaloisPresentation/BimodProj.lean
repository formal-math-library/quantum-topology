import Canon.Lemmas.Bimod.Grading

/-!
# The projections of a graded category of bimodules

Let `γ` be a grading of a monoidal preadditive category `D`, `B` an algebra of `D` of degree
`1`, and `γ'` a grading of the `B`-`B`-bimodules for which a bimodule is homogeneous of degree
`g` exactly when its underlying object is. Then the projection of a bimodule onto its part of
degree `a` is the projection of its underlying object.

* `TensorCat.BimodCatB.proj_hom`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

/-- For a grading of the bimodules over an algebra of degree `1` by the degree of the
underlying object, the projection of a bimodule onto its part of degree `a` is the projection
of its underlying object. -/
theorem BimodCatB.proj_hom {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {G : Type*} [Group G]
    [DecidableEq G] (γ : Grading G D) (B : Mon D) (hB : γ.component 1 B.X)
    (γ' : Grading G (BimodCatB B))
    (hγ' : ∀ (g : G) (M : BimodCatB B), γ'.component g M ↔ γ.component g M.X) (a : G)
    (M : BimodCatB B) : (γ'.proj a M).hom = γ.proj a M.X := by
  have h := (γ'.existsUnique_proj a M).unique
    (Exists.choose_spec (γ'.existsUnique_proj a M)).1 (y₂ := γ.bimodProj hB hB a M)
    ⟨fun Z f hZ => Bimod.hom_ext _ _ (by
        have h := γ.comp_proj_of_mem ((hγ' a Z).1 hZ) f.hom a
        rw [if_pos rfl] at h
        exact h),
      fun c Z f hc hZ => Bimod.hom_ext _ _ (by
        have h := γ.comp_proj_of_mem ((hγ' c Z).1 hZ) f.hom a
        rw [if_neg (Ne.symm hc)] at h
        exact h)⟩
  exact congrArg Bimod.Hom.hom h

end TensorCat
