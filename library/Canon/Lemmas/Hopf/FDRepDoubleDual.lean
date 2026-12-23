import Canon.Hopf.FDRep.RibbonCategory
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.TensorCat.DoubleDualBraidedDuals

/-!
# The isomorphisms with the double duals for the representations of a ribbon Hopf algebra

Let `(A, R, v)` be a ribbon Hopf algebra over a field `k`.  Its finite-dimensional
representations are braided by `R` (`Hopf.FDRep.ribbonBraiding`) and have the twist `θ`, the
action of `v⁻¹` (`Hopf.FDRep.ribbonTwist`); the dual of `M` is the dual space with the action
through the antipode, and the braiding makes it a left dual as well
(`BraidedCategory.rigidCategoryOfRightRigidCategory`).  For the twist `ν = θ⁻¹`, the action of
`v`, the isomorphisms `TensorCat.IsRibbon.doubleDualIso` of `M` with its double dual are the
canonical map `M ⟶ M**` of vector spaces after the action of an element of `A`:

* index `1`: the Drinfeld element `u` of `R` (`Hopf.FDRep.doubleDualIso_one_snd_hom_val`);
* index `0`: the balancing element `u v⁻¹`, which is group-like
  (`Hopf.FDRep.doubleDualIso_zero_snd_hom_val`);
* index `-1`: the element `u v⁻²` (`Hopf.FDRep.doubleDualIso_neg_one_snd_hom_val`).

The first components, for the left duals made by the braiding, have the same values
(`Hopf.FDRep.doubleDualIso_one_fst_hom_val` and the two others).
-/

namespace Hopf

namespace FDRep

universe u v

open CategoryTheory MonoidalCategory TensorProduct

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- For the representations of a ribbon Hopf algebra `(A, R, v)`, the isomorphism of index `1`
of a representation `M` with the double dual `(Mᘁ)ᘁ` is the action of the Drinfeld element `u`
of `R` followed by the canonical map to the double dual space. -/
theorem doubleDualIso_one_snd_hom_val (hv : IsRibbonElement k R v) (M : FDRep k A) :
    ((@TensorCat.IsRibbon.doubleDualIso (FDRep k A) _ _ (ribbonBraiding hv)
        (@BraidedCategory.rigidCategoryOfRightRigidCategory (FDRep k A) _ _ (ribbonBraiding hv) _)
        (ribbonTwist hv).1.symm (ribbonTwist hv).2 1 M).2.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (drinfeldElement k R) :=
  @drinfeldMorphism_val_of_braiding k A _ _ _ (ribbonBraiding hv) R M rfl

/-- For the representations of a ribbon Hopf algebra `(A, R, v)`, the isomorphism of index `0`
of a representation `M` with the double dual `(Mᘁ)ᘁ` is the action of the balancing element
`u v⁻¹` followed by the canonical map to the double dual space. -/
theorem doubleDualIso_zero_snd_hom_val (hv : IsRibbonElement k R v) (M : FDRep k A) :
    ((@TensorCat.IsRibbon.doubleDualIso (FDRep k A) _ _ (ribbonBraiding hv)
        (@BraidedCategory.rigidCategoryOfRightRigidCategory (FDRep k A) _ _ (ribbonBraiding hv) _)
        (ribbonTwist hv).1.symm (ribbonTwist hv).2 0 M).2.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (balancingElement k R v) := by
  have h1 := @drinfeldMorphism_val_of_braiding k A _ _ _ (ribbonBraiding hv) R M rfl
  change (@TensorCat.drinfeldMorphism (FDRep k A) _ _ (ribbonBraiding hv) _ M).1 ∘ₗ
    M.ρ (Ring.inverse v) = _
  rw [h1, balancingElement, map_mul]
  rfl

/-- For the representations of a ribbon Hopf algebra `(A, R, v)`, the isomorphism of index
`-1` of a representation `M` with the double dual `(Mᘁ)ᘁ` is the action of `u v⁻²`, the
balancing element times `v⁻¹`, followed by the canonical map to the double dual space. -/
theorem doubleDualIso_neg_one_snd_hom_val (hv : IsRibbonElement k R v) (M : FDRep k A) :
    ((@TensorCat.IsRibbon.doubleDualIso (FDRep k A) _ _ (ribbonBraiding hv)
        (@BraidedCategory.rigidCategoryOfRightRigidCategory (FDRep k A) _ _ (ribbonBraiding hv) _)
        (ribbonTwist hv).1.symm (ribbonTwist hv).2 (-1) M).2.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (balancingElement k R v * Ring.inverse v) := by
  have h1 := @drinfeldMorphism_val_of_braiding k A _ _ _ (ribbonBraiding hv) R M rfl
  have h2 := @TensorCat.IsRibbon.app_comp_rightDualLoop (FDRep k A) _ _ (ribbonBraiding hv)
    (ribbonTwist hv).1 _ (ribbonTwist hv).2 M
  have h3 : @TensorCat.rightDualLoop (FDRep k A) _ _ _ M
      (@BraidedCategory.braiding _ _ _ (ribbonBraiding hv) (Mᘁ : FDRep k A) M).inv =
      (ribbonTwist hv).1.hom.app M ≫ (ribbonTwist hv).1.hom.app M ≫
        @TensorCat.drinfeldMorphism (FDRep k A) _ _ (ribbonBraiding hv) _ M := by
    have h4 : (ribbonTwist hv).1.hom.app M ≫ (ribbonTwist hv).1.inv.app M = 𝟙 _ :=
      (ribbonTwist hv).1.hom_inv_id_app M
    calc _ = ((ribbonTwist hv).1.hom.app M ≫ (ribbonTwist hv).1.inv.app M) ≫ _ := by
            rw [h4, Category.id_comp]
      _ = _ := by rw [Category.assoc, ← h2]; rfl
  change (@TensorCat.rightDualLoop (FDRep k A) _ _ _ M
      (@BraidedCategory.braiding _ _ _ (ribbonBraiding hv) (Mᘁ : FDRep k A) M).inv).1 = _
  rw [h3, comp_val, comp_val, h1, balancingElement, map_mul, map_mul]
  rfl

/-- For the representations of a ribbon Hopf algebra, with the left duals made by the
braiding, the two isomorphisms of each index with the double dual have the same underlying
linear map. -/
theorem doubleDualIso_fst_hom_val_eq_snd (hv : IsRibbonElement k R v) (a : SignType)
    (M : FDRep k A) :
    ((@TensorCat.IsRibbon.doubleDualIso (FDRep k A) _ _ (ribbonBraiding hv)
        (@BraidedCategory.rigidCategoryOfRightRigidCategory (FDRep k A) _ _ (ribbonBraiding hv) _)
        (ribbonTwist hv).1.symm (ribbonTwist hv).2 a M).1.hom).1 =
      ((@TensorCat.IsRibbon.doubleDualIso (FDRep k A) _ _ (ribbonBraiding hv)
        (@BraidedCategory.rigidCategoryOfRightRigidCategory (FDRep k A) _ _ (ribbonBraiding hv) _)
        (ribbonTwist hv).1.symm (ribbonTwist hv).2 a M).2.hom).1 :=
  congrArg (fun f => f.1)
    (@TensorCat.IsRibbon.doubleDualIso_fst_hom_eq_snd_hom_of_braidedDuals (FDRep k A) _ _
      (ribbonBraiding hv) _ (ribbonTwist hv).1.symm (ribbonTwist hv).2 a M)

/-- For the representations of a ribbon Hopf algebra `(A, R, v)`, with the left duals made by
the braiding, the isomorphism of index `1` of `M` with the double dual `ᘁ(ᘁM)` is the action
of the Drinfeld element `u` of `R` followed by the canonical map to the double dual space. -/
theorem doubleDualIso_one_fst_hom_val (hv : IsRibbonElement k R v) (M : FDRep k A) :
    ((@TensorCat.IsRibbon.doubleDualIso (FDRep k A) _ _ (ribbonBraiding hv)
        (@BraidedCategory.rigidCategoryOfRightRigidCategory (FDRep k A) _ _ (ribbonBraiding hv) _)
        (ribbonTwist hv).1.symm (ribbonTwist hv).2 1 M).1.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (drinfeldElement k R) :=
  (doubleDualIso_fst_hom_val_eq_snd hv 1 M).trans (doubleDualIso_one_snd_hom_val hv M)

/-- For the representations of a ribbon Hopf algebra `(A, R, v)`, with the left duals made by
the braiding, the isomorphism of index `0` of `M` with the double dual `ᘁ(ᘁM)` is the action
of the balancing element `u v⁻¹` followed by the canonical map to the double dual space. -/
theorem doubleDualIso_zero_fst_hom_val (hv : IsRibbonElement k R v) (M : FDRep k A) :
    ((@TensorCat.IsRibbon.doubleDualIso (FDRep k A) _ _ (ribbonBraiding hv)
        (@BraidedCategory.rigidCategoryOfRightRigidCategory (FDRep k A) _ _ (ribbonBraiding hv) _)
        (ribbonTwist hv).1.symm (ribbonTwist hv).2 0 M).1.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (balancingElement k R v) :=
  (doubleDualIso_fst_hom_val_eq_snd hv 0 M).trans (doubleDualIso_zero_snd_hom_val hv M)

/-- For the representations of a ribbon Hopf algebra `(A, R, v)`, with the left duals made by
the braiding, the isomorphism of index `-1` of `M` with the double dual `ᘁ(ᘁM)` is the action
of `u v⁻²` followed by the canonical map to the double dual space. -/
theorem doubleDualIso_neg_one_fst_hom_val (hv : IsRibbonElement k R v) (M : FDRep k A) :
    ((@TensorCat.IsRibbon.doubleDualIso (FDRep k A) _ _ (ribbonBraiding hv)
        (@BraidedCategory.rigidCategoryOfRightRigidCategory (FDRep k A) _ _ (ribbonBraiding hv) _)
        (ribbonTwist hv).1.symm (ribbonTwist hv).2 (-1) M).1.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (balancingElement k R v * Ring.inverse v) :=
  (doubleDualIso_fst_hom_val_eq_snd hv (-1) M).trans (doubleDualIso_neg_one_snd_hom_val hv M)

end FDRep

end Hopf
