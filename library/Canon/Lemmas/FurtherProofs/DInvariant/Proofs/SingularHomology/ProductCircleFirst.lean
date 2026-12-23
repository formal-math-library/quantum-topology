import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SingularHomology.TwoPieces
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# First homology of a product

A class of degree one of a product of two path connected spaces is the sum of the images of its
two projections under the inclusions of the slices, and a map that factors through a contractible
space kills the classes of positive degree.

## Main results

* `FurtherProofs.DInvariant.SingularHomology.map_eq_zero_of_contractibleSpace`.
* `FurtherProofs.DInvariant.SingularHomology.eq_slice_add_slice`.
-/

open CategoryTheory AlgebraicTopology Function Set Topology

noncomputable section

namespace FurtherProofs.DInvariant.SingularHomology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A composite through a contractible space kills the classes of positive degree. -/
theorem map_eq_zero_of_contractibleSpace {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    [ContractibleSpace Y] (g : C(Y, Z)) (f : C(X, Y)) {n : ℕ} (hn : n ≠ 0)
    (x : ((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj (TopCat.of X)) :
    (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map
      (TopCat.ofHom (g.comp f)))) x = 0 := by
  rw [homology_map_comp_apply, (subsingleton_singularHomology_of_contractibleSpace M hn Y).elim
    ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map
      (TopCat.ofHom f))) x) 0, map_zero]

/-- **First homology of a product.**  A class is the sum of the slice images of its two
projections. -/
theorem eq_slice_add_slice [PathConnectedSpace X] [PathConnectedSpace Y] (x : X) (y : Y)
    (v : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (X × Y))) :
    (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (FundamentalGroup.sliceLeft y : C(X, X × Y)))))
        ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X))))) v) +
      (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (FundamentalGroup.sliceRight x : C(Y, X × Y)))))
        ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y))))) v) =
      v := by
  let ψ : (ModuleCat.of ℤ (ULift.{0} ℤ) : ModuleCat ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective ψ (x, y) v
  induction a using Additive.rec with | ofMul γ =>
  simp only [Hurewicz.loopClass_map]
  change Hurewicz.loopClass ψ (x, y) _ + Hurewicz.loopClass ψ (x, y) _ = _
  refine (map_add (Hurewicz.loopClass ψ (x, y)) _ _).symm.trans
    (congrArg (Hurewicz.loopClass ψ (x, y)) ?_)
  refine (ofMul_mul _ _).symm.trans (congrArg Additive.ofMul ?_)
  refine (FundamentalGroup.prodMulEquiv x y).injective ?_
  refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) (FundamentalGroup.prodMulEquiv_map_inl _ _ _)
    (FundamentalGroup.prodMulEquiv_map_inr _ _ _)).trans ?_)
  exact Prod.ext (mul_one _) (one_mul _)

end FurtherProofs.DInvariant.SingularHomology

end
