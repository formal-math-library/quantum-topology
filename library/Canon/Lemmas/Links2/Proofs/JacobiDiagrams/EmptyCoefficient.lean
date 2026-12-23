/-
The coefficient of the empty graph, in the proofs and officially.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeSplit
import Canon.Published2.JacobiAugmentation

/-!
# The coefficient of the empty graph

The proofs take the coefficient of the empty graph in a combination of uni-trivalent graphs without
legs.  This is the official augmentation of the Jacobi diagrams without skeleton and labels.

## Main statement

* `Published2.Links.JacobiDiagrams.augmentation_ofSpace`: the two coefficients agree.
-/

noncomputable section

open Jacobi FiniteTypeFoundations

namespace Published2.Links.JacobiDiagrams

variable (R : Type) [CommRing R]

/-- **The coefficient of the empty graph** in the sense of the proofs is the official augmentation,
for no skeleton and no labels. -/
theorem augmentation_ofSpace (x : Space R Empty) :
    JacobiAugmentation.augmentation R (Empty.elim : Empty → Bool) Empty
        (DiagramSpace.ofSpace R (Empty.elim : Empty → Empty) x) =
      SkeinStructure.NullType.emptyCoefficient R (Space.legged R Empty x) := by
  classical
  let f : DiagramSpace R Empty →ₗ[R] R :=
    JacobiAugmentation.augmentation R (Empty.elim : Empty → Bool) Empty
  refine LinearMap.congr_fun (f := f ∘ₗ DiagramSpace.ofSpace R Empty.elim)
    (g := SkeinStructure.NullType.emptyCoefficient R ∘ₗ (Space.legged R Empty).toLinearMap)
    (Space.hom_ext fun n G => ?_) x
  have hG : JacobiAugmentation.augmentation R (Empty.elim : Empty → Bool) Empty
      (BasedSpace.of R _ _ (DiagramSpace.ofColoured G Empty.elim)) =
        if Fintype.card (Fin n) = 0 then 1 else 0 := by
    rw [JacobiAugmentation.augmentation, BasedSpace.lift_of]
    refine if_congr (Iff.trans ?_ Fintype.card_eq_zero_iff.symm) rfl rfl
    exact and_iff_left (inferInstanceAs (IsEmpty Empty))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DiagramSpace.ofSpace_of, DiagramSpace.of_eq,
    LinearEquiv.coe_coe, ← Diagram.cls_fin, Space.legged_cls,
    SkeinStructure.NullType.emptyCoefficient_cls]
  exact hG

end Published2.Links.JacobiDiagrams
