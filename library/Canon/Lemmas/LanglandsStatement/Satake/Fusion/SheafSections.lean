import Canon.LanglandsStatement.Satake.Fusion.Sheaf

/-!
# Sections of sheaves isomorphic to the fusion product

An isomorphism of a presheaf on the rational points of `Gr_{T,X²}` with the fusion product of two
objects `A` and `B` turns its sections into families of vectors.

## Main result

* `LanglandsStatement.isFusionProductSection_iff_exists`: the families that come from sections.
-/

universe u

open CategoryTheory AlgebraicGeometry LanglandsSatake.Torus Opposite TopologicalSpace

namespace LanglandsStatement

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [ConnectedSpace X.left] {A B : TorusSatakeCat k M}

/-- Under an isomorphism of a presheaf with the fusion product its sections over `V` are the
families of vectors which are over `V` sections of the fusion product. -/
theorem isFusionProductSection_iff_exists
    {P : TopCat.Presheaf (ModuleCat.{u + 1} k) (TopCat.of (PairPoint M X))}
    (e : P ≅ (fusionProduct X A B).obj) {V : Opens (PairPoint M X)}
    {f : PairPoint M X → pairCohomology A B} : IsFusionProductSection A B f V ↔
      ∃ m : P.obj (op V), ∀ y : V, f y = fusionValue ((e.hom.app (op V)).hom m) y := by
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ => ?_⟩
  · let s : fusionSections X A B V := ⟨fun y => f y, h.congr V.isOpen subset_rfl fun y hy =>
      (Subtype.val_injective.extend_apply (fun y : V => f y) 0 ⟨y, hy⟩).symm⟩
    refine ⟨(e.inv.app (op V)).hom s, fun y => ?_⟩
    rw [show (e.hom.app (op V)).hom ((e.inv.app (op V)).hom s) = s from
      congr($(e.inv_hom_id_app (op V)).hom s)]
    rfl
  · let s : fusionSections X A B V := (e.hom.app (op V)).hom m
    exact s.2.congr V.isOpen subset_rfl fun y hy =>
      (Subtype.val_injective.extend_apply s.1 0 ⟨y, hy⟩).trans (hm ⟨y, hy⟩).symm

end LanglandsStatement
