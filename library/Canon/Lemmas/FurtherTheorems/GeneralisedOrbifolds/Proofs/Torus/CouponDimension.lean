/-
The dimension of the space of morphisms at a tetrahedron.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PairBound
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.Colourings
import Canon.Lemmas.TensorCat.ImageMultiplicity

/-!
# The morphisms at a tetrahedron

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.finrank_coupon`,
  `FurtherTheorems.GeneralisedOrbifolds.finrank_coupon_opposite`: they are as many as the invariants of
  the objects at its faces, and as those of the dual objects.
-/

open CategoryTheory MonoidalCategory DGGPR Function Set Module
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open RibbonDiagramB (signedObj)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The morphisms at a tetrahedron are the invariants of the objects at its faces. -/
theorem finrank_coupon {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
    {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (d : T.DualData C) (t : Fin T.card) {l : List (Fin 4)}
    (hl : l.Perm (List.finRange 4)) :
    finrank k (d.obj (t, T.port t false 0) ⊗ d.obj (t, T.port t false 1) ⟶
        d.obj (t, T.port t true 0) ⊗ d.obj (t, T.port t true 1)) =
      finrank k (𝟙_ C ⟶
        RibbonGraphB.tensorList (l.map fun j => signedObj (d.obj (t, j), T.outgoing (t, j)))) := by
  have hports : [T.port t true 0, T.port t true 1, T.port t false 0, T.port t false 1].Perm l := by
    refine List.Perm.trans ?_ hl.symm
    unfold port
    cases T.positive t <;> decide
  exact (finrank_hom_tensor _ _ _ _).trans ((congrArg
    (fun l => finrank k (𝟙_ C ⟶ RibbonGraphB.tensorList l))
      (by simp [T.outgoing_port, signedObj])).trans (finrank_tensorList_perm
        (hports.map fun j => signedObj (d.obj (t, j), T.outgoing (t, j)))))

/-- The morphisms at a tetrahedron are as many as the invariants of the duals of its objects. -/
theorem finrank_coupon_opposite {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [TensorCat.IsMultifusion k C] (d : T.DualData C) (t : Fin T.card)
    {l : List (Fin 4)} (hl : l.Perm (List.finRange 4)) :
    finrank k (d.obj (t, T.port t false 0) ⊗ d.obj (t, T.port t false 1) ⟶
        d.obj (t, T.port t true 0) ⊗ d.obj (t, T.port t true 1)) =
      finrank k (𝟙_ C ⟶
        RibbonGraphB.tensorList (l.map fun j => signedObj (d.obj (t, j), !T.outgoing (t, j)))) := by
  have hports : [T.port t false 0, T.port t false 1, T.port t true 0, T.port t true 1].Perm l := by
    refine List.Perm.trans ?_ hl.symm
    unfold port
    cases T.positive t <;> decide
  exact (TensorCat.finrank_hom_comm_multifusion k _ _).trans ((finrank_hom_tensor _ _ _ _).trans
    ((congrArg (fun l => finrank k (𝟙_ C ⟶ RibbonGraphB.tensorList l))
      (by simp [T.outgoing_port, signedObj])).trans (finrank_tensorList_perm
        (hports.map fun j => signedObj (d.obj (t, j), !T.outgoing (t, j))))))

end FurtherTheorems.GeneralisedOrbifolds

end
