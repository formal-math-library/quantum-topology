import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.TypeFamiliesConstant

/-!
# Multiplications for the disjoint union

For the disjoint union of types a constant family is coCartesian only along the maps of pointed
sets that are injective where they are defined.  So the multiplication of the algebra of a point,
and its action on itself, are not coCartesian.

## Main results

* `InfinityCat.TypeFam.eq_of_isCoCartesianEdge_constFam`
* `InfinityCat.TypeFam.eq_of_isCoCartesianEdge_selfModule`
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat.TypeFam

/-- Where a constant family is coCartesian, no two points have the same image. -/
theorem eq_of_isCoCartesianEdge_constFam {B : Type 1} [Category.{0} B] {Φ : B ⥤ FinPtd.{1}}
    {W : Type} (w : W) {b b' : B} {f : b ⟶ b'}
    (h : IsCoCartesianEdge proj (ComposableArrows.mk₁ ((constFam Φ W).map f)))
    {i i' : Fin (Φ.obj b).card} {j : Fin (Φ.obj b').card} (hi : Φ.map f i = some j)
    (hi' : Φ.map f i' = some j) : i = i' := by
  let g : (constFam Φ W).obj b ⟶ ⟨(Φ.obj b').card, fun _ => Fin (Φ.obj b).card⟩ :=
    ⟨(Φ.map f, fun x => (Φ.map f x.1).map fun j => ⟨j, x.1⟩), fun x => by
      rw [Option.map_map]
      exact Option.map_id'⟩
  obtain ⟨l, ⟨-, hl⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff index _).1 h g (𝟙 _)
    (Category.comp_id _)
  have hl' : ∀ {k}, Φ.map f k = some j → l.1.2 ⟨j, w⟩ = some ⟨j, k⟩ := fun {k} hk => by
    have e := congrArg (fun φ => φ.1.2 ⟨k, w⟩) hl
    change ((Φ.map f k).map fun i => (⟨i, w⟩ : Σ _ : Fin (Φ.obj b').card, W)).bind l.1.2 =
      (Φ.map f k).map fun j => ⟨j, k⟩ at e
    rwa [hk] at e
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj ((hl' hi).symm.trans (hl' hi')))).2

/-- Where the algebra of a point, as a module over itself, is coCartesian, no two steps of an
interval with a marked last one have the same image. -/
theorem eq_of_isCoCartesianEdge_selfModule {G : NDelta.{1} 1 ⟶ selfModule proj}
    (hG : G ≫ selfModule.arrow _ ≫ arrowEnd _ 0 =
      NDelta.addMarked ≫ nerveMap (constFam (DeltaN.cut 1) PUnit)) {X Y : DeltaN.{1} 1} {φ : Y ⟶ X}
    (h : IsCoCartesianEdge (selfModule.toBase proj)
      (G.app (op ⦋1⦌) (ComposableArrows.mk₁ φ.op)))
    {c c' : DeltaN.Cell (DeltaN.addMarked.obj X).shape}
    {d : DeltaN.Cell (DeltaN.addMarked.obj Y).shape}
    (hc : ∀ k, (DeltaN.addMarked.map φ k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
      (c k).succ ≤ (DeltaN.addMarked.map φ k).toOrderHom (d k).succ)
    (hc' : ∀ k, (DeltaN.addMarked.map φ k).toOrderHom (d k).castSucc ≤ (c' k).castSucc ∧
      (c' k).succ ≤ (DeltaN.addMarked.map φ k).toOrderHom (d k).succ) : c = c' := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hs := (coCartesianArrowsOver.isCoCartesianEdge_proj_iff
    isSymmetricMonoidal_proj.isCoCartesianFibration _).1 h
  refine (DeltaN.cellEquiv _).injective (eq_of_isCoCartesianEdge_constFam
    (f := DeltaN.addMarked.op.map φ.op) PUnit.unit ?_ ((DeltaN.cut_map_eq_some_iff _ _ _).2 hc)
      ((DeltaN.cut_map_eq_some_iff _ _ _).2 hc'))
  refine (congrArg (IsCoCartesianEdge proj) ?_).mp hs
  exact (congrArg (fun F : NDelta.{1} 1 ⟶ _ => F.app (op ⦋1⦌) (ComposableArrows.mk₁ φ.op)) hG).trans
    (nerveMap_app_mk₁ (DeltaN.addMarked.op ⋙ constFam (DeltaN.cut 1) PUnit) φ.op)

end InfinityCat.TypeFam
