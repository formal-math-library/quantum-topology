import Canon.CobordismProgram.Powers.Proofs.Retracts
import Canon.CobordismSingularities.Structured.Suspension

/-!
# Values at objects joined by a path

The value at an object is restriction along the map out of the pointed cell that the object gives.
A path of objects gives a natural pairing of the pointed cell with the interval, so the values at
its two ends are homotopic.

## Main results

* `FurtherNotions.BoundaryLoopTheories.mk_precomp_cubeProductCell_eq`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismSingularities

noncomputable section

namespace FurtherNotions.BoundaryLoopTheories

variable {n m : ℕ} {c : Fin n → SimplexCategory} (B : UnitPart c)
  (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0})

/-- The edges of a diagram of simplicial sets, as a diagram of discrete ones. -/
def edges : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  F ⋙ (CategoryTheory.evaluation _ _).obj (op ⦋1⦌) ⋙ SimplicialObject.const (Type 0)

/-- The edges of a product with a pointed cell, paired with the interval. -/
def edgePairing (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (pointedProduct B (edges F)).obj X ⊗ (Δ[1] : SSet.{0}) ⟶ (pointedProduct B F).obj X where
  app Δ := ↾fun q : (pointedProductObj B (edges F) X).obj Δ × (Δ[1] : SSet.{0}).obj Δ =>
    (⟨(q.1.1.1, (F.obj X).map (SSet.stdSimplex.objEquiv q.2).op q.1.1.2), fun h =>
      (NatTrans.naturality_apply (unitPoint F X) _ _).trans (congrArg _ (q.1.2 h))⟩ :
      (pointedProductObj B F X).obj Δ)
  naturality Δ Δ' θ := ConcreteCategory.hom_ext _ _
    fun q : (pointedProductObj B (edges F) X).obj Δ × (Δ[1] : SSet.{0}).obj Δ => by
      refine Subtype.ext (Prod.ext rfl ?_)
      show (F.obj X).map (θ.unop ≫ SSet.stdSimplex.objEquiv q.2).op q.1.1.2 =
        (F.obj X).map θ ((F.obj X).map (SSet.stdSimplex.objEquiv q.2).op q.1.1.2)
      rw [op_comp, Functor.map_comp]
      rfl

/-- The pairing is natural. -/
theorem edgePairing_naturality {X Y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (f : X ⟶ Y) :
    (pointedProduct B (edges F)).map f ▷ Δ[1] ≫ edgePairing B F Y =
      edgePairing B F X ≫ (pointedProduct B F).map f := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _
    fun q : (pointedProductObj B (edges F) X).obj Δ × (Δ[1] : SSet.{0}).obj Δ => ?_)
  refine Subtype.ext (Prod.ext rfl ?_)
  show (F.obj Y).map (SSet.stdSimplex.objEquiv q.2).op
      (pointedProductStep B (edges F) f q.1.1.1 Δ q.1.1.2) =
    pointedProductStep B F f q.1.1.1 Δ
      ((F.obj X).map (SSet.stdSimplex.objEquiv q.2).op q.1.1.2)
  simp only [pointedProductStep]
  split
  · refine Eq.trans ?_ (congrArg ((unitPoint F Y).app Δ)
      (NatTrans.naturality_apply (F.map f) _ _).symm)
    exact (NatTrans.naturality_apply (unitPoint F Y) _ _).symm
  · exact (NatTrans.naturality_apply (F.map f) _ _).symm

variable {k : ℕ} {G : SSet.{0}} [GrpObj G] (e : k + m = n)
  (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)
  (q : (A.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋1⦌)

/-- The map from the pointed cell of the objects to the edges of a product with the cube given by an
edge of objects. -/
def edgeCell :
    pointedCellDiagram.{0} (UnitPart.looped k (morphismIndex n k)) ⟶
      pointedProduct (UnitPart.looped k (morphismIndex n k))
        (edges (inLastDirections e A ⋙ Mod.forget _)) :=
  pointedProductCell _
    (show ((edges (inLastDirections e A ⋙ Mod.forget _)).obj
      (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)) _⦋0⦌ from
    (A.map (Prod.mkHom (𝟙 _) (toZero ((lastDirections e).obj (morphismIndex n k))).op :
      (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _) ⟶
        ((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))))).hom.app _ q)
    (𝟙 _) (fun _ φ h => by rwa [Category.comp_id] at h)
    fun _ φ h h' => absurd ((Category.comp_id φ).symm ▸ h) h'

/-- The ends of the pairing given by an edge of objects. -/
theorem edgeCell_end (j : Fin 2) (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (Δ : SimplexCategoryᵒᵖ)
    (s : ((pointedCellDiagram.{0} (UnitPart.looped k (morphismIndex n k))).obj X).obj Δ) :
    (edgePairing _ (inLastDirections e A ⋙ Mod.forget _) X).app Δ
        (((edgeCell e A q).app X).app Δ s, SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const Δ.unop ⦋1⦌ j)) =
      ((cubeProductCell G k e A ((A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op q)).app
        X).app Δ s := by
  refine Subtype.ext (Prod.ext rfl ?_)
  let F := inLastDirections e A ⋙ Mod.forget _
  let t : (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _) ⟶
      ((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) :=
    Prod.mkHom (𝟙 _) (toZero ((lastDirections e).obj (morphismIndex n k))).op
  let r : (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _) ⟶ X :=
    Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2) s.down.1.1.op
  show (F.obj X).map (SimplexCategory.const Δ.unop ⦋1⦌ j).op
      ((F.map r).app _ ((A.map t).hom.app _ q)) =
    (F.obj X).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ((F.map r).app _ ((A.map t).hom.app _
      ((A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op q)))
  have h₁ : (A.map t).hom.app _ ((A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op q) =
      (A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ((A.map t).hom.app _ q) :=
    NatTrans.naturality_apply _ _ _
  rw [h₁]
  refine Eq.trans ?_ (congrArg ((F.obj X).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op)
    (NatTrans.naturality_apply (F.map r) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
      ((A.map t).hom.app _ q)).symm)
  exact ConcreteCategory.congr_hom ((F.obj X).map_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
    (SimplexCategory.const Δ.unop ⦋0⦌ 0).op) _

/-- **The values at the ends of a path of objects are homotopic.** -/
theorem mk_precomp_cubeProductCell_eq (C : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    HomotopyClass.mk (coherentNat.precomp (cubeProductCell G k e A
        ((A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op q)) C) =
      HomotopyClass.mk (coherentNat.precomp (cubeProductCell G k e A
        ((A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op q)) C) := by
  refine CobordismProgram.Powers.homotopyClass_precomp_eq_of_pairing C
    (fun X => (edgeCell e A q).app X ▷ Δ[1] ≫
      edgePairing _ (inLastDirections e A ⋙ Mod.forget _) X) (fun X Y f => ?_)
    (fun X => ?_) (fun X => ?_)
  · rw [Category.assoc, ← edgePairing_naturality, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, (edgeCell e A q).naturality]
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact edgeCell_end e A q 0 X Δ s
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact edgeCell_end e A q 1 X Δ s

end FurtherNotions.BoundaryLoopTheories
