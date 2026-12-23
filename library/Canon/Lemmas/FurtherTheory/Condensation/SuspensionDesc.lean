import Canon.Lemmas.HigherCat.Suspension

/-!
# Maps out of a suspension

A map `g` from an n-uple simplicial space `P` to the arrows of an (n+1)-uple simplicial space
whose two ends are constant at objects `a` and `b` extends to the suspension of `P`, sending the
two objects to `a` and `b`.

## Main definitions and results

* `FurtherTheory.Condensation.suspensionDescOfArrows`
* `FurtherTheory.Condensation.suspensionDescOfArrows_edge`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {P : NUpleSimplicialSpace.{u} n}
variable {K K' : Fin (n + 1) → SimplexCategory} {a b : X.Obj}

/-- A map to `⦋1⦌` in the first entry, keeping the others. -/
def spreadFirst (c : K 0 ⟶ ⦋1⦌) : K ⟶ (consFunctor n).obj (⦋1⦌, restIndex K) :=
  Fin.cases (motive := fun i => K i ⟶ (consFunctor n).obj (⦋1⦌, restIndex K) i) c fun _ => 𝟙 _

/-- The value at an end: the degenerate image of the end. -/
def endPoint (a b : X.Obj) (K : Fin (n + 1) → SimplexCategory) (j : SimplexCategoryᵒᵖ)
    (v : Fin 2) : (X.obj (op K)).obj j :=
  (X.obj (op K)).map (SimplexCategory.const j.unop ⦋0⦌ 0).op
    ((X.map (toZero K).op).app (op ⦋0⦌) (![a, b] v))

/-- A structure map carries the value at an end to the value at that end. -/
theorem map_endPoint (f : K' ⟶ K) (j : SimplexCategoryᵒᵖ) (v : Fin 2) :
    (X.map f.op).app j (endPoint a b K j v) = endPoint a b K' j v := by
  refine (NatTrans.naturality_apply (X.map f.op) _ _).trans ?_
  refine congrArg ((X.obj (op K')).map _) ?_
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) _ = _
  rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (f ≫ toZero K) (toZero K')]

/-- Over a constant map to `⦋1⦌` the image of an arrow is an end. -/
theorem map_spreadFirst_of_isConstantMap (g : P ⟶ X.curry _⦋1⦌)
    (hg : ∀ v : Fin 2, g ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op =
      toTerminal P ≫ X.objPoint (![a, b] v))
    {c : K 0 ⟶ ⦋1⦌} (hc : IsConstantMap c) {j : SimplexCategoryᵒᵖ}
    (z : (P.obj (op (restIndex K))).obj j) :
    (X.map (spreadFirst c).op).app j ((g.app (op (restIndex K))).app j z) =
      endPoint a b K j (c.toOrderHom 0) := by
  let collapse : K ⟶ (consFunctor n).obj (⦋0⦌, restIndex K) :=
    Fin.cases (motive := fun i => K i ⟶ (consFunctor n).obj (⦋0⦌, restIndex K) i)
      (SimplexCategory.const _ _ 0) fun _ => 𝟙 _
  have h : spreadFirst c = collapse ≫ (consFunctor n).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ (c.toOrderHom 0), 𝟙 _) :
        (⦋0⦌, restIndex K) ⟶ (⦋1⦌, restIndex K)) := by
    funext i
    induction i using Fin.cases with
    | zero =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p => ?_))
      exact le_antisymm ((c.toOrderHom.monotone (Fin.le_last p)).trans hc.ge)
        (c.toOrderHom.monotone (Fin.zero_le p))
    | succ i => exact (Category.comp_id (𝟙 (K i.succ))).symm
  rw [h, op_comp, X.map_comp]
  change (X.map _).app j ((g ≫ X.curry.map _).app (op (restIndex K)) |>.app j z) = _
  refine (congrArg (fun t : P ⟶ X.curry _⦋0⦌ =>
    (X.map collapse.op).app j ((t.app (op (restIndex K))).app j z)) (hg (c.toOrderHom 0))).trans ?_
  exact map_endPoint collapse j _

/-- The value on a simplex of the suspension. -/
def suspensionDescOfArrowsValue (a b : X.Obj) (g : P ⟶ X.curry _⦋1⦌) {j : SimplexCategoryᵒᵖ}
    (p : SuspensionSimplex P K j) : (X.obj (op K)).obj j :=
  p.1.2.elim (endPoint a b K j (p.1.1.down.toOrderHom 0)) fun z =>
    (X.map (spreadFirst p.1.1.down).op).app j ((g.app (op (restIndex K))).app j z)

/-- The map out of the suspension given by a map into the arrows with ends `a` and `b`. -/
def suspensionDescOfArrows (a b : X.Obj) (g : P ⟶ X.curry _⦋1⦌)
    (hg : ∀ v : Fin 2, g ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op =
      toTerminal P ≫ X.objPoint (![a, b] v)) : suspension.obj P ⟶ X where
  app K :=
    { app := fun j => ↾suspensionDescOfArrowsValue a b g
      naturality := fun j j' θ => by
        ext ⟨⟨⟨c⟩, z⟩, hp⟩
        cases z with
        | none =>
          change (X.obj (op K.unop)).map _ _ = (X.obj (op K.unop)).map θ
            ((X.obj (op K.unop)).map _ _)
          rw [← Functor.map_comp_apply]
          exact congrArg (fun t => (X.obj (op K.unop)).map t _) (Quiver.Hom.unop_inj
            (Subsingleton.elim _ _))
        | some z =>
          change (X.map (spreadFirst c).op).app j' ((g.app _).app j'
            ((P.obj (op (restIndex K.unop))).map θ z)) =
            (X.obj (op K.unop)).map θ ((X.map (spreadFirst c).op).app j _)
          rw [NatTrans.naturality_apply (g.app _) θ z]
          exact NatTrans.naturality_apply (X.map (spreadFirst c).op) θ _ }
  naturality K K' f := by
    ext j ⟨⟨⟨c⟩, z⟩, hp⟩
    change suspensionDescOfArrowsValue a b g (SuspensionSimplex.mapIndex f.unop ⟨(⟨c⟩, z), hp⟩) =
      (X.map f).app j (suspensionDescOfArrowsValue a b g ⟨(⟨c⟩, z), hp⟩)
    cases z with
    | none =>
      have hc : IsConstantMap c := hp.1 rfl
      refine Eq.trans ?_ (map_endPoint f.unop j _).symm
      change Option.elim (if _ then none else none) _ _ = _
      rw [ite_self]
      refine congrArg (endPoint a b K'.unop j) ?_
      exact le_antisymm ((c.toOrderHom.monotone (Fin.le_last _)).trans hc.ge)
        (c.toOrderHom.monotone (Fin.zero_le _))
    | some z =>
      have hs : f.unop ≫ spreadFirst c = spreadFirst (f.unop 0 ≫ c) ≫ (consFunctor n).map
          ((𝟙 ⦋1⦌, restHom f.unop) : (⦋1⦌, restIndex K'.unop) ⟶ (⦋1⦌, restIndex K.unop)) := by
        funext i
        induction i using Fin.cases with
        | zero => exact (Category.comp_id (f.unop 0 ≫ c)).symm
        | succ i => exact (Category.comp_id (f.unop i.succ)).trans (Category.id_comp _).symm
      have e : (X.map f).app j ((X.map (spreadFirst c).op).app j
            ((g.app (op (restIndex K.unop))).app j z)) =
          (X.map (spreadFirst (f.unop 0 ≫ c)).op).app j
            ((g.app (op (restIndex K'.unop))).app j ((P.map (restHom f.unop).op).app j z)) := by
        have h := congrArg (fun t => t.app j z) (g.naturality (restHom f.unop).op)
        refine Eq.trans ?_ (congrArg ((X.map (spreadFirst (f.unop 0 ≫ c)).op).app j) h).symm
        change (X.map (spreadFirst c).op ≫ X.map f).app j _ = (X.map _ ≫ X.map _).app j _
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg (fun t => (X.map t).app j _) (congrArg Quiver.Hom.op hs)
      refine Eq.trans ?_ e.symm
      by_cases h : IsConstantMap (f.unop 0 ≫ c)
      · change Option.elim (if _ then none else _) _ _ = _
        rw [if_pos h]
        exact (map_spreadFirst_of_isConstantMap g hg h _).symm
      · change Option.elim (if _ then none else _) _ _ = _
        rw [if_neg h]
        rfl

/-- A simplex over the identity of `⦋1⦌` goes to the image of its simplex. -/
theorem suspensionDescOfArrows_edge (a b : X.Obj) (g : P ⟶ X.curry _⦋1⦌)
    (hg : ∀ v : Fin 2, g ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op =
      toTerminal P ≫ X.objPoint (![a, b] v)) (p : P.Obj) :
    ((suspensionDescOfArrows a b g hg).app (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app
        (op ⦋0⦌) (((suspensionEdge P).app (op (zeroIndex n))).app (op ⦋0⦌) p) =
      objMap g p := by
  have h : spreadFirst (K := (consFunctor n).obj (⦋1⦌, zeroIndex n)) (𝟙 ⦋1⦌) = 𝟙 _ := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  change (X.map (spreadFirst (K := (consFunctor n).obj (⦋1⦌, zeroIndex n)) (𝟙 ⦋1⦌)).op).app
    (op ⦋0⦌) ((g.app (op (zeroIndex n))).app (op ⦋0⦌) p) = _
  exact (congrArg (fun t : (consFunctor n).obj (⦋1⦌, zeroIndex n) ⟶ _ =>
    (X.map t.op).app (op ⦋0⦌) _) h).trans (congrArg (fun t : X.obj _ ⟶ X.obj _ =>
      t.app (op ⦋0⦌) _) (X.map_id _))

end FurtherTheory.Condensation
