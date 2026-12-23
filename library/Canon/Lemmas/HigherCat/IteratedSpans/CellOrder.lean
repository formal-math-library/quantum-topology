import Canon.Lemmas.HigherCat.IteratedSpans.Adjoints.Triangle
import Canon.Lemmas.HigherCat.IteratedSpans.CellShapes

/-!
# The order of the shapes of grids of cells

The shapes of a grid of cells are ordered as an interval in each of the two directions and the shape
of a single cell are.

## Main results

* `HigherCat.SpanLegs.toCellShape_le_iff`: the order.
* `HigherCat.SpanLegs.toCellShape_spread`: the shapes of the triangle of a span.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.SpanLegs

variable {n p : ℕ} (hp : p + 1 < n) {m : SegalGamma}

/-- The shapes of grids of cells are ordered like the shapes of their index. -/
theorem toCellShape_le_iff {ab : SimplexCategory × SimplexCategory}
    {x y : SpanShape m ((cellIndexFunctor (p + 1) n).obj ab)} :
    toCellShape hp ab x ≤ toCellShape hp ab y ↔ x ≤ y := by
  refine ⟨fun h => ⟨fun i => ?_, h.2.2.2⟩, fun h => (toCellShape hp ab).monotone h⟩
  have iso {F : SimplexCategory × SimplexCategory ⥤ SimplexCategory}
      (e : cellIndexFunctor (p + 1) n ⋙ Pi.eval (fun _ => SimplexCategory) i = F)
      (h : intervalMap ((eqToHom e).app ab).toOrderHom (x.box i) ≤
        intervalMap ((eqToHom e).app ab).toOrderHom (y.box i)) : x.box i ≤ y.box i := by
    subst e
    exact h
  have const {F : SimplexCategory × SimplexCategory ⥤ SimplexCategory} {c : SimplexCategory}
      (e : F = (Functor.const _).obj c) {a b : SimplexCategory × SimplexCategory} (θ : a ⟶ b)
      {I J : NonemptyInterval (Fin ((F.obj a).len + 1))}
      (h : intervalMap (F.map θ).toOrderHom I ≤ intervalMap (F.map θ).toOrderHom J) : I ≤ J := by
    subst e
    exact h
  obtain hi | hi | hi | hi : (i : ℕ) + 1 < p + 1 ∨ (i : ℕ) = p ∨ (i : ℕ) = p + 1 ∨ p + 1 < i := by
    omega
  · exact const (F := cellIndexFunctor (p + 1) n ⋙ Pi.eval (fun _ => SimplexCategory) i)
      (if_pos hi) _ (h.2.2.1 i)
  · obtain rfl : i = ⟨p, p.lt_succ_self.trans hp⟩ := Fin.ext hi
    exact iso _ h.1
  · obtain rfl : i = ⟨p + 1, hp⟩ := Fin.ext hi
    exact iso _ h.2.1
  · exact const (F := cellIndexFunctor (p + 1) n ⋙ Pi.eval (fun _ => SimplexCategory) i)
      ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))) _ (h.2.2.1 i)

/-- The first degeneracy of a step is below the second one. -/
theorem σ_zero_le_σ_one {u v : Fin 3} (h : u ≤ v) :
    (SimplexCategory.σ (0 : Fin 2)).toOrderHom u ≤ (SimplexCategory.σ (1 : Fin 2)).toOrderHom v :=
  ((SimplexCategory.σ (0 : Fin 2)).toOrderHom.monotone h).trans
    ((by decide : ∀ v : Fin 3, Fin.predAbove (0 : Fin 2) v ≤ Fin.predAbove (1 : Fin 2) v) v)

/-- The shapes of the triangle of a span. -/
theorem toCellShape_spread (x : SpanShape m ((cellIndexFunctor (p + 1) n).obj (⦋2⦌, ⦋0⦌))) :
    toCellShape hp (⦋1⦌, ⦋0⦌) (SpanShape.spread (cellDegeneracy n (p + 1) 0)
      (cellDegeneracy n (p + 1) 1) cellDegeneracy_le x) =
      { first :=
          ⟨((SimplexCategory.σ (0 : Fin 2)).toOrderHom (toCellShape hp (⦋2⦌, ⦋0⦌) x).first.fst,
            (SimplexCategory.σ (1 : Fin 2)).toOrderHom (toCellShape hp (⦋2⦌, ⦋0⦌) x).first.snd),
            σ_zero_le_σ_one (toCellShape hp (⦋2⦌, ⦋0⦌) x).first.fst_le_snd⟩
        second := (toCellShape hp (⦋2⦌, ⦋0⦌) x).second
        base := (toCellShape hp (⦋2⦌, ⦋0⦌) x).base } := by
  have nat {i : Fin n} {F : SimplexCategory × SimplexCategory ⥤ SimplexCategory}
      (e : cellIndexFunctor (p + 1) n ⋙ Pi.eval (fun _ => SimplexCategory) i = F) (ε : Fin 2)
      (v : Fin (((cellIndexFunctor (p + 1) n).obj (⦋2⦌, ⦋0⦌) i).len + 1)) :
      ((eqToHom e).app (⦋1⦌, ⦋0⦌)).toOrderHom ((cellDegeneracy n (p + 1) ε i).toOrderHom v) =
        (F.map (Prod.mkHom (SimplexCategory.σ ε) (𝟙 _) : (⦋2⦌, ⦋0⦌) ⟶ (⦋1⦌, ⦋0⦌))).toOrderHom
          (((eqToHom e).app (⦋2⦌, ⦋0⦌)).toOrderHom v) := by
    subst e
    rfl
  have base (ε : Fin 2) : cellDegeneracy n (p + 1) ε ≫ (cellIndexFunctor (p + 1) n).map
      (Prod.mkHom default default : (⦋1⦌, ⦋0⦌) ⟶ (⦋0⦌, ⦋0⦌)) = (cellIndexFunctor (p + 1) n).map
      (Prod.mkHom default default : (⦋2⦌, ⦋0⦌) ⟶ (⦋0⦌, ⦋0⦌)) := by
    rw [← Functor.map_comp]
    exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  refine CellShape.ext (NonemptyInterval.ext (Prod.ext (nat _ 0 _) (nat _ 1 _)))
    (NonemptyInterval.ext (Prod.ext (nat _ 0 _) (nat _ 1 _)))
    (SpanShape.ext (funext fun i => NonemptyInterval.ext (Prod.ext ?_ ?_)) rfl)
  · exact congrArg (fun f => SimplexCategory.Hom.toOrderHom (f i) (x.box i).fst) (base 0)
  · exact congrArg (fun f => SimplexCategory.Hom.toOrderHom (f i) (x.box i).snd) (base 1)

end HigherCat.SpanLegs
