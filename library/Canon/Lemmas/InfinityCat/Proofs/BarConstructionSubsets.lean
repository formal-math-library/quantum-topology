import Canon.InfinityCat.ModulePair
import Canon.Lemmas.InfinityCat.BimodulePair
import Canon.Lemmas.InfinityCat.CutAxis

/-!
# The steps of the bar construction as downward-closed subsets

The object `[a + 2]` of the two-sided bar construction has `a + 2` steps, one for each
downward-closed subset of `[a]`.  The cut functor takes the map `[a + 2] ⟶ [2]` to the inclusion of
the empty and of the full subset, and the shifted copy of a monotone map to the inverse images.  So
the bar construction gives the same semi-inert maps as the downward-closed subsets.

## Main results

* `InfinityCat.DeltaN.cut_map_eq_some_of_one`: the cut functor on a monotone map.
* `InfinityCat.DeltaN.bar_op_cutArrow`: the two functors to the semi-inert maps are equal.
-/

universe u

open CategoryTheory Opposite

namespace InfinityCat

namespace FinPtd.SemiInertArrow

/-- Equal semi-inert maps have equal sources. -/
theorem eqToHom_left {P P' : SemiInertArrow.{u}} (h : P = P') : (eqToHom h).hom.left =
    eqToHom (congrArg (fun R : SemiInertArrow.{u} => R.obj.left) h) := by
  subst h
  rfl

/-- Equal semi-inert maps have equal targets. -/
theorem eqToHom_right {P P' : SemiInertArrow.{u}} (h : P = P') : (eqToHom h).hom.right =
    eqToHom (congrArg (fun R : SemiInertArrow.{u} => R.obj.right) h) := by
  subst h
  rfl

/-- Semi-inert maps with the same source are equal if they agree after an identification of their
targets. -/
theorem mk_eq_mk {m n n' : FinPtd.{u}} (h : n = n') {f : m ⟶ n} {f' : m ⟶ n'}
    {hf : IsSemiInert f} {hf' : IsSemiInert f'} (e : f ≫ eqToHom h = f') : mk f hf = mk f' hf' := by
  subst h e
  simp only [eqToHom_refl, Category.comp_id]

end FinPtd.SemiInertArrow

namespace DeltaN

/-- Over `Δ` the cut functor sends the step `i` of the target of a monotone map `g` to the step `j`
of its source if `g j ≤ i < g (j + 1)`. -/
theorem cut_map_eq_some_of_one {X Y : DeltaN.{u} 1} (g : X ⟶ Y) {i : Fin (numCells Y.shape)}
    {j : Fin (numCells X.shape)} (h : ∀ p : Fin (X.shape 0).len, (p : ℕ) = j →
      ((g 0).toOrderHom p.castSucc : ℕ) ≤ i ∧ (i : ℕ) < (g 0).toOrderHom p.succ) :
    (cut 1).map g.op i = some j := by
  obtain ⟨c, rfl⟩ := (cellEquiv Y.shape).surjective i
  obtain ⟨d, rfl⟩ := (cellEquiv X.shape).surjective j
  refine (cut_map_eq_some_iff g c d).2 fun k => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have key := h (d 0) (cellEquiv_one _ _).symm
  rw [cellEquiv_one] at key
  exact ⟨Fin.le_def.2 key.1, Fin.le_def.2 key.2⟩

/-- The step of the shifted copy of `f` over the step `k` is the number of elements of the inverse
image of `{0, …, k - 1}`. -/
theorem barFun_preimageCard {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) (k : Fin (b + 2)) :
    (barFun f (TwoPointed.preimageCard f k).castSucc : ℕ) ≤ k ∧
      (k : ℕ) < barFun f (TwoPointed.preimageCard f k).succ := by
  have key := TwoPointed.lt_preimageCard_iff f k
  generalize TwoPointed.preimageCard f k = p at key
  constructor
  · induction p using Fin.cases with
    | zero => exact Nat.zero_le _
    | succ l =>
      rw [← Fin.succ_castSucc, barFun_mid]
      exact (key l).1 (Nat.lt_succ_self _)
  · induction p using Fin.lastCases with
    | last =>
      rw [barFun_last]
      exact k.isLt
    | cast l =>
      rw [barFun_mid]
      exact Nat.lt_succ_of_le (not_lt.1 fun h => lt_irrefl _ ((key l).2 h))

/-- The steps of the bar construction over the two steps of `[2]` are the first and the last. -/
theorem barCellFun_ends (a : ℕ) (i : Fin 2) :
    (barCellFun a (if i = 0 then 0 else Fin.last (a + 1)).castSucc : ℕ) ≤ i ∧
      (i : ℕ) < barCellFun a (if i = 0 then 0 else Fin.last (a + 1)).succ := by
  match i with
  | 0 => exact ⟨le_rfl, (barCellFun_mid a 0).symm ▸ Nat.zero_lt_one⟩
  | 1 =>
    refine ⟨?_, (barCellFun_last a).symm ▸ Nat.one_lt_two⟩
    exact (congrArg Fin.val (barCellFun_mid a (Fin.last a))).le

/-- The bar construction has as many steps as `[a]` has downward-closed subsets. -/
theorem numCells_barOver (X : DeltaN.{u} 1) :
    numCells (barOver.obj X).left.shape = (X.shape 0).len + 2 :=
  Fin.prod_univ_one _

/-- The bar construction at `[a]` gives the inclusion of the empty and of the full subset. -/
theorem cutArrow_obj_bar (X : DeltaN.{u} 1) :
    cutArrow.obj (op (bar.obj X)) = TwoPointed.toSemiInert.obj (TwoPointed.cuts.obj (op X)) := by
  have hn : FinPtd.of.{u} (numCells (barOver.obj X).left.shape) = FinPtd.of ((X.shape 0).len + 2) :=
    congrArg FinPtd.of (numCells_barOver X)
  refine FinPtd.SemiInertArrow.mk_eq_mk hn (funext fun i : Fin 2 => ?_)
  let j : Fin ((X.shape 0).len + 2) := if i = 0 then 0 else Fin.last _
  have h : (cut 1).map (barOver.obj X).hom.op i = some (Fin.cast (numCells_barOver X).symm j) :=
    cut_map_eq_some_of_one (barOver.obj X).hom fun p hp => by
      obtain rfl : p = j := Fin.ext hp
      exact barCellFun_ends _ i
  exact (congrArg (fun z : Option _ => z.bind (eqToHom hn)) h).trans (FinPtd.eqToHom_apply hn _)

/-- **The semi-inert maps of the bar construction** are those of the downward-closed subsets. -/
theorem bar_op_cutArrow :
    bar.{u}.op ⋙ cutArrow = TwoPointed.cuts ⋙ TwoPointed.toSemiInert := by
  refine CategoryTheory.Functor.ext (fun X => cutArrow_obj_bar X.unop) fun X Y f => ?_
  refine ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ ?_ (funext fun k => ?_))
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Arrow.comp_left,
      FinPtd.SemiInertArrow.eqToHom_left]
    rfl
  simp only [ObjectProperty.FullSubcategory.comp_hom, Arrow.comp_right,
    FinPtd.SemiInertArrow.eqToHom_right]
  let k' : Fin ((X.unop.shape 0).len + 2) := Fin.cast (numCells_barOver X.unop) k
  let j := TwoPointed.preimageCard (f.unop 0).toOrderHom k'
  have h : (cut 1).map (barOver.map f.unop).left.op k =
      some (Fin.cast (numCells_barOver Y.unop).symm j) :=
    cut_map_eq_some_of_one (barOver.map f.unop).left fun p hp => by
      obtain rfl : p = j := Fin.ext hp
      exact barFun_preimageCard _ k'
  exact h.trans (FinPtd.eqToHom_comp_comp_apply _ (TwoPointed.cuts.map f).right _ k).symm

end DeltaN

end InfinityCat
