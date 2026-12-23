import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.FurtherNotions.CompositeChains.BarFactorisations
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.Data.Finset.Sort

/-!
# The bar construction is cofinal among the factorisations

The bar construction, as a functor from `Δ` to the factorisations of the morphism onto the end
points of `[2]`, is a left adjoint: its right adjoint takes a factorisation to its places of the
value `1`.  So the nerve of the opposite functor is cofinal.

## Main results

* `FurtherNotions.CompositeChains.isLeftAdjoint_barActCell`
* `FurtherNotions.CompositeChains.isCofinal_nerveMap_barActCell`
-/

universe u

open CategoryTheory Limits Simplicial InfinityCat InfinityCat.DeltaN

namespace FurtherNotions.CompositeChains

variable {a : ActCell endPoints.{u}}

/-- Places of the value `1`, in their order, give a morphism from the bar construction. -/
theorem exists_hom_barActCell {k : ℕ} (φ : Fin (k + 1) →o Fin ((a.mid.shape 0).len + 1))
    (hφ : ∀ l, (a.cell 0).toOrderHom (φ l) = 1) :
    ∃ g : barActCell.{u}.obj (of fun _ => ⦋k⦌) ⟶ a,
      ∀ l : Fin (k + 1), (g.1 0).toOrderHom l.castSucc.succ = φ l := by
  let ψ : Fin (k + 3) → Fin ((a.mid.shape 0).len + 1) :=
    Fin.cases 0 (Fin.lastCases (Fin.last _) φ)
  have hl (l : Fin (k + 1)) : ψ l.castSucc.succ = φ l := by simp [ψ]
  have he : ψ (Fin.last _).succ = Fin.last _ := by simp only [ψ, Fin.cases_succ, Fin.lastCases_last]
  have hm : Monotone ψ := by
    intro i j hij
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j =>
        induction j using Fin.lastCases with
        | last => exact he ▸ Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (by simp [Fin.le_def]; omega)
          | cast i =>
            rw [hl, hl]
            exact φ.monotone (by simpa using hij)
  refine ⟨⟨fun i => Subsingleton.elim 0 i ▸ SimplexCategory.Hom.mk ⟨ψ, hm⟩, funext fun i => ?_,
    funext fun i => ?_⟩, hl⟩ <;>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_)) <;>
    obtain rfl : i = 0 := Subsingleton.elim i 0
  · fin_cases x
    · exact (a.2.1 0).1.symm
    · exact he.trans (a.2.1 0).2.symm
  · have key : ∀ x : Fin (k + 3), (a.cell 0).toOrderHom (ψ x) = barCellFun k x := fun x => by
      induction x using Fin.cases with
      | zero => exact cell_zero
      | succ x =>
        induction x using Fin.lastCases with
        | last => exact (congrArg _ he).trans (cell_last.trans (barCellFun_last k).symm)
        | cast x => exact (congrArg _ (hl x)).trans ((hφ x).trans (barCellFun_mid k x).symm)
    exact key x

/-- A morphism from the bar construction is given by its values at the points in the middle. -/
theorem hom_ext_barActCell {X : DeltaN.{u} 1} {g g' : barActCell.obj X ⟶ a}
    (h : ∀ l : Fin ((X.shape 0).len + 1),
      (g.1 0).toOrderHom l.castSucc.succ = (g'.1 0).toOrderHom l.castSucc.succ) : g = g' := by
  refine Subtype.ext (funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  obtain rfl : k = 0 := Subsingleton.elim k 0
  refine funext fun x : Fin ((X.shape 0).len + 3) => ?_
  induction x using Fin.cases with
  | zero => exact (hom_zero g 0).trans (hom_zero g' 0).symm
  | succ x =>
    induction x using Fin.lastCases with
    | last => exact (hom_last g 0).trans (hom_last g' 0).symm
    | cast x => exact h x

/-- The bar construction is a left adjoint. -/
instance isLeftAdjoint_barActCell : barActCell.{u}.IsLeftAdjoint := by
  refine isLeftAdjoint_iff_hasTerminal_costructuredArrow.2 fun a => ?_
  let S : Finset (Fin ((a.mid.shape 0).len + 1)) := {j | (a.cell 0).toOrderHom j = 1}
  obtain ⟨j, hj⟩ := exists_toOrderHom_eq_one (a.cell 0) (a.2.2.1 0) cell_zero cell_last
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Finset.card_ne_zero_of_mem
    (show j ∈ S from Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
  let e := S.orderIsoOfFin hm
  obtain ⟨g, hg⟩ := exists_hom_barActCell (a := a) (k := m)
    ⟨fun l => e l, fun i j h => e.monotone h⟩ fun l => (Finset.mem_filter.1 (e l).2).2
  have hS {X : DeltaN.{u} 1} (f : barActCell.obj X ⟶ a) (l : Fin ((X.shape 0).len + 1)) :
      (f.1 0).toOrderHom l.castSucc.succ ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, cell_hom_mid f l⟩
  have hmap {X : DeltaN.{u} 1} (f : X ⟶ of fun _ => ⦋m⦌) (l : Fin ((X.shape 0).len + 1)) :
      ((barActCell.map f ≫ g).1 0).toOrderHom l.castSucc.succ = e ((f 0).toOrderHom l) :=
    (congrArg (g.1 0).toOrderHom (barFun_mid (f 0).toOrderHom l)).trans (hg _)
  let F (c : CostructuredArrow barActCell a) : c.left ⟶ of fun _ => ⦋m⦌ := fun k =>
    Subsingleton.elim 0 k ▸ SimplexCategory.Hom.mk ⟨fun l => e.symm ⟨_, hS c.hom l⟩, fun i j h =>
      e.symm.monotone ((c.hom.1 0).toOrderHom.monotone
        (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 h)))⟩
  refine IsTerminal.hasTerminal (X := CostructuredArrow.mk g) (IsTerminal.ofUniqueHom
    (fun c => CostructuredArrow.homMk (F c) (hom_ext_barActCell fun l => (hmap _ l).trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨_, hS c.hom l⟩)))) fun c f => ?_)
  refine CostructuredArrow.hom_ext _ _ (funext fun k => SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun l => ?_)))
  obtain rfl : k = 0 := Subsingleton.elim k 0
  refine e.injective (Subtype.ext ((hmap f.left l).symm.trans (Eq.trans ?_
    (congrArg Subtype.val (e.apply_symm_apply ⟨_, hS c.hom l⟩)).symm)))
  exact congrArg (fun φ => (φ.1 0).toOrderHom l.castSucc.succ) (CostructuredArrow.w f)

/-- **The bar construction is cofinal** among the factorisations of the morphism onto the end
points of `[2]`. -/
theorem isCofinal_nerveMap_barActCell : IsCofinal (nerveMap barActCell.{u}.op) :=
  isCofinal_nerveMap_of_adjunction (Adjunction.ofIsLeftAdjoint barActCell.{u}).op

end FurtherNotions.CompositeChains
