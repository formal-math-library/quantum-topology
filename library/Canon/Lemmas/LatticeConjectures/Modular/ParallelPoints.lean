import Canon.Lemmas.LatticeConjectures.Modular.Parallel
import Canon.Lemmas.LatticeConjectures.Modular.PlanarStep

/-!
# Parallel pieces of curve

Two parallel pieces of curve with labels `s`, `t` fuse into one with a label `u` of their product.
At an exit the two points, `s` on the left, receive `u` by a splitting; at an entry the order is
reversed and they receive `T.dual u` by the dual splitting. These fusions are complete
at either kind of point, and the two nested cups are the sum over the channels of the
cup of `u` followed by the fusions at its ends.

## Main results

* `LatticeConjectures.Modular.nestedCup_eq_sum_exit`,
  `LatticeConjectures.Modular.nestedCup_eq_sum_entry`: parallel cups fuse.
* `LatticeConjectures.Modular.sum_adjointHom_pointFuse_comp`: complete.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The left one of two parallel points of the labels `s` and `t`. -/
abbrev parallelLeft (s t : M) (e : Bool) : M × Bool := (bif e then s else t, e)

/-- The right one of two parallel points of the labels `s` and `t`. -/
abbrev parallelRight (s t : M) (e : Bool) : M × Bool := (bif e then t else s, e)

/-- A point of a channel fused into two parallel points. -/
noncomputable def pointFuse {s t u : M} (i : T.V s t u) :
    ∀ e : Bool, pointObj T (u, e) ⟶
      pointObj T (parallelLeft s t e) ⊗ pointObj T (parallelRight s t e)
  | true => splitting i
  | false => splittingDual i

/-- The fusions into two parallel points are complete. -/
theorem sum_adjointHom_pointFuse_comp (s t : M) (e : Bool) :
    ∑ u, ∑ i : T.V s t u, adjointHom (pointFuse i e) ≫ pointFuse i e =
      𝟙 (pointObj T (parallelLeft s t e) ⊗ pointObj T (parallelRight s t e)) := by
  cases e
  · simp only [pointFuse, ← fusionDual_eq_adjointHom]
    exact sum_fusionDual_comp_splittingDual s t
  · exact sum_adjointHom_splitting_comp s t

/-- Two nested cups, the one at `p` outside. -/
noncomputable def nestedCup (p q : M × Bool) :
    𝟙_ T.Obj ⟶ (pointObj T p ⊗ pointObj T q) ⊗
      (pointObj T (opposite q) ⊗ pointObj T (opposite p)) :=
  cup p ≫ (pointObj T p ◁ cupInsert q (pointObj T (opposite p))) ≫ (α_ _ _ _).inv

/-- Two nested cups that start at exits are the nested creation. -/
theorem nestedCup_exit (s t : M) :
    nestedCup (T := T) (s, true) (t, true) = nestedCoevaluation s t := by
  simp only [nestedCup, nestedCoevaluation, cup, cupInsert]
  monoidal

/-- Two nested cups that start at entries are the adjoint of the nested annihilation. -/
theorem nestedCup_entry (s t : M) :
    nestedCup (T := T) (t, false) (s, false) = adjointHom (nestedEvaluation s t) := by
  simp only [nestedCup, nestedEvaluation, cup, cupInsert, adjointHom_comp, adjointHom_whiskerLeft,
    adjointHom_whiskerRight, adjointHom_leftUnitor,
    show ∀ X Y Z : T.Obj, adjointHom (α_ X Y Z).inv = (α_ X Y Z).hom from
      fun X Y Z => (isUnitaryIso_associator X Y Z).symm,
    show ∀ X Y Z : T.Obj, adjointHom (α_ X Y Z).hom = (α_ X Y Z).inv from
      fun X Y Z => isUnitaryIso_associator X Y Z, Category.assoc]
  rfl

/-- Parallel cups that start at exits fuse: two nested cups are the sum over the channels of the
single cup followed by the fusions at its two ends. -/
theorem nestedCup_eq_sum_exit (s t : M) :
    nestedCup (T := T) (s, true) (t, true) =
      ∑ u, ∑ i : T.V s t u, cup (u, true) ≫ (pointFuse i true ⊗ₘ pointFuse i false) :=
  (nestedCup_exit s t).trans (nestedCoevaluation_eq_sum s t)

/-- Parallel cups that start at entries fuse in the same way. -/
theorem nestedCup_eq_sum_entry (s t : M) :
    nestedCup (T := T) (t, false) (s, false) =
      ∑ u, ∑ i : T.V s t u, cup (u, false) ≫ (pointFuse i false ⊗ₘ pointFuse i true) :=
  (nestedCup_entry s t).trans (adjointHom_nestedEvaluation_eq_sum s t)

/-- Parallel caps at exits see one channel: the fusions at the two ends must agree. -/
theorem pointFuse_tensor_adjointHom_nestedCup_exit {s t u : M} (i j : T.V s t u) :
    (pointFuse i true ⊗ₘ pointFuse j false) ≫
        adjointHom (nestedCup (T := T) (s, true) (t, true)) =
      (if i = j then (1 : ℂ) else 0) • adjointHom (cup (u, true)) := by
  rw [nestedCup_exit, adjointHom_nestedCoevaluation_eq_sum]
  change (splitting i ⊗ₘ splittingDual j) ≫ _ = _ • adjointHom (labelCoevaluation u)
  simp only [Preadditive.comp_sum]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single i]
  · rw [tensorHom_comp_tensorHom_assoc, FusionTheory.splitting_comp_adjointHom,
      splittingDual_comp_adjointHom, if_pos rfl, one_smul, id_tensorHom,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, whiskerLeft_id, Category.id_comp]
    simp only [eq_comm (a := i)]
  · intro k _ hk
    rw [tensorHom_comp_tensorHom_assoc, FusionTheory.splitting_comp_adjointHom i k,
      if_neg (Ne.symm hk)]
    simp
  · simp
  · intro v _ hv
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [tensorHom_comp_tensorHom_assoc,
      hom_simpleObj_eq_zero (Ne.symm hv) (splitting i ≫ adjointHom (splitting k))]
    simp
  · simp

/-- Parallel caps at entries see one channel: the fusions at the two ends must agree. -/
theorem pointFuse_tensor_adjointHom_nestedCup_entry {s t u : M} (i j : T.V s t u) :
    (pointFuse i false ⊗ₘ pointFuse j true) ≫
        adjointHom (nestedCup (T := T) (t, false) (s, false)) =
      (if j = i then (1 : ℂ) else 0) • adjointHom (cup (u, false)) := by
  rw [nestedCup_entry, adjointHom_adjointHom]
  change (splittingDual i ⊗ₘ splitting j) ≫ _ = _ • adjointHom (adjointHom (labelEvaluation u))
  rw [adjointHom_adjointHom]
  exact splitting_tensor_nestedEvaluation i j

end LatticeConjectures.Modular
