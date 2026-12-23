/-
Morphisms of type DA bimodules over the line without points that read no input.
-/
import Canon.Lemmas.FurtherTheory.BorderedKnot.BimoduleMorphisms
import Canon.Lemmas.FurtherTheory.BorderedKnot.EmptyLine
import Canon.Lemmas.FurtherTheory.BorderedKnot.OneInputMaps
import Canon.Lemmas.FurtherTheory.BorderedKnot.ShortMorphisms

/-!
# Morphisms of type D structures

A type DA bimodule whose incoming line has no points is a type D structure, on which the unit acts.
Its morphisms are matrices over the outgoing algebra, as maps that read no input.

This file contains lemmas and an auxiliary definition for them only.

## Main definitions

* `FurtherTheory.DAMaps.silent`: the maps of a matrix, which read no input.

## Main results

* `FurtherTheory.DAMaps.silent_comp`, `FurtherTheory.DAMaps.silent_diagonal`,
  `FurtherTheory.DAMaps.differential_silent`: composites, identities and differentials of these maps.
-/

namespace FurtherTheory.DAMaps

open BorderedKnot SliceAlgebra DAOperations

variable {m k : ℕ} {S : Finset ℕ} {X Y Z : DAOperations m k S 0 0 ∅}

/-- The maps of a matrix, which read no input. -/
noncomputable def silent (f : Matrix X.Gen Y.Gen (SliceAlgebra m k S)) : DAMaps X Y :=
  fun x as y => match as with
    | [] => f x y
    | _ :: _ => 0

/-- The matrix zero gives the morphism zero. -/
theorem silent_zero : silent (0 : Matrix X.Gen Y.Gen (SliceAlgebra m k S)) = 0 :=
  funext fun x => funext fun as => funext fun y => by
    match as with
    | [] => rfl
    | _ :: _ => rfl

/-- The maps of a difference. -/
theorem silent_sub (f g : Matrix X.Gen Y.Gen (SliceAlgebra m k S)) :
    silent (f - g) = silent f - silent g :=
  funext fun x => funext fun as => funext fun y => by
    match as with
    | [] => rfl
    | _ :: _ => exact (sub_zero _).symm

/-- The composite without inputs. -/
theorem comp_nil (f : DAMaps X Y) (g : DAMaps Y Z) (x : X.Gen) (z : Z.Gen) :
    f.comp g x [] z = ∑ y, f x [] y * g y [] z := by
  simp [comp]

/-- Composites are products of matrices. -/
theorem silent_comp (f : Matrix X.Gen Y.Gen (SliceAlgebra m k S))
    (g : Matrix Y.Gen Z.Gen (SliceAlgebra m k S)) : (silent f).comp (silent g) = silent (f * g) := by
  refine funext fun x => funext fun as => funext fun z => ?_
  match as with
  | [] => exact comp_nil _ _ x z
  | a :: as =>
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => ?_
    cases j with
    | zero => exact mul_zero _
    | succ j => exact zero_mul _

open Classical in
/-- The identity is the diagonal matrix of the idempotents. -/
theorem silent_diagonal :
    silent (Matrix.diagonal fun x => basisElem (PureElement.idem (X.left x))) = DAMaps.id X := by
  refine funext fun x => funext fun as => funext fun y => ?_
  match as with
  | [] => exact (Matrix.diagonal_apply _ x y).trans (if_congr (and_iff_right rfl).symm rfl rfl)
  | _ :: _ => exact (if_neg fun h => List.cons_ne_nil _ _ h.1).symm

/-- The operations read at most one unit. -/
theorem op_of_long (hX : X.IsDABimodule) (x : X.Gen) (as : List (PureElement 0 0 ∅)) (y : X.Gen)
    (h : 2 ≤ as.length) : X.op x as y = 0 := by
  match as, h with
  | a :: as, h =>
    exact hX.unit_among x _ y h
      ⟨a.left, by rw [← EmptyLine.eq_idem a a.left]; exact List.mem_cons_self⟩

/-- One unit acts as the identity. -/
theorem op_single (hX : X.IsDABimodule) (x : X.Gen) (a : PureElement 0 0 ∅) (y : X.Gen) :
    X.op x [a] y = DAMaps.id X x [] y := by
  rw [EmptyLine.eq_idem a (X.right x)]
  by_cases h : x = y
  · subst h
    exact (hX.unit_self x).trans (if_pos ⟨rfl, rfl⟩).symm
  · exact (hX.unit_other x y h).trans (if_neg fun e => h e.2).symm

/-- The differential is that of morphisms of type D structures. -/
theorem differential_silent (hX : X.IsDABimodule) (hY : Y.IsDABimodule) {d : ℤ}
    {f : Matrix X.Gen Y.Gen (SliceAlgebra m k S)} (hf : (silent f).IsMorphism d) :
    (silent f).differential = silent (f.map SliceAlgebra.differential +
      (Matrix.of (fun x z => X.op x [] z) * f + f * Matrix.of fun z y => Y.op z [] y)) := by
  refine funext fun x => funext fun as => funext fun y => ?_
  match as with
  | [] => exact differential_nil (silent f) x y
  | [a] =>
    have h1 : ∑ z, X.op x [a] z * silent f z [] y = f x y := by
      have := congrFun (congrFun (congrFun (id_comp fun x as y b hb => (hf x as y b hb).1.1) x) []) y
      rw [comp_nil] at this
      exact (Finset.sum_congr rfl fun z _ => by rw [op_single hX]).trans this
    have h2 : ∑ z, silent f x [] z * Y.op z [a] y = f x y := by
      have := congrFun (congrFun (congrFun (comp_id fun x as y b hb => (hf x as y b hb).1.2) x) []) y
      rw [comp_nil] at this
      exact (Finset.sum_congr rfl fun z _ => by rw [op_single hY]).trans this
    rw [differential_single, h1, h2]
    simp only [silent, extend_zero, map_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add]
    exact ZModModule.add_self _
  | [a, b] =>
    rw [differential_pair]
    simp only [silent, extend_zero, map_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      op_of_long hX _ [a, b] _ le_rfl, op_of_long hY _ [a, b] _ le_rfl]
  | a :: b :: c :: r =>
    refine differential_eq_zero_of_long (op_of_long hX) (op_of_long hY) (fun x as y h => ?_) x _ y
      (by simp) (by simp)
    match as, h with
    | _ :: _, _ => rfl

end FurtherTheory.DAMaps
