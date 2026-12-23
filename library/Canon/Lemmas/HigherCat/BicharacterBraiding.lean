import Canon.Lemmas.HigherCat.BicharacterDelooping
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Eckmann–Hilton argument in the categorical group of multiplication of integers

For the bicharacter `(a, b) ↦ a * b` of the integers, the grids with `1` at two opposite corners
are exchanged, after composition in the first direction, by an arrow whose composite in the
second direction is `-1`; after composition in the second direction they are equal.

## Main definitions and results

* `HigherCat.Bicharacter.stepGrid`, `HigherCat.Bicharacter.unitCell`: the grids and their cells.
* `HigherCat.Bicharacter.exchangeHom`, `HigherCat.Bicharacter.exchangeHom_long`: the arrow and its
  value.
* `HigherCat.Bicharacter.edgeValue`: the function of pairs on an edge of a nerve.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bicharacter

/-- Multiplication of integers as a bicharacter. -/
abbrev intMul : ℤ →+ ℤ →+ ℤ := AddMonoidHom.mul

/-- The `i`-th step of two steps. -/
abbrev stepVertex (i : Fin 2) : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  SimplexCategory.subinterval (n := 2) i 1 (by omega)

/-- The long edge of two steps. -/
abbrev longVertex : Fin 2 → Fin 3 := ((SimplexCategory.δ 1 : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌)).toOrderHom

/-- A `1` on one of two steps. -/
def stepElt (i : Fin 2) : Twisted intMul (Fin 3) :=
  Twisted.ofPotential (if i = 0 then ![0, 1, 1] else ![0, 0, 1])

/-- A `1` at the places `(0, i)` and `(1, i')` of a grid. -/
def stepGrid (i i' : Fin 2) : Config intMul (Fin 3) (Fin 3) :=
  Config.ofPotential ![1, stepElt i, stepElt i * stepElt i'] (by revert i i'; decide +kernel)

/-- The cell `1`. -/
def oneCell : Config intMul (Fin 2) (Fin 2) :=
  Config.ofPotential ![1, Twisted.ofPotential ![0, 1]] (by decide +kernel)

/-- The unit cell. -/
def unitCell : Config intMul (Fin 2) (Fin 2) :=
  ⟨fun _ _ => 1, fun _ _ _ => mul_one 1, fun _ _ _ => rfl⟩

theorem restrict_eq_of_root {P Q : Type} {s t : Config intMul P Q} (o : P)
    (hx : ∀ p i j, (s.g o p).x i j = (t.g o p).x i j)
    (hφ : ∀ p i j k, (s.g o p).φ i j k = (t.g o p).φ i j k) : s = t :=
  Config.ext (s.isPairFun.ext_of_root t.isPairFun o fun p =>
    Twisted.ext (funext fun i => funext fun j => hx p i j)
      (funext fun i => funext fun j => funext fun k => hφ p i j k))

/-- The cells of the grid with generators at `(0, i)` and `(1, i')`. -/
theorem restrict_stepGrid (i i' p q : Fin 2) :
    (Config.restrict ((stepVertex p).toOrderHom : Fin 2 → Fin 3)
      ((stepVertex q).toOrderHom : Fin 2 → Fin 3)).obj (stepGrid i i') =
        if (p = 0 ∧ q = i) ∨ (p = 1 ∧ q = i') then oneCell else unitCell := by
  refine restrict_eq_of_root (0 : Fin 2) ?_ ?_ <;>
    revert i i' p q <;> decide +kernel

/-- Composed in the second direction, the diagonal and the antidiagonal agree. -/
theorem restrict_stepGrid_swap :
    (Config.restrict id longVertex).obj (stepGrid 1 0) =
      (Config.restrict id longVertex).obj (stepGrid 0 1) := by
  refine restrict_eq_of_root (0 : Fin 3) ?_ ?_ <;> decide +kernel

/-- The function of pairs whose coboundary exchanges the two orders of the product. -/
def exchange : Fin 3 → Fin 3 → ℤ := fun p q =>
  ((stepElt 0 * stepElt 1)⁻¹ * (stepElt 1 * stepElt 0)).φ p q 1

theorem exchange_step (j : Fin 2) :
    ∀ p q : Fin 2, exchange ((stepVertex j).toOrderHom p) ((stepVertex j).toOrderHom q) = 0 := by
  revert j
  decide +kernel

/-- The arrow between the composites in the first direction of the diagonal and of the
antidiagonal. -/
def exchangeHom : (Config.restrict longVertex id).obj (stepGrid 0 1) ⟶
    (Config.restrict longVertex id).obj (stepGrid 1 0) :=
  Config.homOfRoot (0 : Fin 2) (fun p => if p = 0 then 0 else exchange) fun p => by
    fin_cases p
    · show ((Config.restrict longVertex id).obj (stepGrid 1 0)).g 0 0 =
        ((Config.restrict longVertex id).obj (stepGrid 0 1)).g 0 0 * Twisted.coboundary (0 : _)
      rw [IsPairFun.apply_self (Config.isPairFun _), IsPairFun.apply_self (Config.isPairFun _),
        Twisted.coboundary_zero, one_mul]
    · show (1 : Twisted intMul (Fin 3))⁻¹ * (stepElt 1 * stepElt 0) =
        (1 : Twisted intMul (Fin 3))⁻¹ * (stepElt 0 * stepElt 1) *
          Twisted.coboundary exchange
      rw [inv_one, one_mul, one_mul]
      exact Twisted.eq_mul_coboundary_of_x_eq
        (by rw [Twisted.mul_x, Twisted.mul_x, add_comm]) 1

theorem exchangeHom_step (j p q i i' : Fin 2) :
    exchangeHom.1 p q ((stepVertex j).toOrderHom i) ((stepVertex j).toOrderHom i') = 0 := by
  have h := exchange_step j i i'
  show (-(if p = 0 then (0 : Fin 3 → Fin 3 → ℤ) else exchange) +
    if q = 0 then 0 else exchange) ((stepVertex j).toOrderHom i) ((stepVertex j).toOrderHom i') = 0
  split_ifs <;> simp [h]

/-- Composed in both directions the arrow is `-1`. -/
theorem exchangeHom_long : exchangeHom.1 0 1 (longVertex 0) (longVertex 1) = -1 := by
  show (-(if (0 : Fin 2) = 0 then (0 : Fin 3 → Fin 3 → ℤ) else exchange) +
    if (1 : Fin 2) = 0 then 0 else exchange) (longVertex 0) (longVertex 1) = -1
  decide +kernel

/-- The function of pairs on an edge of a nerve of configurations. -/
def edgeValue {A B : Type u} [AddCommGroup A] [AddCommGroup B] {c : A →+ A →+ B} {P Q : Type}
    (e : (nerve (Config c P Q)) _⦋1⦌) : P → P → Q → Q → B :=
  (ComposableArrows.map' e 0 1).1

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {c : A →+ A →+ B} {P Q : Type}

theorem edgeValue_δ_one (s : (nerve (Config c P Q)) _⦋2⦌) :
    edgeValue ((nerve (Config c P Q)).δ 1 s) =
      edgeValue ((nerve (Config c P Q)).δ 2 s) + edgeValue ((nerve (Config c P Q)).δ 0 s) :=
  congrArg Subtype.val (ComposableArrows.map'_comp s 0 1 2)

theorem edgeValue_σ (v : (nerve (Config c P Q)) _⦋0⦌) :
    edgeValue ((nerve (Config c P Q)).σ 0 v) = 0 := by
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective v
  erw [nerve.σ_zero_nerveEquiv_symm]
  rfl

/-- An edge on which the function of pairs vanishes is degenerate. -/
theorem exists_σ_eq_of_edgeValue_eq_zero (e : (nerve (Config c P Q)) _⦋1⦌)
    (h : edgeValue e = 0) : ∃ v, (nerve (Config c P Q)).σ 0 v = e := by
  obtain ⟨s, t, k, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h' : k.1 = 0 := h
  obtain rfl : s = t := Config.ext (funext fun p => funext fun q => by
    rw [k.2.2 p q, h', Pi.zero_apply, Pi.zero_apply, Twisted.coboundary_zero, mul_one])
  refine ⟨nerveEquiv.symm s, ?_⟩
  erw [nerve.σ_zero_nerveEquiv_symm]
  exact congrArg _ (Subtype.ext h'.symm)

end HigherCat.Bicharacter
