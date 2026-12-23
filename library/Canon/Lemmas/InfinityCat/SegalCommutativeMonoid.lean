import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.Algebra.Group.Ext

/-!
# The commutative monoid of a functor that satisfies the Segal condition

Let a functor from pointed finite sets to sets identify, by the maps `ρ^i`, its value at
`{*, 1, …, n}` with the `n`-th power of its value at `{*, 1}`.  Then the map that folds `{*, 1, 2}`
onto `{*, 1}` makes the value at `{*, 1}` a commutative monoid.

Original citation: Segal, Categories and cohomology theories.
See more: Lurie, Higher Algebra, Definition 2.4.2.1, Remark 2.4.2.3 (after Segal, 1974); Lenz,
G-global homotopy theory and algebraic K-theory, arXiv:2012.12676, Definition 2.2.1; Freed, Bordism:
old and new.

## Main results

* `InfinityCat.existsUnique_commMonoid_of_segal`
-/

universe v w

open CategoryTheory

namespace InfinityCat

/-- **A functor that satisfies the Segal condition is a commutative monoid**: the value at
`{*, 1}` has exactly one structure of a commutative monoid for which the map that folds
`{*, 1, 2}` onto `{*, 1}` is the multiplication. -/
theorem existsUnique_commMonoid_of_segal (T : FinPtd.{w} ⥤ Type v)
    (hT : ∀ n : ℕ, Function.Bijective
      fun (t : T.obj (FinPtd.of n)) (i : Fin n) => T.map (FinPtd.rho n i) t) :
    ∃! _m : CommMonoid (T.obj (FinPtd.of 1)), ∀ t : T.obj (FinPtd.of 2),
      T.map (FinPtd.fold 2) t = T.map (FinPtd.rho 2 0) t * T.map (FinPtd.rho 2 1) t := by
  choose tup htup using fun n => (hT n).2
  have hrho : ∀ (n : ℕ) (x : Fin n → T.obj (FinPtd.of 1)) (i : Fin n),
      T.map (FinPtd.rho n i) (tup n x) = x i := fun n x i => congrFun (htup n x) i
  let mul : T.obj (FinPtd.of 1) → T.obj (FinPtd.of 1) → T.obj (FinPtd.of 1) := fun x y =>
    T.map (FinPtd.fold 2) (tup 2 ![x, y])
  have hfold : ∀ t : T.obj (FinPtd.of 2),
      T.map (FinPtd.fold 2) t = mul (T.map (FinPtd.rho 2 0) t) (T.map (FinPtd.rho 2 1) t) :=
    fun t => congrArg _ ((hT 2).1 (funext fun i => by
      change _ = T.map (FinPtd.rho 2 i) (tup 2 _)
      rw [hrho]
      fin_cases i <;> rfl))
  have hmul : ∀ {a : FinPtd.{w}} (f : a ⟶ FinPtd.of 2) (g g₀ g₁ : a ⟶ FinPtd.of 1) (t : T.obj a),
      f ≫ FinPtd.fold 2 = g → f ≫ FinPtd.rho 2 0 = g₀ → f ≫ FinPtd.rho 2 1 = g₁ →
        T.map g t = mul (T.map g₀ t) (T.map g₁ t) := by
    rintro a f _ _ _ t rfl rfl rfl
    simpa only [T.map_comp_apply] using hfold (T.map f t)
  let one : T.obj (FinPtd.of 1) := T.map (FinPtd.fold 0) (tup 0 ![])
  have comm : ∀ x y, mul x y = mul y x := fun x y => by
    have h := hmul (![some (1 : Fin 2), some (0 : Fin 2)] : FinPtd.of.{w} 2 ⟶ FinPtd.of 2)
      (FinPtd.fold.{w} 2) (FinPtd.rho.{w} 2 1) (FinPtd.rho.{w} 2 0) (tup 2 ![x, y])
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl)
    rwa [hrho, hrho] at h
  have assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z) := fun x y z => by
    let t := tup 3 ![x, y, z]
    have h₁ := hmul (![some (0 : Fin 2), some (0 : Fin 2), some (1 : Fin 2)] :
      FinPtd.of.{w} 3 ⟶ FinPtd.of 2) (FinPtd.fold.{w} 3) ![some (0 : Fin 1), some (0 : Fin 1), none]
      (FinPtd.rho.{w} 3 2) t (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl)
    have h₂ := hmul (![some (0 : Fin 2), some (1 : Fin 2), some (1 : Fin 2)] :
      FinPtd.of.{w} 3 ⟶ FinPtd.of 2) (FinPtd.fold.{w} 3) (FinPtd.rho.{w} 3 0)
      ![none, some (0 : Fin 1), some (0 : Fin 1)] t (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    have h₃ := hmul (![some (0 : Fin 2), some (1 : Fin 2), none] :
      FinPtd.of.{w} 3 ⟶ FinPtd.of 2) ![some (0 : Fin 1), some (0 : Fin 1), none]
      (FinPtd.rho.{w} 3 0) (FinPtd.rho.{w} 3 1) t (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    have h₄ := hmul (![none, some (0 : Fin 2), some (1 : Fin 2)] :
      FinPtd.of.{w} 3 ⟶ FinPtd.of 2) ![none, some (0 : Fin 1), some (0 : Fin 1)]
      (FinPtd.rho.{w} 3 1) (FinPtd.rho.{w} 3 2) t (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    have h := h₁.symm.trans h₂
    rw [h₃, h₄, show T.map (FinPtd.rho.{w} 3 0) t = x from hrho 3 _ 0,
      show T.map (FinPtd.rho.{w} 3 1) t = y from hrho 3 _ 1,
      show T.map (FinPtd.rho.{w} 3 2) t = z from hrho 3 _ 2] at h
    exact h
  have one_mul : ∀ x, mul one x = x := fun x => by
    let z : FinPtd.of.{w} 1 ⟶ FinPtd.of 0 := fun _ => none
    have hz : T.map (z ≫ FinPtd.fold.{w} 0) x = one :=
      (T.map_comp_apply z (FinPtd.fold.{w} 0) x).trans
        (congrArg (T.map (FinPtd.fold.{w} 0)) ((hT 0).1 (funext fun i => i.elim0)))
    let u : FinPtd.of.{w} 1 ⟶ FinPtd.of 2 := fun _ => some (1 : Fin 2)
    have h := hmul u (𝟙 (FinPtd.of 1)) (z ≫ FinPtd.fold.{w} 0) (𝟙 (FinPtd.of 1)) x
      (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl)
      (by funext i; fin_cases i; rfl)
    rw [hz, T.map_id_apply] at h
    exact h.symm
  refine ⟨{ mul := mul, mul_assoc := assoc, one := one, one_mul := one_mul,
            mul_one := fun x => (comm x one).trans (one_mul x), mul_comm := comm }, hfold,
    fun m hm => CommMonoid.ext (funext fun x => funext fun y => ?_)⟩
  have h := hm (tup 2 ![x, y])
  rw [hrho, hrho] at h
  exact h.symm

end InfinityCat
