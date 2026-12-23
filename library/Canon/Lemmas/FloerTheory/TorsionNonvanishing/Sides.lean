/-
The twisted counts with a given exponent at the newest pair of turn points.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Algebra
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Twisted

/-!
# Discs on the two sides of the step

The units of the twisting sit at pairs of points, the inverse at the left one and the unit at the
right one, so a class has the weight `∏ u_i ^ (n(R i) - n(L i))`.  In the step the discs are
sorted by the difference at the last pair, zero or one, and weighted by the other units.

## Main definitions

* `FloerTheory.TorsionNonvanishing.turnUnits`: the units at the points.
* `FloerTheory.TorsionNonvanishing.sideMatrix`: the counts of one difference at the last pair.

## Main results

* `FloerTheory.TorsionNonvanishing.weight_turnUnits`: the weight of exponents.
-/

open Set Finset HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Weighted (weight)
open scoped Manifold

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- The units at the left and right points of `m` pairs. -/
def turnUnits (m : ℕ) : Fin (m + m) → Tower m :=
  Fin.append (fun i => (((towerUnit m i)⁻¹ : (Tower m)ˣ) : Tower m)) fun i => towerUnit m i

/-- At `u = 1` all of them are one. -/
theorem atOne_turnUnits (m : ℕ) : atOne m ∘ turnUnits m = fun _ => 1 := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    have e : Units.map (atOne m : Tower m →* ZMod 2) (towerUnit m i) = 1 :=
      Units.ext (atOne_towerUnit m i)
    rw [Function.comp_apply, turnUnits, Fin.append_left]
    exact congrArg Units.val ((map_inv (Units.map (atOne m : Tower m →* ZMod 2)) _).trans
      (by rw [e, inv_one]))
  | right i => rw [Function.comp_apply, turnUnits, Fin.append_right, atOne_towerUnit]

/-- The weight of exponents is the product of the units to the differences. -/
theorem weight_turnUnits {m : ℕ} (k : Fin (m + m) →₀ ℕ) :
    weight (turnUnits m) k =
      ((∏ i, towerUnit m i ^ ((k (Fin.natAdd m i) : ℤ) - k (Fin.castAdd m i)) : (Tower m)ˣ) :
        Tower m) := by
  rw [weight, Fin.prod_univ_add, Units.coe_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [turnUnits, Fin.append_left, Fin.append_right, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast,
    zpow_natCast, inv_pow]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d m : ℕ} (α β : Fin d → Circle → S) (L R : Fin (m + 1) → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The counts of the discs whose difference at the last pair is one (`b`) or zero, weighted by
the other units. -/
def sideMatrix (G : Set (Gen α β)) (b : Bool) : Matrix G G (Tower m) :=
  Matrix.of fun y x => ∑ᶠ t : {t : Disc α β J x.1 y.1 //
      exponent α β (Fin.append L R) t.1.1 (Fin.natAdd (m + 1) (Fin.last m)) =
        exponent α β (Fin.append L R) t.1.1 (Fin.castAdd (m + 1) (Fin.last m)) + b.toNat},
    weight (turnUnits m)
      (exponent α β (Fin.append (L ∘ Fin.castSucc) (R ∘ Fin.castSucc)) t.1.1.1)

end FloerTheory.TorsionNonvanishing
