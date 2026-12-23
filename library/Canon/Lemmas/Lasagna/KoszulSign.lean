/-
Elementary properties of the Koszul sign of a renumbering.
-/
import Canon.Lasagna.Theory

/-!
# The Koszul sign of a renumbering

* `Lasagna.koszulSign_eq_one`: the sign is `1` when every pair of labels has an even product of
  homological degrees.
* `Lasagna.koszulSign_of_strictMono`: a renumbering that keeps the order has sign `1`.
* `Lasagna.koszulSign_mul_self`: the sign squares to `1`.
-/

namespace Lasagna

variable {ι ι' : Type} [Fintype ι] [LinearOrder ι] [LinearOrder ι']

/-- If every pair of labels has an even product of homological degrees, renumbering costs no
sign. -/
theorem koszulSign_eq_one {e : ι ≃ ι'} {d : ι → ℤ × ℤ}
    (h : ∀ i j, i < j → e j < e i → Even ((d i).1 * (d j).1)) : koszulSign e d = 1 := by
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  split_ifs with hij
  · exact Even.neg_one_zpow (h i j hij.1 hij.2)
  · rfl

/-- A renumbering that keeps the order costs no sign. -/
theorem koszulSign_of_strictMono {e : ι ≃ ι'} (he : StrictMono e) (d : ι → ℤ × ℤ) :
    koszulSign e d = 1 :=
  koszulSign_eq_one fun _ _ hij hji => absurd (he hij) hji.asymm

/-- The identity renumbering costs no sign. -/
theorem koszulSign_refl (d : ι → ℤ × ℤ) : koszulSign (Equiv.refl ι) d = 1 :=
  koszulSign_of_strictMono strictMono_id d

/-- With at most one label no renumbering costs a sign. -/
theorem koszulSign_of_subsingleton [Subsingleton ι] (e : ι ≃ ι') (d : ι → ℤ × ℤ) :
    koszulSign e d = 1 :=
  koszulSign_eq_one fun i j hij _ => absurd (Subsingleton.elim i j) hij.ne

/-- The sign squares to `1`, as an integer. -/
theorem koszulSign_mul_self (e : ι ≃ ι') (d : ι → ℤ × ℤ) :
    (koszulSign e d : ℤ) * (koszulSign e d : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

end Lasagna
