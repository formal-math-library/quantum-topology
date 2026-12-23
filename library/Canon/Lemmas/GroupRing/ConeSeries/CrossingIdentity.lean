import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The linear identity behind crossing changes

Let `P` be a Laurent polynomial in `u`, `v`.  If its restriction to the filling slope `q`,
`P(v^{-q}, v)`, is `(v - 1) A` and its restriction `P(u, 1)` is `(u - 1) A∞`, then
`A(1) = A₀(1) - q A∞(1)`: the values at `1` are linear in the slope, whatever `P` is.  This is
the skein relation between the two sides of a crossing change and the smoothing.
-/

namespace GroupRing

variable {R : Type*} [CommRing R]

/-- The first moment `∑ φ(a) x_a` of a Laurent polynomial along `φ`. -/
private def moment {G : Type*} (φ : G → ℤ) (x : AddMonoidAlgebra R G) : R :=
  x.coeff.sum fun a r => (φ a : R) * r

private theorem moment_mapDomain {G H : Type*} (π : G → H) (φ : H → ℤ)
    (x : AddMonoidAlgebra R G) :
    moment φ (AddMonoidAlgebra.mapDomain π x) = moment (fun a => φ (π a)) x := by
  simp only [moment, AddMonoidAlgebra.mapDomain]
  exact Finsupp.sum_mapDomain_index (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _

/-- The value at `1` of a Laurent polynomial. -/
private def total (x : AddMonoidAlgebra R ℤ) : R :=
  x.coeff.sum fun _ r => r

private theorem moment_single_sub_one_mul (A : AddMonoidAlgebra R ℤ) :
    moment id ((AddMonoidAlgebra.single 1 1 - 1) * A) = total A := by
  have hadd : ∀ x y : AddMonoidAlgebra R ℤ, moment id (x + y) = moment id x + moment id y :=
    fun x y => Finsupp.sum_add_index' (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp [moment, total]
  | add x y hx hy =>
    rw [mul_add, hadd, hx, hy]
    exact (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm
  | single a r =>
    have h : moment id (AddMonoidAlgebra.single (a + 1) r) =
        moment id ((AddMonoidAlgebra.single 1 1 - 1) * AddMonoidAlgebra.single a r) +
          moment id (AddMonoidAlgebra.single a r) := by
      rw [← hadd, sub_mul, one_mul, sub_add_cancel, AddMonoidAlgebra.single_mul_single, one_mul,
        add_comm]
    simp only [moment, total, AddMonoidAlgebra.coeff_single, id_eq,
      Finsupp.sum_single_index, mul_zero, Int.cast_add, Int.cast_one] at h ⊢
    linear_combination -h

/-- **Linearity in the filling slope**: if `P(v^{-q}, v) = (v - 1) A` for a slope `q`,
`P(1, v) = (v - 1) A₀` and `P(u, 1) = (u - 1) A∞`, then `A(1) = A₀(1) - q A∞(1)`. -/
theorem sum_coeff_eq_sub_intCast_mul (P : AddMonoidAlgebra R (ℤ × ℤ)) (q : ℤ)
    {A A₀ Ainf : AddMonoidAlgebra R ℤ}
    (hA : AddMonoidAlgebra.mapDomain (fun x : ℤ × ℤ => x.2 - q * x.1) P =
      (AddMonoidAlgebra.single 1 1 - 1) * A)
    (hA₀ : AddMonoidAlgebra.mapDomain Prod.snd P = (AddMonoidAlgebra.single 1 1 - 1) * A₀)
    (hAinf : AddMonoidAlgebra.mapDomain Prod.fst P =
      (AddMonoidAlgebra.single 1 1 - 1) * Ainf) :
    (A.coeff.sum fun _ r => r) =
      (A₀.coeff.sum fun _ r => r) - q * (Ainf.coeff.sum fun _ r => r) := by
  show total A = total A₀ - q * total Ainf
  rw [← moment_single_sub_one_mul, ← hA, ← moment_single_sub_one_mul, ← hA₀,
    ← moment_single_sub_one_mul, ← hAinf, moment_mapDomain, moment_mapDomain, moment_mapDomain]
  simp only [moment, id_eq, Finsupp.mul_sum, Int.cast_sub, Int.cast_mul]
  rw [← Finsupp.sum_sub]
  exact Finsupp.sum_congr fun a _ => by ring

end GroupRing
