/-
The Kauffman polynomial of the left-handed trefoil and its Dubrovnik form from an arbitrary
diagram, and the integer powers of the exponential series.
-/
import Canon.Knot.KauffmanPolynomial
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.LinkPoly.KauffmanWitness
import Canon.Lemmas.Reidemeister.Assembly
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The Kauffman polynomials of the left-handed trefoil, from any diagram

Over the Laurent polynomials in `a` and `z` with integer coefficients, a function on diagrams
with the properties of Kauffman's invariant of regular isotopy, or of its Dubrovnik form, gives
the same normalised value `a ^ (-w(D)) * Λ(D)` on every oriented diagram `D` of one link.  For
the left-handed trefoil this value is computed from the standard diagram.

## Main results

* `LinkPoly.zpow_mul_eq_of_isDiagramOf`: the normalised value does not depend on the diagram.
* `LinkPoly.mul_zpow_mul_leftTrefoil_of_skein`: the normalised value on a diagram of the
  left-handed trefoil, for a relation `Λ(D₊) + ε Λ(D₋) = z (Λ(D₀) + ε Λ(D∞))` with `ε * ε = 1`.
* `LinkPoly.IsKauffmanLambda.zpow_mul_leftTrefoil`, `LinkPoly.IsDubrovnik.zpow_mul_leftTrefoil`,
  `LinkPoly.IsDubrovnik.zpow_mul_leftTrefoil_neg`: the cases of Kauffman's invariant and of its
  Dubrovnik form with the parameters `z` and `-z`.
* `LinkPoly.coeff_C_mul_T`, `LinkPoly.coeff_add_mul_T_add_mul_T`: the coefficients of a monomial
  in `z` and of `c₀ + c₁ z + c₂ z ^ 2`.
* `LinkPoly.coe_exp_zpow`, `LinkPoly.coeff_exp_zpow`: the series `e ^ (m h)` for an integer `m`
  and its coefficients `m ^ k / k!`.
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

open Diagram

/-- For a function `Λ` on diagrams that is unchanged by relabellings and by the second and third
Reidemeister moves and is multiplied by `a` and `a⁻¹` by the two curls, `a ^ (-w(D)) * Λ(D)` is
the same for two oriented diagrams of one link. -/
theorem zpow_mul_eq_of_isDiagramOf {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (Λ : PD → ℤ[T;T⁻¹][T;T⁻¹])
    (hinv : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar →
      (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D')
    (hpos : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl true D' →
      Λ D' = kauffmanA * Λ D)
    (hneg : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl false D' →
      Λ D' = (kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) * Λ D)
    {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} (h : D.IsDiagramOf o L)
    (h' : D'.IsDiagramOf o' L) :
    ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D =
      ((kauffmanA ^ (-D'.writhe o') : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D' := by
  have key := eq_of_planarChain_of_regular (a := kauffmanA)
    (F := fun X => ((kauffmanA ^ (-X.1.writhe X.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
      Λ X.1) hinv hpos hneg (fun _ _ _ => rfl) (h.planarChain h')
  exact key

/-- Let `Λ` be a function on diagrams with values in the Laurent polynomials in `a` and `z` that
is unchanged by relabellings and by the second and third Reidemeister moves, takes the value `1`
on a circle, is multiplied by `a` and `a⁻¹` by the two curls, and satisfies
`Λ(D₊) + ε Λ(D₋) = ζ (Λ(D₀) + ε Λ(D∞))` at every crossing, where `ε * ε = 1`.  Then on every
oriented diagram `D` of the left-handed trefoil
`ζ a ^ (-w(D)) Λ(D) = ζ ((-2 ε a ^ 2 - a ^ 4) + (a ^ 5 + ε a ^ 3) ζ + (a ^ 2 + ε a ^ 4) ζ ^ 2)`:
the relation is applied at one crossing of a curl, of the Hopf link and of the standard diagram
of the trefoil, which has writhe `-3`. -/
theorem mul_zpow_mul_leftTrefoil_of_skein (Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]) (ζ ε : ℤ[T;T⁻¹][T;T⁻¹])
    (hε : ε * ε = 1)
    (hinv : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar →
      (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D')
    (hone : ∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1)
    (hpos : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl true D' →
      Λ D' = kauffmanA * Λ D)
    (hneg : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl false D' →
      Λ D' = (kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) * Λ D)
    (hrel : ∀ Dp Dm D0 Di : PD, Dp.IsPlanar → Dm.IsPlanar → D0.IsPlanar → Di.IsPlanar →
      PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp + ε * Λ Dm = ζ * (Λ D0 + ε * Λ Di))
    {D : PD} {o : D.Orientation} (h : D.IsDiagramOf o Knot.leftTrefoil) :
    ζ * (((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D) =
      ζ * ((-2 * ε * C (T 2) - C (T 4)) + (C (T 5) + ε * C (T 3)) * ζ +
        (C (T 2) + ε * C (T 4)) * ζ ^ 2) := by
  rw [zpow_mul_eq_of_isDiagramOf Λ hinv hpos hneg h PD.isDiagramOf_trefoilCode_leftTrefoil]
  obtain ⟨-, -, k3, k4, k5⟩ := KauffmanWitness.skein_values Λ
    (kauffmanA : ℤ[T;T⁻¹][T;T⁻¹]) ((kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) ζ ε
    hinv hone hpos hneg hrel
  have ha : ((kauffmanA : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1) := rfl
  have ha' : ((kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T (-1)) := rfl
  have hw : ((kauffmanA ^
      (-(Example.trefoilCode true).writhe (Example.trefoilCodeOrientation true)) :
        (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 3) := by
    rw [Example.writhe_trefoilCode.1, neg_neg, zpow_ofNat, Units.val_pow_eq_pow_val, ha,
      ← map_pow, T_pow]
    rfl
  rw [ha, ha'] at k3 k4 k5
  rw [hw]
  change ζ * (C (T 3) * Λ KauffmanWitness.trefoilLeft) = _
  have e2 : (C (T 3) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T (-1)) = C (T 2) := by
    rw [← map_mul, ← T_add]; rfl
  have e4 : (C (T 3) : ℤ[T;T⁻¹][T;T⁻¹]) * C (T 1) = C (T 4) := by
    rw [← map_mul, ← T_add]; rfl
  have e5 : (C (T 3) : ℤ[T;T⁻¹][T;T⁻¹]) * (C (T 1) * C (T 1)) = C (T 5) := by
    rw [← map_mul, ← map_mul, ← T_add, ← T_add]; rfl
  linear_combination (ζ * C (T 3)) * k5 + (ε * ζ ^ 2 * C (T 3)) * k4 -
    (ε ^ 2 * ζ * C (T 3)) * k3 + (-ε * ζ - ε ^ 3 * ζ + ε ^ 2 * ζ ^ 3) * e2 +
    (-ε ^ 2 * ζ + ε * ζ ^ 3) * e4 + ζ ^ 2 * e5 +
    (-ε * ζ * C (T 2) - ζ * C (T 4) + ε * ζ ^ 2 * C (T 3) + ζ ^ 3 * C (T 2)) * hε

/-- The variable `z` of the Laurent polynomials in `a` and `z` is not a zero divisor. -/
theorem isLeftRegular_T_one : IsLeftRegular (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) :=
  (isUnit_T 1).isRegular.left

/-- A function with the properties of Kauffman's invariant of regular isotopy over the Laurent
polynomials in `a` and `z` gives, on every oriented diagram `D` of the left-handed trefoil,
`a ^ (-w(D)) Λ(D) = (-2 a ^ 2 - a ^ 4) + (a ^ 3 + a ^ 5) z + (a ^ 2 + a ^ 4) z ^ 2`. -/
theorem IsKauffmanLambda.zpow_mul_leftTrefoil {Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]}
    (hΛ : IsKauffmanLambda kauffmanA (T 1) Λ) {D : PD} {o : D.Orientation}
    (h : D.IsDiagramOf o Knot.leftTrefoil) :
    ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D =
      C (-2 * T 2 - T 4) + C (T 3 + T 5) * T 1 + C (T 2 + T 4) * T 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hΛ.planarForm
  have key := mul_zpow_mul_leftTrefoil_of_skein Λ (T 1) 1 (one_mul 1) h1 h2 h3 h4
    (fun Dp Dm D0 Di hp hm h0 hi hq => by
      rw [one_mul, one_mul]
      exact h5 Dp Dm D0 Di hp hm h0 hi hq) h
  have h2 : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; rfl
  refine isLeftRegular_T_one ?_
  change T 1 * _ = T 1 * _
  rw [key, h2]
  simp only [map_sub, map_add, map_mul, map_neg, map_ofNat]
  ring

/-- A function with the properties of the Dubrovnik form of Kauffman's invariant of regular
isotopy over the Laurent polynomials in `a` and `z` gives, on every oriented diagram `D` of the
left-handed trefoil,
`a ^ (-w(D)) Λ(D) = (2 a ^ 2 - a ^ 4) + (a ^ 5 - a ^ 3) z + (a ^ 2 - a ^ 4) z ^ 2`. -/
theorem IsDubrovnik.zpow_mul_leftTrefoil {Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]}
    (hΛ : IsDubrovnik kauffmanA (T 1) Λ) {D : PD} {o : D.Orientation}
    (h : D.IsDiagramOf o Knot.leftTrefoil) :
    ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D =
      C (2 * T 2 - T 4) + C (T 5 - T 3) * T 1 + C (T 2 - T 4) * T 2 := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hΛ.planarForm
  have key := mul_zpow_mul_leftTrefoil_of_skein Λ (T 1) (-1) (by ring) h1 h2 h4 h5
    (fun Dp Dm D0 Di hp hm h0 hi hq => by
      linear_combination h6 Dp Dm D0 Di hp hm h0 hi hq) h
  have h2 : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; rfl
  refine isLeftRegular_T_one ?_
  change T 1 * _ = T 1 * _
  rw [key, h2]
  simp only [map_sub, map_mul, map_ofNat]
  ring

/-- With `-z` in place of `z` in its relation, the Dubrovnik form of Kauffman's invariant gives,
on every oriented diagram `D` of the left-handed trefoil,
`a ^ (-w(D)) Λ(D) = (2 a ^ 2 - a ^ 4) - (a ^ 5 - a ^ 3) z + (a ^ 2 - a ^ 4) z ^ 2`. -/
theorem IsDubrovnik.zpow_mul_leftTrefoil_neg {Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]}
    (hΛ : IsDubrovnik kauffmanA (-(T 1)) Λ) {D : PD} {o : D.Orientation}
    (h : D.IsDiagramOf o Knot.leftTrefoil) :
    ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ D =
      C (2 * T 2 - T 4) + C (T 3 - T 5) * T 1 + C (T 2 - T 4) * T 2 := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hΛ.planarForm
  have key := mul_zpow_mul_leftTrefoil_of_skein Λ (-(T 1)) (-1) (by ring) h1 h2 h4 h5
    (fun Dp Dm D0 Di hp hm h0 hi hq => by
      linear_combination h6 Dp Dm D0 Di hp hm h0 hi hq) h
  have h2 : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; rfl
  refine isLeftRegular_T_one ?_
  change T 1 * _ = T 1 * _
  simp only [map_sub, map_mul, map_ofNat]
  linear_combination (-1 : ℤ[T;T⁻¹][T;T⁻¹]) * key + (T 1 * (C (T 2) - C (T 4))) * h2

/-- The coefficient of `z ^ l` in `c z ^ m`, for a Laurent polynomial `c` in `a`. -/
theorem coeff_C_mul_T (c : ℤ[T;T⁻¹]) (m l : ℤ) :
    (C c * T m : ℤ[T;T⁻¹][T;T⁻¹]).coeff l = if m = l then c else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The coefficients of `1`, `z` and `z ^ 2` in `c₀ + c₁ z + c₂ z ^ 2`, for Laurent polynomials
`c₀`, `c₁`, `c₂` in `a`. -/
theorem coeff_add_mul_T_add_mul_T (c₀ c₁ c₂ : ℤ[T;T⁻¹]) :
    (C c₀ + C c₁ * T 1 + C c₂ * T 2 : ℤ[T;T⁻¹][T;T⁻¹]).coeff 0 = c₀ ∧
      (C c₀ + C c₁ * T 1 + C c₂ * T 2 : ℤ[T;T⁻¹][T;T⁻¹]).coeff 1 = c₁ ∧
      (C c₀ + C c₁ * T 1 + C c₂ * T 2 : ℤ[T;T⁻¹][T;T⁻¹]).coeff 2 = c₂ := by
  have h : (C c₀ : ℤ[T;T⁻¹][T;T⁻¹]) = C c₀ * T 0 := by rw [T_zero, mul_one]
  rw [h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T]
  norm_num

/-- The exponential series `e ^ h` over a commutative algebra over the rational numbers is a
unit of the ring of power series, and its power with exponent an integer `m` is the series
`e ^ (m h)`, the exponential series with `m h` in place of `h`. -/
theorem coe_exp_zpow {A : Type*} [CommRing A] [Algebra ℚ A] (m : ℤ) :
    (((PowerSeries.isUnit_exp A).unit ^ m : (PowerSeries A)ˣ) : PowerSeries A) =
      PowerSeries.rescale (m : A) (PowerSeries.exp A) := by
  have hmul : ∀ x y : A, PowerSeries.rescale x (PowerSeries.exp A) *
      PowerSeries.rescale y (PowerSeries.exp A) =
        PowerSeries.rescale (x + y) (PowerSeries.exp A) :=
    PowerSeries.exp_mul_exp_eq_exp_add
  have h0 : PowerSeries.rescale (0 : A) (PowerSeries.exp A) = 1 := by
    rw [PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one]
  have h1 : (((PowerSeries.isUnit_exp A).unit : (PowerSeries A)ˣ) : PowerSeries A) =
      PowerSeries.rescale (1 : A) (PowerSeries.exp A) := by
    rw [PowerSeries.rescale_one, RingHom.id_apply, IsUnit.unit_spec]
  have h1' : ((((PowerSeries.isUnit_exp A).unit)⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) =
      PowerSeries.rescale (-1 : A) (PowerSeries.exp A) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [h1, hmul, add_neg_cancel, h0])
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, Int.cast_zero, h0]
  | succ i ih => rw [zpow_add, zpow_one, Units.val_mul, ih, h1, hmul]; push_cast; rfl
  | pred i ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, ih, h1', hmul, Int.cast_sub, Int.cast_one,
      sub_eq_add_neg]

/-- The coefficient of `h ^ k` in the series `e ^ (m h)` with rational coefficients, for an
integer `m`, is `m ^ k / k!`. -/
theorem coeff_exp_zpow (m : ℤ) (k : ℕ) :
    PowerSeries.coeff k (((PowerSeries.isUnit_exp ℚ).unit ^ m : (PowerSeries ℚ)ˣ) :
      PowerSeries ℚ) = (m : ℚ) ^ k / k.factorial := by
  rw [coe_exp_zpow, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

end LinkPoly
