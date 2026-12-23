/-
The Kauffman polynomial at `a = i e ^ (15 h)`, `z = -i (e ^ h - e ^ (-h))` and the homomorphisms
from a knot group to the dihedral group of order ten: a sequence of Vassiliev invariants.
-/
import Canon.Knot.HomCount
import Canon.Diagram.FoxColouring
import Canon.Lemmas.Vassiliev.BirmanLin
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.LinkPoly.KauffmanUniqueLink
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansionLimit
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.HomCountLimit
import Canon.Lemmas.Knot.ColouringValues
import Canon.Lemmas.Knot.HomCountColourings

/-!
# Vassiliev invariants that tend to the number of homomorphisms to `D₅`

The Kauffman polynomial with the parameters `a = i e ^ (15 h)`, `z = -i (e ^ h - e ^ (-h))` in
the complex power series is the expansion at `T = e ^ h` of the Kauffman polynomial with the
parameters `i T ^ 15`, `-i (T - T⁻¹)` in the complex Laurent polynomials.  At `h = iπ / 10` these
parameters are `1` and `2 cos (2π / 5)`, where `5 |F|²` counts the Fox colourings modulo `5` of
a knot.  So the partial sums of the expansion, whose coefficients are Vassiliev invariants by
the theorem of Birman and Lin, give a sequence of Vassiliev invariants that tends to the number
of homomorphisms from the knot group to the dihedral group of order ten.

## Main statements

* `Knot.exists_isKauffmanF_laurent`: the Kauffman polynomial over the Laurent polynomials.
* `Knot.kauffmanF_eq_eval₂_expUnit`: the Kauffman polynomial in the power series is its
  expansion.
* `Knot.isKauffmanF_eval₂_exp_pi_div_ten`: its value at `T = e ^ (iπ / 10)` is the Kauffman
  polynomial at `a = 1`, `z = 2 cos (2π / 5)`.
* `Knot.exists_tendsto_homCount_dihedralGroup_five`: the sequence of Vassiliev invariants.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

open Diagram LinkPoly LaurentPolynomial Metric

/-! ### The Kauffman polynomial over the Laurent polynomials -/

/-- The value of the unit `i T ^ 15` of the complex Laurent polynomials. -/
theorem coe_unitsMap_C_I_mul_unit_T :
    ((Units.map ((C : ℂ →+* ℂ[T;T⁻¹]) : ℂ →* ℂ[T;T⁻¹]) (Units.mk0 Complex.I Complex.I_ne_zero) *
      (isUnit_T (R := ℂ) 15).unit : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = C Complex.I * T 15 := by
  rw [Units.val_mul, Units.coe_map, IsUnit.unit_spec]
  rfl

/-- The value of the inverse of the unit `i T ^ 15` of the complex Laurent polynomials. -/
theorem coe_inv_unitsMap_C_I_mul_unit_T :
    (((Units.map ((C : ℂ →+* ℂ[T;T⁻¹]) : ℂ →* ℂ[T;T⁻¹]) (Units.mk0 Complex.I Complex.I_ne_zero) *
      (isUnit_T (R := ℂ) 15).unit)⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = -(C Complex.I * T (-15)) := by
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [coe_unitsMap_C_I_mul_unit_T]
  have h : C Complex.I * T 15 * -(C Complex.I * T (-15)) =
      -(C (Complex.I * Complex.I) * (T 15 * T (-15)) : ℂ[T;T⁻¹]) := by
    rw [map_mul]; ring
  rw [h, ← T_add, Complex.I_mul_I]
  simp

/-- **The Kauffman polynomial over the complex Laurent polynomials** at `a = i T ^ 15`,
`z = -i (T - T⁻¹)` exists. -/
theorem exists_isKauffmanF_laurent :
    ∃ F : (Σ D : PD, D.Orientation) → ℂ[T;T⁻¹], IsKauffmanF
      (Units.map ((C : ℂ →+* ℂ[T;T⁻¹]) : ℂ →* ℂ[T;T⁻¹]) (Units.mk0 Complex.I Complex.I_ne_zero) *
        (isUnit_T (R := ℂ) 15).unit)
      (-(C Complex.I * (T 1 - T (-1)))) F := by
  obtain ⟨δ, hδ⟩ := exists_mul_eq_T_sub_T_neg 15
  let φ : ℤ[T;T⁻¹] →+* ℂ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ)
  have hφT : ∀ m : ℤ, φ (T m) = T m := by
    intro m
    show AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (AddMonoidAlgebra.single m 1) = _
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]
    rfl
  have hq : (T 1 - T (-1) : ℂ[T;T⁻¹]) * φ δ = T 15 - T (-15) := by
    have := congrArg φ hδ
    rwa [map_mul, map_sub, map_sub, hφT, hφT, hφT, hφT] at this
  refine exists_isKauffmanF _ _ (-φ δ - 1) ?_
  rw [coe_unitsMap_C_I_mul_unit_T, coe_inv_unitsMap_C_I_mul_unit_T]
  linear_combination (C Complex.I : ℂ[T;T⁻¹]) * hq

/-! ### Its expansion at `T = e ^ h` -/

/-- The substitution `T = e ^ h` sends a monomial of the complex Laurent polynomials to the
expansion of the integer monomial. -/
theorem eval₂_expUnit_T (m : ℤ) :
    LaurentPolynomial.eval₂ (PowerSeries.C : ℂ →+* PowerSeries ℂ)
      (Units.map ((PowerSeries.map (algebraMap ℚ ℂ) : PowerSeries ℚ →+* PowerSeries ℂ) :
        PowerSeries ℚ →* PowerSeries ℂ) (PowerSeries.expUnitB 1)) (T m) =
      PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T m)) := by
  rw [eval₂_T, expExpansion, eval₂_T, ← map_zpow]
  rfl

/-- The power series `-i (e ^ h - e ^ (-h))` is a regular element. -/
theorem isLeftRegular_neg_C_I_mul_expExpansion :
    IsLeftRegular (-(PowerSeries.C Complex.I *
      PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 1 - T (-1))))) := by
  have hI : (PowerSeries.C Complex.I : PowerSeries ℂ) ≠ 0 := by
    intro h
    have h2 := congrArg (PowerSeries.constantCoeff (R := ℂ)) h
    rw [PowerSeries.constantCoeff_C, map_zero] at h2
    exact Complex.I_ne_zero h2
  exact (IsRegular.of_ne_zero (neg_ne_zero.2
    (mul_ne_zero hI map_expExpansion_T_sub_T_neg_ne_zero))).left

/-- **The Kauffman polynomial in the power series is the expansion of the one in the Laurent
polynomials.**  On a planar diagram other than the empty one, every Kauffman polynomial with the
parameters `i e ^ (15 h)`, `-i (e ^ h - e ^ (-h))` is the image, under `T = e ^ h`, of every
Kauffman polynomial with the parameters `i T ^ 15`, `-i (T - T⁻¹)`. -/
theorem kauffmanF_eq_eval₂_expUnit {Fh : (Σ D : PD, D.Orientation) → PowerSeries ℂ}
    (hFh : IsKauffmanF
      (Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
          (Units.mk0 Complex.I Complex.I_ne_zero) *
        Units.map ((PowerSeries.map (algebraMap ℚ ℂ)).comp (expExpansion 1) :
          ℤ[T;T⁻¹] →* PowerSeries ℂ) (isUnit_T ((16 : ℤ) - 1)).unit)
      (-(PowerSeries.C Complex.I *
        PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 1 - T (-1))))) Fh)
    {FT : (Σ D : PD, D.Orientation) → ℂ[T;T⁻¹]}
    (hFT : IsKauffmanF
      (Units.map ((C : ℂ →+* ℂ[T;T⁻¹]) : ℂ →* ℂ[T;T⁻¹]) (Units.mk0 Complex.I Complex.I_ne_zero) *
        (isUnit_T (R := ℂ) 15).unit)
      (-(C Complex.I * (T 1 - T (-1)))) FT)
    {D : PD} (o : D.Orientation) (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) :
    Fh ⟨D, o⟩ = LaurentPolynomial.eval₂ (PowerSeries.C : ℂ →+* PowerSeries ℂ)
      (Units.map ((PowerSeries.map (algebraMap ℚ ℂ) : PowerSeries ℚ →+* PowerSeries ℂ) :
        PowerSeries ℚ →* PowerSeries ℂ) (PowerSeries.expUnitB 1)) (FT ⟨D, o⟩) := by
  have h := hFT.map (LaurentPolynomial.eval₂ (PowerSeries.C : ℂ →+* PowerSeries ℂ)
    (Units.map ((PowerSeries.map (algebraMap ℚ ℂ) : PowerSeries ℚ →+* PowerSeries ℂ) :
      PowerSeries ℚ →* PowerSeries ℂ) (PowerSeries.expUnitB 1)))
  have ha : Units.map ((LaurentPolynomial.eval₂ (PowerSeries.C : ℂ →+* PowerSeries ℂ)
      (Units.map ((PowerSeries.map (algebraMap ℚ ℂ) : PowerSeries ℚ →+* PowerSeries ℂ) :
        PowerSeries ℚ →* PowerSeries ℂ) (PowerSeries.expUnitB 1)) : ℂ[T;T⁻¹] →+* PowerSeries ℂ) :
        ℂ[T;T⁻¹] →* PowerSeries ℂ)
      (Units.map ((C : ℂ →+* ℂ[T;T⁻¹]) : ℂ →* ℂ[T;T⁻¹]) (Units.mk0 Complex.I Complex.I_ne_zero) *
        (isUnit_T (R := ℂ) 15).unit) =
      Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
          (Units.mk0 Complex.I Complex.I_ne_zero) *
        Units.map ((PowerSeries.map (algebraMap ℚ ℂ)).comp (expExpansion 1) :
          ℤ[T;T⁻¹] →* PowerSeries ℂ) (isUnit_T ((16 : ℤ) - 1)).unit := by
    apply Units.ext
    rw [Units.coe_map, coe_unitsMap_C_I_mul_unit_T, Units.val_mul, Units.coe_map, Units.coe_map,
      IsUnit.unit_spec]
    have h15 : (16 : ℤ) - 1 = 15 := by norm_num
    rw [h15]
    show LaurentPolynomial.eval₂ _ _ (C Complex.I * T 15) = PowerSeries.C Complex.I *
      PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 15))
    rw [map_mul, eval₂_C, eval₂_expUnit_T]
  have hz : LaurentPolynomial.eval₂ (PowerSeries.C : ℂ →+* PowerSeries ℂ)
      (Units.map ((PowerSeries.map (algebraMap ℚ ℂ) : PowerSeries ℚ →+* PowerSeries ℂ) :
        PowerSeries ℚ →* PowerSeries ℂ) (PowerSeries.expUnitB 1))
      (-(C Complex.I * (T 1 - T (-1)))) =
      -(PowerSeries.C Complex.I *
        PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 1 - T (-1)))) := by
    rw [map_neg, map_mul, eval₂_C, map_sub, eval₂_expUnit_T, eval₂_expUnit_T, map_sub, map_sub]
  rw [ha, hz] at h
  exact hFh.eq_of_isPlanar isLeftRegular_neg_C_I_mul_expExpansion h D o hD hne

/-! ### The value at `h = iπ / 10` -/

/-- `e ^ (iπ / 10)` to the fifth power is `i`. -/
theorem exp_pi_div_ten_mul_I_pow_five :
    Complex.exp ((Real.pi / 10 : ℝ) * Complex.I) ^ 5 = Complex.I := by
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (((Real.pi / 10 : ℝ) : ℂ) * Complex.I) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- `-i (e ^ (iπ / 10) - e ^ (-iπ / 10)) = 2 cos (2π / 5)`. -/
theorem neg_I_mul_exp_pi_div_ten_sub_inv :
    -(Complex.I * (Complex.exp ((Real.pi / 10 : ℝ) * Complex.I) -
      (Complex.exp ((Real.pi / 10 : ℝ) * Complex.I))⁻¹)) =
      ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
  have h1 : Complex.exp ((Real.pi / 10 : ℝ) * Complex.I) =
      (Real.cos (Real.pi / 10) : ℂ) + (Real.sin (Real.pi / 10) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : (Complex.exp ((Real.pi / 10 : ℝ) * Complex.I))⁻¹ =
      (Real.cos (Real.pi / 10) : ℂ) - (Real.sin (Real.pi / 10) : ℂ) * Complex.I := by
    rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h : Real.cos (2 * Real.pi / 5) = Real.sin (Real.pi / 10) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    ring
  rw [h2, h1, h, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination (-2 * (Real.sin (Real.pi / 10) : ℂ)) * Complex.I_mul_I

/-- **The value at `T = e ^ (iπ / 10)`.**  The image of a Kauffman polynomial with the
parameters `i T ^ 15`, `-i (T - T⁻¹)` under `T = e ^ (iπ / 10)` is a Kauffman polynomial with
the parameters `a = 1`, `z = 2 cos (2π / 5)`. -/
theorem isKauffmanF_eval₂_exp_pi_div_ten (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp ((Real.pi / 10 : ℝ) * Complex.I))
    {FT : (Σ D : PD, D.Orientation) → ℂ[T;T⁻¹]}
    (hFT : IsKauffmanF
      (Units.map ((C : ℂ →+* ℂ[T;T⁻¹]) : ℂ →* ℂ[T;T⁻¹]) (Units.mk0 Complex.I Complex.I_ne_zero) *
        (isUnit_T (R := ℂ) 15).unit)
      (-(C Complex.I * (T 1 - T (-1)))) FT) :
    IsKauffmanF (1 : ℂˣ) ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ)
      fun X => LaurentPolynomial.eval₂ (RingHom.id ℂ) x (FT X) := by
  have h := hFT.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) x)
  have ha : Units.map ((LaurentPolynomial.eval₂ (RingHom.id ℂ) x : ℂ[T;T⁻¹] →+* ℂ) :
        ℂ[T;T⁻¹] →* ℂ)
      (Units.map ((C : ℂ →+* ℂ[T;T⁻¹]) : ℂ →* ℂ[T;T⁻¹]) (Units.mk0 Complex.I Complex.I_ne_zero) *
        (isUnit_T (R := ℂ) 15).unit) = 1 := by
    apply Units.ext
    rw [Units.coe_map, coe_unitsMap_C_I_mul_unit_T]
    show LaurentPolynomial.eval₂ (RingHom.id ℂ) x (C Complex.I * T 15) = 1
    rw [map_mul, eval₂_C, eval₂_T, RingHom.id_apply, Units.val_zpow_eq_zpow_val, hx]
    have h15 : Complex.exp ((Real.pi / 10 : ℝ) * Complex.I) ^ (15 : ℤ) =
        (Complex.exp ((Real.pi / 10 : ℝ) * Complex.I) ^ 5) ^ 3 := by
      rw [← pow_mul]
      norm_cast
    rw [h15, exp_pi_div_ten_mul_I_pow_five]
    linear_combination (Complex.I * Complex.I - 1) * Complex.I_mul_I
  have hz : LaurentPolynomial.eval₂ (RingHom.id ℂ) x (-(C Complex.I * (T 1 - T (-1)))) =
      ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
    rw [map_neg, map_mul, eval₂_C, map_sub, eval₂_T, eval₂_T, RingHom.id_apply, zpow_one,
      zpow_neg, zpow_one, Units.val_inv_eq_inv_val, hx]
    exact neg_I_mul_exp_pi_div_ten_sub_inv
  rw [ha, hz] at h
  exact h

/-! ### The sequence of Vassiliev invariants -/

/-- **The number of homomorphisms to `D₅` is a limit of Vassiliev invariants.**  With
`a = i e ^ (15 h)` and `z = -i (e ^ h - e ^ (-h))` in the complex power series, the Kauffman
polynomial with parameters `a` and `z` exists as a function `Fh` on oriented diagrams, every
function with its defining properties takes the same value as `Fh` on every diagram of a knot of
the 3-sphere, and there is a sequence `v n` of real Vassiliev invariants of knots of the
3-sphere, `v n` a function of the expansion `Fh` up to the coefficient of `h ^ n`, that tends to
the number of homomorphisms from the group of the knot to the dihedral group of order ten. -/
theorem exists_tendsto_homCount_dihedralGroup_five :
    ∃ (a : (PowerSeries ℂ)ˣ) (z : PowerSeries ℂ)
        (Fh : (Σ D : Diagram.PD, D.Orientation) → PowerSeries ℂ),
      (a : PowerSeries ℂ) = PowerSeries.C Complex.I *
        PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T ((16 : ℤ) - 1))) ∧
      z = -(PowerSeries.C Complex.I *
        PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 1 - T (-1)))) ∧
      LinkPoly.IsKauffmanF a z Fh ∧
      (∀ Fh' : (Σ D : Diagram.PD, D.Orientation) → PowerSeries ℂ,
        LinkPoly.IsKauffmanF a z Fh' →
        ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (P : Diagram.PD)
          (o : P.Orientation), P.IsDiagramOfSphere o K → Fh' ⟨P, o⟩ = Fh ⟨P, o⟩) ∧
      ∃ v : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℝ,
        (∀ n, ∃ d, Link.IsVassilievOfOrderLE d (v n)) ∧
        (∀ (n : ℕ) (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
          P.IsDiagramOfSphere o K → P'.IsDiagramOfSphere o' K' →
          PowerSeries.trunc (n + 1) (Fh ⟨P, o⟩) = PowerSeries.trunc (n + 1) (Fh ⟨P', o'⟩) →
          v n K = v n K') ∧
        ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
          Filter.Tendsto (fun n => v n K) Filter.atTop
            (nhds (K.homCount x (DihedralGroup 5) : ℝ)) := by
  obtain ⟨-, -, hK⟩ := Vassiliev.exists_isVassilievOfOrderLE_coeff_of_exists ℝ
    (fun a z δ h => exists_isHomflyPT a z δ h) (fun a z δ h => exists_isDubrovnik a z δ h)
  obtain ⟨⟨Fh, hFh⟩, ⟨Dk, hDk⟩, hS⟩ := hK 16
  refine ⟨_, _, Fh, ?_, rfl, hFh, fun Fh' hFh' K P o hP =>
    hFh'.eq_of_isDiagramOfSphere isLeftRegular_neg_C_I_mul_expExpansion hFh le_rfl hP, ?_⟩
  · rw [Units.val_mul, Units.coe_map, Units.coe_map, IsUnit.unit_spec]
    rfl
  obtain ⟨S, hS1, hS2⟩ := hS Fh Dk hFh hDk
  obtain ⟨FT, hFT⟩ := exists_isKauffmanF_laurent
  set h₀ : ℂ := ((Real.pi / 10 : ℝ) : ℂ) * Complex.I with hh₀
  set x : ℂˣ := Units.mk0 (Complex.exp h₀) (Complex.exp_ne_zero _) with hx
  obtain ⟨v, hv1, hv2⟩ := exists_isVassilievOfOrderLE_normSq_partialSum S hS2 h₀ 5
  refine ⟨v, hv1, ?_, ?_⟩
  · rintro n K K' P P' o o' ⟨L, hKL, hPL⟩ ⟨L', hKL', hPL'⟩ htr
    rw [hv2 n K L hKL, hv2 n K' L' hKL']
    have hcoeff : ∀ k ∈ Finset.range (n + 1), ((PowerSeries.coeff k (S L) : ℚ) : ℂ) =
        ((PowerSeries.coeff k (S L') : ℚ) : ℂ) := by
      intro k hk
      have h1 := congrArg (fun p => Polynomial.coeff p k) htr
      simp only [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hk)] at h1
      rw [(hS1 L P o hPL).1, (hS1 L' P' o' hPL').1, PowerSeries.coeff_map,
        PowerSeries.coeff_map] at h1
      simpa using h1
    rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]]
  · intro K xK
    obtain ⟨L, hKL⟩ := K.exists_isotopic_toSphere
    obtain ⟨P, o, hPL⟩ := PD.exists_isDiagramOf_link L
    have hP : P.IsDiagramOfSphere o K := ⟨L, hKL, hPL⟩
    have hne : 0 < P.numCrossings + P.loops := by
      by_contra h
      have h2 := P.numComponents_eq_zero_iff.2 ⟨by omega, by omega⟩
      have h3 := hPL.numComponents_eq
      omega
    have hlim := tendsto_sum_coeff_eval₂_expUnit (FT ⟨P, o⟩) h₀ x rfl
    rw [← kauffmanF_eq_eval₂_expUnit hFh hFT o hPL.isPlanar hne] at hlim
    have hs : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
        ((PowerSeries.coeff k (S L) : ℚ) : ℂ) * h₀ ^ k) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (Fh ⟨P, o⟩) * h₀ ^ k := by
      intro n
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hS1 L P o hPL).1, PowerSeries.coeff_map]
      simp
    have h5 := five_mul_normSq_kauffmanF hP (isKauffmanF_eval₂_exp_pi_div_ten x rfl hFT)
    have hC1 := Link.homCount_dihedralGroup 5 K xK hP
    have htarget : (K.homCount xK (DihedralGroup 5) : ℝ) =
        5 * Complex.normSq (LaurentPolynomial.eval₂ (RingHom.id ℂ) x (FT ⟨P, o⟩)) + 5 := by
      rw [hC1, h5]
      push_cast
      ring
    rw [htarget]
    have hfun : (fun n => v n K) = fun n => 5 * Complex.normSq (∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (Fh ⟨P, o⟩) * h₀ ^ k) + 5 := by
      funext n
      rw [hv2 n K L hKL, hs]
    rw [hfun]
    exact (((Complex.continuous_normSq.tendsto _).comp hlim).const_mul 5).add_const 5

end Knot
