/-
The charts of the space of effective divisors at the fixed points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FormSpace
import Canon.Lemmas.GromovWitten.VirtualClass.WeightVector

/-!
# Charts at the fixed divisors

The polynomials with the coefficient one of `z^j` are a chart of the effective divisors round the
fixed divisor `j [0] + (r - j) [∞]`.  The multiplicative group acts on the coefficient of `z^i` with
the weight `j - i`.

## Main definitions

* `GromovWitten.FormSpace.chart`: the chart.

## Main results

* `GromovWitten.FormSpace.isOpenEmbedding_chart`.
-/

open Set Topology

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroFormAction

namespace FormSpace

variable {m : ℕ} (j : Fin (m + 1))

/-- The weights of the chart at the divisor `j [0] + (m - j) [∞]`. -/
def chartWeight : Fin m → ℤ := fun i => (j : ℕ) - (j.succAbove i : ℕ)

/-- The polynomials with the coefficient one of `z^j`. -/
def chartForm : C(WeightVector (chartWeight j), NonzeroForm m) where
  toFun v := ⟨j.insertNth (α := fun _ => ℂ) 1 v, fun h => one_ne_zero (α := ℂ)
    ((Fin.insertNth_apply_same (α := fun _ => ℂ) j 1 v).symm.trans (congrFun h j))⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.finInsertNth (A := fun _ => ℂ) j
    (f := fun _ : WeightVector (chartWeight j) => 1) continuous_const
    (continuous_id (X := Fin m → ℂ))) _

/-- The coefficient of `z^j` is one. -/
theorem chartForm_same (v : WeightVector (chartWeight j)) : (chartForm j v).1 j = 1 :=
  Fin.insertNth_apply_same (α := fun _ => ℂ) j 1 v

/-- The other coefficients are the coordinates. -/
theorem chartForm_succAbove (v : WeightVector (chartWeight j)) (i : Fin m) :
    (chartForm j v).1 (j.succAbove i) = v i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℂ) j 1 v i

/-- The polynomials of the chart are moved with the weights. -/
theorem smul_chartForm (t : Unit → ℂˣ) (v : WeightVector (chartWeight j)) :
    ((t, t () ^ (j : ℕ)) : (Unit → ℂˣ) × ℂˣ) • chartForm j v = chartForm j (t • v) := by
  refine Subtype.ext (funext fun i => ?_)
  rw [NonzeroForm.smul_val]
  induction i using j.succAboveCases with
  | x => rw [chartForm_same, chartForm_same, inv_pow, mul_inv_cancel, one_smul]
  | p i =>
    rw [chartForm_succAbove, chartForm_succAbove, WeightVector.smul_apply, chartWeight, zpow_sub,
      zpow_natCast, zpow_natCast, inv_pow]

/-- The chart at the divisor `j [0] + (m - j) [∞]`. -/
def chart : C(WeightVector (chartWeight j), FormSpace m) :=
  mk.comp (chartForm j)

/-- The chart is equivariant. -/
theorem chart_smul (t : Unit → ℂˣ) (v : WeightVector (chartWeight j)) :
    chart j (t • v) = t • chart j v :=
  (congrArg mk (smul_chartForm j t v)).symm.trans (smul_mk _ _).symm

/-- The coordinates of a polynomial in the chart. -/
def coordinates (a : NonzeroForm m) : WeightVector (chartWeight j) :=
  fun i => a.1 (j.succAbove i) / a.1 j

/-- A polynomial with a non-zero coefficient of `z^j` lies in the chart. -/
theorem chart_coordinates {a : NonzeroForm m} (ha : a.1 j ≠ 0) :
    chart j (coordinates j a) = mk a := by
  refine mk_eq_mk_iff.2 ⟨(Units.mk0 _ ha)⁻¹, Subtype.ext (funext fun i => ?_)⟩
  simp only [NonzeroForm.smul_val, Pi.one_apply, inv_one, one_pow, mul_one, Units.smul_def,
    Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul]
  induction i using j.succAboveCases with
  | x => rw [chartForm_same, inv_mul_cancel₀ ha]
  | p i => rw [chartForm_succAbove, coordinates, div_eq_inv_mul]

/-- The coordinates of a point of the chart. -/
theorem coordinates_chartForm (v : WeightVector (chartWeight j)) :
    coordinates j (chartForm j v) = v :=
  funext fun i => by rw [coordinates, chartForm_same, chartForm_succAbove, div_one]

/-- Two polynomials with the same zeros have the same coordinates. -/
theorem coordinates_eq_of_mk_eq {a b : NonzeroForm m} (h : mk a = mk b) :
    coordinates j a = coordinates j b := by
  obtain ⟨s, rfl⟩ := mk_eq_mk_iff.1 h
  refine funext fun i => ?_
  simp only [coordinates, NonzeroForm.smul_val, Pi.one_apply, inv_one, one_pow, mul_one,
    Units.smul_def, smul_eq_mul]
  exact mul_div_mul_left _ _ s.ne_zero

/-- **The chart is an open embedding.** -/
theorem isOpenEmbedding_chart : IsOpenEmbedding (chart j) := by
  refine .of_continuous_injective_isOpenMap (chart j).continuous (fun v w h => ?_) fun O hO => ?_
  · rw [← coordinates_chartForm j v, ← coordinates_chartForm j w]
    exact coordinates_eq_of_mk_eq j h
  · have h1 : chart j '' O = mk '' ({a | a.1 j ≠ 0} ∩ coordinates j ⁻¹' O) := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨chartForm j v, ⟨?_, ?_⟩, rfl⟩
        · change (chartForm j v).1 j ≠ 0
          rw [chartForm_same]
          exact one_ne_zero
        · rwa [mem_preimage, coordinates_chartForm]
      · rintro ⟨a, ⟨ha, haO⟩, rfl⟩
        exact ⟨_, haO, chart_coordinates j ha⟩
    rw [h1]
    have hj : ∀ i, Continuous fun a : NonzeroForm m => a.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    refine isOpenQuotientMap_mk.isOpenMap _ (ContinuousOn.isOpen_inter_preimage ?_
      (isOpen_ne.preimage (hj j)) hO)
    exact continuousOn_pi.2 fun i => (hj _).continuousOn.div (hj j).continuousOn fun a ha => ha

/-- The origin of the chart is the fixed divisor. -/
theorem chart_eq_point_iff {v : WeightVector (chartWeight j)} : chart j v = point j ↔ v = 0 := by
  have h : (chartForm j 0).1 = Pi.single j 1 := funext fun i => by
    induction i using j.succAboveCases with
    | x => exact (chartForm_same j 0).trans (Pi.single_eq_same (M := fun _ => ℂ) j 1).symm
    | p i =>
      exact (chartForm_succAbove j 0 i).trans
        (Pi.single_eq_of_ne (M := fun _ => ℂ) (Fin.succAbove_ne j i) 1).symm
  have h0 : chart j 0 = point j := congrArg mk (Subtype.ext h)
  rw [← h0, (isOpenEmbedding_chart j).injective.eq_iff]

/-- The fixed divisor is that of the polynomials with one term. -/
theorem mk_eq_point_iff {a : NonzeroForm m} : mk a = point j ↔ ∀ i, i ≠ j → a.1 i = 0 := by
  constructor
  · intro h i hi
    obtain ⟨s, rfl⟩ := mk_eq_mk_iff.1 h
    exact (congrArg (_ • ·) (Pi.single_eq_of_ne (M := fun _ => ℂ) hi 1)).trans (smul_zero _)
  · intro h
    have hj : a.1 j ≠ 0 := fun hj => a.2 (funext fun i => by
      rcases eq_or_ne i j with rfl | hi
      exacts [hj, h i hi])
    rw [← chart_coordinates j hj, chart_eq_point_iff]
    exact funext fun i => by rw [coordinates, h _ (Fin.succAbove_ne j i), zero_div]; rfl

end FormSpace

end GromovWitten
