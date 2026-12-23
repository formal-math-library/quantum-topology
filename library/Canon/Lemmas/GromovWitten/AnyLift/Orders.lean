/-
Orders in one variable of the coefficients of Laurent series in another one.
-/
import Canon.Lemmas.TopologicalVertex.Continuation.SeriesPair

/-!
# Orders of Laurent series in two variables

For a Laurent series in `x` whose coefficients are Laurent series in `e`, the order is at most `m`
if no coefficient has a term before `e^(-m)`.  The coefficients at `e^(-m)` then form its leading
term.  Orders add and leading terms multiply in products.

## Main definitions

* `GromovWitten.AnyLift.orderLE`: the series of order at most `m`.
* `GromovWitten.AnyLift.leading`: the coefficients at `e^(-m)`.

## Main results

* `GromovWitten.AnyLift.mul_mem_orderLE`, `GromovWitten.AnyLift.leading_mul`: products.
* `GromovWitten.AnyLift.mem_orderLE_zero_iff`: the series over the power series in `e`.
-/

noncomputable section

open HahnSeries Homfly.TorusKnot TopologicalVertex.Continuation

namespace GromovWitten.AnyLift

variable {F : Type*} [CommRing F] {m n : ℤ} {f g : LaurentSeries (LaurentSeries F)}

/-- The series in `x` whose coefficients have no terms before `e^(-m)`. -/
def orderLE (m : ℤ) : AddSubgroup (LaurentSeries (LaurentSeries F)) where
  carrier := {f | ∀ i, ∀ j < -m, (f.coeff i).coeff j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hf hg := fun i j hj => by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hf i j hj, hg i j hj, add_zero]
  neg_mem' hf := fun i j hj => by
    rw [HahnSeries.coeff_neg, HahnSeries.coeff_neg, hf i j hj, neg_zero]

/-- The condition on the coefficients. -/
theorem mem_orderLE : f ∈ orderLE m ↔ ∀ i, ∀ j < -m, (f.coeff i).coeff j = 0 :=
  Iff.rfl

/-- The coefficients at `e^(-m)`. -/
def leading (m : ℤ) : LaurentSeries (LaurentSeries F) →+ LaurentSeries F where
  toFun f := f.map (coeff.addMonoidHom (-m))
  map_zero' := rfl
  map_add' f g := by
    ext i
    simp

/-- The coefficients of the leading term. -/
theorem coeff_leading (i : ℤ) : (leading m f).coeff i = (f.coeff i).coeff (-m) :=
  rfl

/-- The bound may grow. -/
theorem orderLE_mono (h : m ≤ n) : orderLE (F := F) m ≤ orderLE n := fun _ hf i j hj =>
  hf i j (by omega)

/-- The order drops if the leading term is zero. -/
theorem mem_orderLE_sub_one (hf : f ∈ orderLE m) (h : leading m f = 0) : f ∈ orderLE (m - 1) :=
  fun i j hj => by
    rcases lt_or_eq_of_le (show j ≤ -m by omega) with h1 | rfl
    · exact hf i j h1
    · exact congrArg (fun y : LaurentSeries F => y.coeff i) h

/-- The series of order at most `m` are `e^(-m)` times the series over the power series. -/
theorem mem_orderLE_iff_exists : f ∈ orderLE m ↔
    ∃ g, f = C (single (-m) 1) * laurentMap (ofPowerSeries ℤ F) g := by
  have hc : ∀ (g : LaurentSeries (PowerSeries F)) (i j : ℤ),
      ((C (single (-m) 1) * laurentMap (ofPowerSeries ℤ F) g).coeff i).coeff j =
        if j + m < 0 then 0 else PowerSeries.coeff (j + m).natAbs (g.coeff i) := fun g i j => by
    rw [C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, coeff_single_mul, one_mul,
      sub_neg_eq_add]
    exact PowerSeries.coeff_coe _ _
  refine ⟨fun hf => ⟨f.map (⟨fun y => PowerSeries.mk fun k => y.coeff (k - m), rfl⟩ :
    ZeroHom (LaurentSeries F) (PowerSeries F)), ?_⟩, ?_⟩
  · ext i j
    rw [hc]
    split_ifs with h
    · exact hf i j (by omega)
    · change _ = PowerSeries.coeff _ (PowerSeries.mk fun k => (f.coeff i).coeff (k - m))
      rw [PowerSeries.coeff_mk]
      congr 1
      omega
  · rintro ⟨g, rfl⟩ i j hj
    rw [hc, if_pos (by omega)]

/-- The leading term of `e^(-m)` times a series over the power series. -/
theorem leading_single_mul (g : LaurentSeries (PowerSeries F)) :
    leading m (C (single (-m) 1) * laurentMap (ofPowerSeries ℤ F) g) =
      laurentMap PowerSeries.constantCoeff g := by
  ext i
  rw [coeff_leading, C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, coeff_single_mul, one_mul,
    sub_self]
  exact (PowerSeries.coeff_coe _ _).trans (by simp; rfl)

/-- The series of order at most `0` are those over the power series. -/
theorem mem_orderLE_zero_iff :
    f ∈ orderLE 0 ↔ ∃ g, f = laurentMap (ofPowerSeries ℤ F) g := by
  rw [mem_orderLE_iff_exists]
  simp

/-- The leading term of a series over the power series. -/
theorem leading_zero_laurentMap (g : LaurentSeries (PowerSeries F)) :
    leading 0 (laurentMap (ofPowerSeries ℤ F) g) = laurentMap PowerSeries.constantCoeff g := by
  simpa using leading_single_mul (m := 0) g

private theorem exists_mul (hf : f ∈ orderLE m) (hg : g ∈ orderLE n) :
    f * g ∈ orderLE (m + n) ∧ leading (m + n) (f * g) = leading m f * leading n g := by
  obtain ⟨f, rfl⟩ := mem_orderLE_iff_exists.1 hf
  obtain ⟨g, rfl⟩ := mem_orderLE_iff_exists.1 hg
  have h : C (single (-m) (1 : F)) * laurentMap (ofPowerSeries ℤ F) f *
      (C (single (-n) 1) * laurentMap (ofPowerSeries ℤ F) g) =
        C (single (-(m + n)) 1) * laurentMap (ofPowerSeries ℤ F) (f * g) := by
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, single_mul_single, mul_one, neg_add]
  rw [h]
  refine ⟨mem_orderLE_iff_exists.2 ⟨_, rfl⟩, ?_⟩
  rw [leading_single_mul, leading_single_mul, leading_single_mul, map_mul]

/-- **Orders add in products.** -/
theorem mul_mem_orderLE (hf : f ∈ orderLE m) (hg : g ∈ orderLE n) : f * g ∈ orderLE (m + n) :=
  (exists_mul hf hg).1

/-- **Leading terms multiply.** -/
theorem leading_mul (hf : f ∈ orderLE m) (hg : g ∈ orderLE n) :
    leading (m + n) (f * g) = leading m f * leading n g :=
  (exists_mul hf hg).2

/-- A series whose coefficients are power series has order at most `0`. -/
theorem mem_orderLE_zero_of_coeff
    (h : ∀ i, ∃ g : PowerSeries F, f.coeff i = (g : LaurentSeries F)) :
    f ∈ orderLE 0 := fun i j hj => by
  obtain ⟨g, hg⟩ := h i
  rw [hg, PowerSeries.coeff_coe, if_pos (by omega)]

/-- The coefficient of the leading term of such a series. -/
theorem coeff_leading_zero {i : ℤ} {g : PowerSeries F} (h : f.coeff i = (g : LaurentSeries F)) :
    (leading 0 f).coeff i = PowerSeries.constantCoeff g := by
  rw [coeff_leading, h, PowerSeries.coeff_coe]
  simp

/-- Constants in `x`. -/
theorem C_mem_orderLE {c : LaurentSeries F} (h : ∀ j < -m, c.coeff j = 0) :
    (C c : LaurentSeries (LaurentSeries F)) ∈ orderLE m := fun i j hj => by
  rw [C_apply, coeff_single]
  split_ifs
  exacts [h j hj, rfl]

/-- The leading term of a constant in `x`. -/
theorem leading_C (c : LaurentSeries F) : leading m (C c) = C (c.coeff (-m)) := by
  ext i
  rw [coeff_leading, C_apply, C_apply, coeff_single, coeff_single]
  split_ifs <;> rfl

/-- Constants in `e`. -/
theorem laurentMap_C_mem_orderLE (y : LaurentSeries F) : laurentMap C y ∈ orderLE 0 := fun i j hj =>
  (coeff_single_of_ne (by omega : j ≠ 0) : (C (y.coeff i)).coeff j = 0)

/-- The leading term of a constant in `e`. -/
theorem leading_laurentMap_C (y : LaurentSeries F) : leading 0 (laurentMap C y) = y := by
  ext i
  exact coeff_single_same 0 (y.coeff i)

/-- The order of a product over a multiset. -/
theorem prod_mem_orderLE {ι : Type*} {m : ι → ℤ} {f : ι → LaurentSeries (LaurentSeries F)}
    {s : Multiset ι} (h : ∀ i ∈ s, f i ∈ orderLE (m i)) : (s.map f).prod ∈ orderLE (s.map m).sum ∧
      leading (s.map m).sum (s.map f).prod = (s.map fun i => leading (m i) (f i)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    have h := laurentMap_C_mem_orderLE (1 : LaurentSeries F)
    have h' := leading_laurentMap_C (1 : LaurentSeries F)
    rw [map_one] at h h'
    exact ⟨h, h'⟩
  | cons i s ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Multiset.mem_cons_of_mem hj)
    have h0 := h i (Multiset.mem_cons_self i s)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ← h2]
    exact ⟨mul_mem_orderLE h0 h1, leading_mul h0 h1⟩

end GromovWitten.AnyLift
