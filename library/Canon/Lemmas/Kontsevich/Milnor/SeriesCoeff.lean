/-
The coefficients of a noncommutative power series as a function on words: dictionary.
-/
import Canon.Lemmas.Kontsevich.Milnor.MilnorAlgebra
import Canon.Lemmas.Kontsevich.Milnor.WordTransport
import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# Series and their coefficient functions

The analysis of the Wirtinger–KZ system is done on coefficient functions `List (Fin m) → ℂ`
(`Kontsevich.Milnor.wordMul`, `wordOne`, `wordSum`), the algebra of the Milnor side in the
completed free algebra.  This file translates: `seriesCoeff u` is the coefficient function of a
series `u`, and `ofSeriesCoeff c` the series with the coefficient function `c`.  Products,
the unit, the terms of each degree, the linear terms and the sums of the coefficients of the
words of each length are expressed on the two sides.
-/

open GradedCompletion FreeAlgebra

noncomputable section

namespace Kontsevich

namespace Milnor

variable {m : ℕ}

/-- The coefficients of a noncommutative power series in `m` variables, as a function on the
words. -/
def seriesCoeff (u : GradedCompletion (gradedPart ℂ (Fin m))) (w : List (Fin m)) : ℂ :=
  wordCoeff ℂ w u

/-- The noncommutative power series with a given function on the words as its coefficients. -/
def ofSeriesCoeff (c : List (Fin m) → ℂ) : GradedCompletion (gradedPart ℂ (Fin m)) :=
  ofWordCoeff ℂ fun w => c (FreeMonoid.toList w)

/-- The coefficient of a series at a word `w` is the value of the linear functional of `w` on the
series. -/
theorem seriesCoeff_eq_wordCoeffL (u : GradedCompletion (gradedPart ℂ (Fin m)))
    (w : List (Fin m)) : seriesCoeff u w = wordCoeffL ℂ (FreeMonoid.ofList w) u :=
  rfl

/-- The coefficients of the series with the coefficients `c` are `c`. -/
@[simp]
theorem seriesCoeff_ofSeriesCoeff (c : List (Fin m) → ℂ) : seriesCoeff (ofSeriesCoeff c) = c :=
  funext fun w => wordCoeffL_ofWordCoeff _ (FreeMonoid.ofList w)

/-- Two series with the same coefficients are equal. -/
theorem seriesCoeff_injective :
    Function.Injective (seriesCoeff : GradedCompletion (gradedPart ℂ (Fin m)) → _) :=
  fun _ _ h => ext_wordCoeffL fun w => congrFun h (FreeMonoid.toList w)

/-- The coefficients of the series `1`. -/
@[simp]
theorem seriesCoeff_one :
    seriesCoeff (1 : GradedCompletion (gradedPart ℂ (Fin m))) = wordOne := by
  classical
  funext w
  rw [seriesCoeff_eq_wordCoeffL, wordCoeffL_one, wordOne]
  exact if_congr Iff.rfl rfl rfl

/-- The coefficients of a product of two series. -/
theorem seriesCoeff_mul (u v : GradedCompletion (gradedPart ℂ (Fin m))) :
    seriesCoeff (u * v) = wordMul (seriesCoeff u) (seriesCoeff v) :=
  funext fun w => wordCoeffL_mul (FreeMonoid.ofList w) u v

/-- The coefficients of a sum of two series. -/
theorem seriesCoeff_add (u v : GradedCompletion (gradedPart ℂ (Fin m))) (w : List (Fin m)) :
    seriesCoeff (u + v) w = seriesCoeff u w + seriesCoeff v w :=
  map_add (wordCoeffL ℂ (FreeMonoid.ofList w)) u v

/-- The coefficients of a finite sum of series. -/
theorem seriesCoeff_sum {κ : Type*} (s : Finset κ)
    (f : κ → GradedCompletion (gradedPart ℂ (Fin m))) (w : List (Fin m)) :
    seriesCoeff (∑ i ∈ s, f i) w = ∑ i ∈ s, seriesCoeff (f i) w :=
  map_sum (wordCoeffL ℂ (FreeMonoid.ofList w)) f s

/-- The term of degree `d` of a series vanishes exactly when its coefficients on the words of
length `d` vanish. -/
theorem component_eq_zero_iff_seriesCoeff {d : ℕ} {u : GradedCompletion (gradedPart ℂ (Fin m))} :
    component (gradedPart ℂ (Fin m)) d u = 0 ↔
      ∀ w : List (Fin m), w.length = d → seriesCoeff u w = 0 :=
  component_eq_zero_iff.trans
    ⟨fun h w hw => h (FreeMonoid.ofList w) hw, fun h w hw => h (FreeMonoid.toList w) hw⟩

/-- Two series have the same term of degree `d` exactly when they have the same coefficients on
the words of length `d`. -/
theorem component_eq_component_iff_seriesCoeff {d : ℕ}
    {u v : GradedCompletion (gradedPart ℂ (Fin m))} :
    component (gradedPart ℂ (Fin m)) d u = component (gradedPart ℂ (Fin m)) d v ↔
      ∀ w : List (Fin m), w.length = d → seriesCoeff u w = seriesCoeff v w :=
  component_eq_component_iff.trans
    ⟨fun h w hw => h (FreeMonoid.ofList w) hw, fun h w hw => h (FreeMonoid.toList w) hw⟩

/-- The coordinates of the term of degree `d` of a series on the words of length `d` are its
coefficients. -/
theorem repr_component_eq_seriesCoeff {d : ℕ} (u : GradedCompletion (gradedPart ℂ (Fin m)))
    {w : List (Fin m)} (hw : w.length = d) :
    (basisFreeMonoid ℂ (Fin m)).repr (component (gradedPart ℂ (Fin m)) d u)
      (FreeMonoid.ofList w) = seriesCoeff u w :=
  (wordCoeffL_apply_of_length (w := FreeMonoid.ofList w) hw u).symm

/-- The constant term of a series is `1` exactly when the coefficient of the empty word
is `1`. -/
theorem component_zero_eq_one_iff {u : GradedCompletion (gradedPart ℂ (Fin m))} :
    component (gradedPart ℂ (Fin m)) 0 u = 1 ↔ seriesCoeff u [] = 1 := by
  rw [component_zero_eq_algebraMap, ← map_one (algebraMap ℂ (FreeAlgebra ℂ (Fin m))),
    (algebraMap_leftInverse (R := ℂ) (X := Fin m)).injective.eq_iff]
  rfl

/-- The linear term of a series is the variable `j` exactly when the coefficient of every
one-letter word `[x]` is `1` for `x = j` and `0` otherwise. -/
theorem component_one_eq_ι_iff {u : GradedCompletion (gradedPart ℂ (Fin m))} {j : Fin m} :
    component (gradedPart ℂ (Fin m)) 1 u = ι ℂ j ↔
      ∀ x : Fin m, seriesCoeff u [x] = if x = j then 1 else 0 := by
  classical
  have hι : ι ℂ j = component (gradedPart ℂ (Fin m)) 1 (FreeGroup.magnusVar ℂ (Fin m) j) :=
    (component_ofHomogeneous_self (𝒜 := gradedPart ℂ (Fin m)) 1
      ⟨ι ℂ j, FreeGroup.ι_mem_gradedPart_one ℂ (Fin m) j⟩).symm
  rw [hι, component_eq_component_iff_seriesCoeff]
  constructor
  · intro h x
    rw [h [x] rfl, seriesCoeff_eq_wordCoeffL, wordCoeffL_magnusVar]
    exact if_congr FreeMonoid.of_injective.eq_iff rfl rfl
  · intro h w hw
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hw
    rw [h x, seriesCoeff_eq_wordCoeffL, wordCoeffL_magnusVar]
    exact (if_congr FreeMonoid.of_injective.eq_iff rfl rfl).symm

/-- The linear term of a series is the sum of the variables exactly when the coefficient of
every one-letter word is `1`. -/
theorem component_one_eq_sum_ι_iff {u : GradedCompletion (gradedPart ℂ (Fin m))} :
    component (gradedPart ℂ (Fin m)) 1 u = ∑ l, ι ℂ l ↔
      ∀ x : Fin m, seriesCoeff u [x] = 1 := by
  constructor
  · intro h x
    rw [← repr_component_eq_seriesCoeff (d := 1) u (w := [x]) rfl, h]
    exact repr_sum_ι_of x
  · intro h
    apply (basisFreeMonoid ℂ (Fin m)).repr.injective
    ext w
    by_cases hw : w.length = 1
    · obtain ⟨x, rfl⟩ := FreeMonoid.length_eq_one.mp hw
      rw [repr_sum_ι_of x]
      exact (repr_component_eq_seriesCoeff (d := 1) u (w := [x]) rfl).trans (h x)
    · rw [repr_component_eq_zero hw, repr_eq_zero_of_mem_gradedPart sum_ι_mem_gradedPart_one hw]

/-- The algebra map of the free algebra which sends every variable to `1` takes the term of
degree `d` of a series to the sum of its coefficients on the words of length `d`. -/
theorem lift_one_component (u : GradedCompletion (gradedPart ℂ (Fin m))) (d : ℕ) :
    lift ℂ (fun _ : Fin m => (1 : ℂ)) (component (gradedPart ℂ (Fin m)) d u) =
      wordSum d (seriesCoeff u) := by
  classical
  rw [lift_one_eq_sum_repr, wordSum,
    Finsupp.sum_of_support_subset _ (s := (wordsOfLength m d).map FreeMonoid.ofList.toEmbedding)
      _ _ fun _ _ => rfl, Finset.sum_map]
  · exact Finset.sum_congr rfl fun w hw =>
      repr_component_eq_seriesCoeff u (mem_wordsOfLength.mp hw)
  · intro w hw
    rw [Finset.mem_map]
    refine ⟨FreeMonoid.toList w, mem_wordsOfLength.mpr ?_, rfl⟩
    by_contra hne
    exact Finsupp.mem_support_iff.mp hw (repr_component_eq_zero hne u)

end Milnor

end Kontsevich

end
