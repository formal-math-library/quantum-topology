/-
An integral over a power of a line as a lattice sum and residue terms, coordinate by coordinate.
-/
import Canon.Lemmas.ChernSimons.SurgerySplitting.Assembly

/-!
# Trading one coordinate after another

Let the integral of a function over one coordinate on the line through `-1/2` be the sum of its
values at the integers of a window outside the classes of the integers already taken, plus a
remainder.  Then its integral over the whole product of these lines is the sum over the tuples of
integers of pairwise distinct classes, plus the remainders of the coordinates.

## Main results

* `FurtherTheory.SeifertSplitting.rotatedContourIntegral_eq_sum_add`
-/

noncomputable section

open Finset MeasureTheory

namespace FurtherTheory.SeifertSplitting

open ChernSimons

variable {N : ℕ}

/-- The tuple with the integers `r` before `j` and `y - 1/2` from `j` on. -/
def mixedPoint {j M : ℕ} (h : j + M = N) (r : Fin j → ℤ) (y : Fin M → ℂ) (i : Fin N) : ℂ :=
  if hi : (i : ℕ) < j then (r ⟨i, hi⟩ : ℂ) else y ⟨(i : ℕ) - j, by omega⟩ - 1 / 2

/-- The tuple with the integers `r` before `j`, `0` at `j` and `y - 1/2` after `j`. -/
def puncturedPoint (j : Fin N) (r : Fin j → ℤ) (y : Fin (N - (j + 1)) → ℂ) (i : Fin N) : ℂ :=
  if h : i < j then (r ⟨i, h⟩ : ℂ) else if h : j < i then y ⟨i - (j + 1), by omega⟩ - 1 / 2 else 0

/-- The tuples of integers of `W` of pairwise distinct classes mod `l`. -/
def regularTuples (l : ℕ) (W : Finset ℤ) (j : ℕ) : Finset (Fin j → ℤ) :=
  (Fintype.piFinset fun _ : Fin j => W).filter fun r => ∀ i i', i ≠ i' → ¬ (l : ℤ) ∣ r i - r i'

/-- Taking one more integer is putting it at the coordinate left out. -/
theorem mixedPoint_snoc (j : Fin N) (r : Fin j → ℤ) (z : ℤ) (y : Fin (N - (j + 1)) → ℂ) :
    mixedPoint (show (j : ℕ) + 1 + (N - (j + 1)) = N by omega) (Fin.snoc r z) y =
      Function.update (puncturedPoint j r y) j z := by
  funext i
  rcases lt_trichotomy i j with hi | hi | hi
  · have hi' : (i : ℕ) < j := hi
    rw [Function.update_of_ne hi.ne, mixedPoint, puncturedPoint, dif_pos (by omega), dif_pos hi,
      show (⟨(i : ℕ), _⟩ : Fin ((j : ℕ) + 1)) = (⟨i, hi⟩ : Fin j).castSucc from rfl,
      Fin.snoc_castSucc]
  · subst hi
    rw [Function.update_self, mixedPoint, dif_pos (by omega),
      show (⟨(i : ℕ), _⟩ : Fin ((i : ℕ) + 1)) = Fin.last i from rfl, Fin.snoc_last]
  · have hi' : (j : ℕ) < i := hi
    rw [Function.update_of_ne hi.ne', mixedPoint, puncturedPoint, dif_neg (by omega),
      dif_neg hi.not_gt, dif_pos hi]

/-- The head of the coordinates on the lines is the coordinate left out. -/
theorem mixedPoint_cons (j : Fin N) (r : Fin j → ℤ) (b : ℂ) (y : Fin (N - (j + 1)) → ℂ) :
    mixedPoint (M := N - (j + 1) + 1) (by omega) r (Fin.cons b y) =
      Function.update (puncturedPoint j r y) j (b - 1 / 2) := by
  funext i
  rcases lt_trichotomy i j with hi | hi | hi
  · have hi' : (i : ℕ) < j := hi
    rw [Function.update_of_ne hi.ne, mixedPoint, puncturedPoint, dif_pos hi', dif_pos hi]
  · subst hi
    rw [Function.update_self, mixedPoint, dif_neg (lt_irrefl _),
      show (⟨(i : ℕ) - i, _⟩ : Fin (N - (i + 1) + 1)) = 0 from Fin.ext (by simp), Fin.cons_zero]
  · have hi' : (j : ℕ) < i := hi
    rw [Function.update_of_ne hi.ne', mixedPoint, puncturedPoint, dif_neg (by omega),
      dif_neg hi.not_gt, dif_pos hi,
      show (⟨(i : ℕ) - j, _⟩ : Fin (N - (j + 1) + 1)) =
        (⟨(i : ℕ) - (j + 1), by omega⟩ : Fin (N - (j + 1))).succ from Fin.ext (by simp; omega),
      Fin.cons_succ]

/-- A regular tuple is a regular one with a further integer of another class. -/
theorem sum_regularTuples_succ (l : ℕ) (W : Finset ℤ) (j : ℕ) (G : (Fin (j + 1) → ℤ) → ℂ) :
    ∑ r ∈ regularTuples l W (j + 1), G r =
      ∑ r ∈ regularTuples l W j, ∑ z ∈ W.filter fun z => ¬ ∃ i, (l : ℤ) ∣ z - r i,
        G (Fin.snoc r z) := by
  rw [Finset.sum_sigma']
  symm
  refine sum_bij (fun x _ => Fin.snoc x.1 x.2) ?_ ?_ ?_ fun x _ => rfl
  · rintro ⟨r, z⟩ hx
    simp only [regularTuples, mem_sigma, mem_filter, Fintype.mem_piFinset, not_exists] at hx ⊢
    obtain ⟨⟨hW, hreg⟩, hz, hzr⟩ := hx
    refine ⟨fun i => ?_, fun i i' => ?_⟩
    · induction i using Fin.lastCases with
      | last => rwa [Fin.snoc_last]
      | cast i => rw [Fin.snoc_castSucc]; exact hW i
    · induction i using Fin.lastCases with
      | last =>
        induction i' using Fin.lastCases with
        | last => exact fun h => absurd rfl h
        | cast i' => intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hzr i'
      | cast i =>
        induction i' using Fin.lastCases with
        | last =>
          intro _
          rw [Fin.snoc_last, Fin.snoc_castSucc, ← neg_sub, dvd_neg]
          exact hzr i
        | cast i' =>
          intro h
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hreg i i' fun e => h (by rw [e])
  · rintro ⟨r, z⟩ _ ⟨r', z'⟩ _ e
    simp only [Fin.snoc_injective2.eq_iff] at e
    rw [e.1, e.2]
  · intro r hr
    simp only [regularTuples, mem_filter, Fintype.mem_piFinset] at hr
    refine ⟨⟨Fin.init r, r (Fin.last j)⟩, ?_, Fin.snoc_init_self r⟩
    simp only [regularTuples, mem_sigma, mem_filter, Fintype.mem_piFinset, not_exists]
    exact ⟨⟨fun i => hr.1 _, fun i i' h => hr.2 _ _ ((Fin.castSucc_injective _).ne h)⟩, hr.1 _,
      fun i => hr.2 _ _ (Fin.castSucc_lt_last i).ne'⟩

variable {F : (Fin N → ℂ) → ℂ} {ω : ℂ} {l : ℕ} {W : Finset ℤ}
  {R : ∀ j : Fin N, (Fin j → ℤ) → (Fin N → ℂ) → ℂ}

/-- The first `j` coordinates summed over the regular tuples, the others integrated. -/
def partialSum (F : (Fin N → ℂ) → ℂ) (ω : ℂ) (l : ℕ) (W : Finset ℤ) {j M : ℕ} (h : j + M = N) : ℂ :=
  ∑ r ∈ regularTuples l W j, rotatedContourIntegral ω fun y : Fin M → ℂ => F (mixedPoint h r y)

variable
  (hint : ∀ {j M : ℕ} (h : j + M = N) (r : Fin j → ℤ),
    Integrable fun u : Fin M → ℝ => F (mixedPoint h r fun i => ω * (u i : ℂ)))
  (hstep : ∀ (j : Fin N) (r : Fin j → ℤ), r ∈ regularTuples l W j →
    ∀ v : Fin (N - (j + 1)) → ℝ,
      let x := puncturedPoint j r fun i => ω * (v i : ℂ)
      ω * ∫ t : ℝ, F (Function.update x j (ω * t - 1 / 2)) =
        (∑ z ∈ W.filter fun z => ¬ ∃ i, (l : ℤ) ∣ z - r i, F (Function.update x j (z : ℂ))) +
          R j r x)
include hint hstep

/-- Trading one coordinate. -/
theorem partialSum_succ (j : Fin N) :
    partialSum F ω l W (j := j) (M := N - (j + 1) + 1) (by omega) =
      partialSum F ω l W (j := j + 1) (M := N - (j + 1)) (by omega) +
        ∑ r ∈ regularTuples l W j, rotatedContourIntegral ω fun y : Fin (N - (j + 1)) → ℂ =>
          R j r (puncturedPoint j r y) := by
  rw [partialSum, partialSum, sum_regularTuples_succ, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨htot, hsplit⟩ := SurgerySplitting.integral_fin_succ _
    (hint (M := N - (j + 1) + 1) (by omega) r)
  have hcons : ∀ (t : ℝ) (v : Fin (N - (j + 1)) → ℝ),
      (fun i => ω * (((Fin.cons t v : Fin (N - (j + 1) + 1) → ℝ) i : ℝ) : ℂ)) =
        Fin.cons (ω * t) fun i => ω * (v i : ℂ) := fun t v => by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  simp only [hcons, mixedPoint_cons] at htot hsplit
  have hsum : Integrable fun v : Fin (N - (j + 1)) → ℝ =>
      ∑ z ∈ W.filter fun z => ¬ ∃ i, (l : ℤ) ∣ z - r i,
        F (Function.update (puncturedPoint j r fun i => ω * (v i : ℂ)) j z) :=
    integrable_finsetSum _ fun z _ => by
      simpa only [mixedPoint_snoc] using hint (M := N - (j + 1)) (by omega) (Fin.snoc r z)
  have hres : Integrable fun v : Fin (N - (j + 1)) → ℝ =>
      R j r (puncturedPoint j r fun i => ω * (v i : ℂ)) :=
    ((htot.const_mul ω).sub hsum).congr (Filter.Eventually.of_forall fun v => by
      simp only [Pi.sub_apply, hstep j r hr v]; ring)
  simp only [rotatedContourIntegral]
  rw [hsplit, pow_succ, mul_assoc, ← integral_const_mul]
  simp only [hstep j r hr]
  rw [integral_add hsum hres, integral_finsetSum _ fun z _ => by
    simpa only [mixedPoint_snoc] using hint (M := N - (j + 1)) (by omega) (Fin.snoc r z),
    mul_add, mul_sum]
  simp only [mixedPoint_snoc]

/-- Every coordinate from `j` on is traded. -/
theorem partialSum_eq_sum_add : ∀ {M j : ℕ} (h : j + M = N),
    partialSum F ω l W h = partialSum F ω l W (Nat.add_zero N) +
      ∑ i ∈ (univ : Finset (Fin N)).filter fun i : Fin N => j ≤ (i : ℕ),
        ∑ r ∈ regularTuples l W i, rotatedContourIntegral ω fun y : Fin (N - (i + 1)) → ℂ =>
          R i r (puncturedPoint i r y) := by
  intro M
  induction M with
  | zero =>
    intro j h
    obtain rfl : j = N := by omega
    rw [sum_eq_zero fun i hi => absurd (mem_filter.1 hi).2 (by omega), add_zero]
  | succ M ih =>
    intro j h
    obtain rfl : M = N - (j + 1) := by omega
    have e : (univ : Finset (Fin N)).filter (fun i : Fin N => j ≤ (i : ℕ)) =
        insert ⟨j, by omega⟩ ((univ : Finset (Fin N)).filter fun i : Fin N => j + 1 ≤ (i : ℕ)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [e, sum_insert (by simp), partialSum_succ hint hstep ⟨j, by omega⟩, ih (j := j + 1),
      add_assoc, add_comm (∑ _i ∈ _, _)]

/-- **Trading all coordinates.**  The integral over the lines through `-1/2` is the sum over the
regular tuples plus the remainders. -/
theorem rotatedContourIntegral_eq_sum_add :
    (rotatedContourIntegral ω fun y : Fin N → ℂ => F fun i => y i - 1 / 2) =
      ∑ r ∈ regularTuples l W N, F (fun i => (r i : ℂ)) +
        ∑ j : Fin N, ∑ r ∈ regularTuples l W j,
          rotatedContourIntegral ω fun y : Fin (N - (j + 1)) → ℂ =>
            R j r (puncturedPoint j r y) := by
  have hall := partialSum_eq_sum_add hint hstep (Nat.zero_add N)
  rw [filter_true_of_mem fun _ _ => Nat.zero_le _] at hall
  have h0 : partialSum F ω l W (Nat.zero_add N) =
      rotatedContourIntegral ω fun y : Fin N → ℂ => F fun i => y i - 1 / 2 := by
    rw [partialSum, show regularTuples l W 0 = {Fin.elim0} by
      ext r; simp [regularTuples, eq_iff_true_of_subsingleton], sum_singleton]
    rfl
  have hN : partialSum F ω l W (Nat.add_zero N) =
      ∑ r ∈ regularTuples l W N, F fun i => (r i : ℂ) := by
    refine sum_congr rfl fun r _ => ?_
    rw [rotatedContourIntegral, pow_zero, one_mul, integral_unique]
    simp only [measureReal_def, MeasureTheory.volume_pi, Measure.pi_univ, univ_eq_empty,
      prod_empty, ENNReal.toReal_one, one_smul]
    congr 1
    funext i
    rw [mixedPoint, dif_pos i.isLt]
  rw [← h0, hall, hN]

end FurtherTheory.SeifertSplitting

end
