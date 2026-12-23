/-
Existence and uniqueness of the classes for degrees in any unit.
-/
import Canon.Lemmas.FloerLinks.Webster.Proofs.ClassPairing

/-!
# Classes for degrees in units of `1 / D`

For every unit `1 / D` of the degrees an object of `𝒱^λ` has at most one class. It has one exactly
when its Euler characteristics have only exponents in `(1 / det C) ℤ`, as they always do when `D`
divides the determinant of the Cartan matrix.

## Main results

* `FurtherNotions.WebsterClass.eq_of_isClass`: there is at most one class.
* `FurtherNotions.WebsterClass.exists_isClass_iff`: when there is a class.
-/

noncomputable section

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FurtherNotions.WebsterClass

open FoamCat.Webster FloerLinks.Webster KLR KLR.CupCap QuantumGroup

section Units

variable (N D : ℕ) [NeZero N] [NeZero D]

open scoped Classical in
/-- The part of a series in `q^(-1/D)` with exponents in `(1/N) ℤ`, as a series in `q^(-1/N)`. -/
def changeUnit : QSeries →+ QSeries :=
  AddMonoidHom.mk' (fun f =>
    (⟨fun i => if (N : ℤ) ∣ i * D then QSeries.coeff f (i * D / N) else 0, by
      obtain ⟨B, hB⟩ := exists_forall_coeff_eq_zero fun _ : Unit => f
      refine (BddBelow.isWF ⟨-|B * N|, fun i hi => le_of_not_gt fun hlt =>
        Function.mem_support.1 hi ?_⟩).isPWO
      refine ite_eq_right_iff.2 fun _ => hB () _ ?_
      have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
      have hD : (1 : ℤ) ≤ D := by exact_mod_cast NeZero.one_le
      refine Int.ediv_lt_of_lt_mul hN ?_
      nlinarith [neg_abs_le (B * N : ℤ), abs_nonneg (B * N : ℤ)]⟩ : LaurentSeries ℤ))
    fun f g => HahnSeries.ext (funext fun i => by
      show (if (N : ℤ) ∣ i * D then QSeries.coeff (f + g) (i * D / N) else 0) =
        (if (N : ℤ) ∣ i * D then QSeries.coeff f (i * D / N) else 0) +
          if (N : ℤ) ∣ i * D then QSeries.coeff g (i * D / N) else 0
      split_ifs
      · exact map_add (coeffHom _) f g
      · exact (add_zero _).symm)

variable {N D}

/-- The coefficients with respect to the new unit. -/
theorem coeff_changeUnit_of_eq {f : QSeries} {i j : ℤ} (h : i * D = j * N) :
    QSeries.coeff (changeUnit N D f) i = QSeries.coeff f j := by
  have hN : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne N)
  refine (if_pos (Dvd.intro_left j h.symm)).trans ?_
  rw [h, Int.mul_ediv_cancel _ hN]

/-- The other coefficients vanish. -/
theorem coeff_changeUnit_of_not_dvd {f : QSeries} {i : ℤ} (h : ¬(N : ℤ) ∣ i * D) :
    QSeries.coeff (changeUnit N D f) i = 0 :=
  if_neg h

/-- The part with exponents in `(1/N) ℤ` is the same series if there are no others. -/
theorem isSameSeries_changeUnit {f : QSeries}
    (h : ∀ j, ¬(D : ℤ) ∣ j * N → QSeries.coeff f j = 0) :
    IsSameSeries N D (QSeries.coeff (changeUnit N D f)) (QSeries.coeff f) :=
  ⟨fun _ _ => coeff_changeUnit_of_eq, fun _ => coeff_changeUnit_of_not_dvd, h⟩

/-- The change of the unit and the powers of `q`. -/
theorem changeUnit_mul_single (f : QSeries) (n a : ℤ) :
    changeUnit N D (f * QSeries.single (D * n) a) =
      changeUnit N D f * QSeries.single (N * n) a := by
  have key : ∀ (g : QSeries) (m i : ℤ),
      QSeries.coeff (g * QSeries.single m a) i = QSeries.coeff g (i - m) * a := fun g m i => by
    have h := HahnSeries.coeff_mul_single_add (r := a) (x := (g : LaurentSeries ℤ)) (a := i - m)
      (b := m)
    rwa [sub_add_cancel] at h
  refine qSeries_ext fun i => ?_
  rw [key]
  by_cases hi : (N : ℤ) ∣ i * D
  · obtain ⟨j, hj⟩ := hi
    rw [coeff_changeUnit_of_eq (hj.trans (mul_comm _ _)), key,
      coeff_changeUnit_of_eq (j := j - D * n) (by linear_combination hj)]
  · rw [coeff_changeUnit_of_not_dvd hi, coeff_changeUnit_of_not_dvd fun h => hi ?_, zero_mul]
    have h' := dvd_add h (Dvd.intro (n * D) rfl : (N : ℤ) ∣ N * (n * D))
    rwa [show (i - N * n) * D + N * (n * D) = i * (D : ℤ) by ring] at h'

end Units

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]

/-- The graded dimension of `e(s) T^λ e(t)` is the same finite combination of powers of `q` in all
units. -/
theorem exists_gram_eq_sum {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
    (s t : StendhalTriple ls ν) :
    ∃ (F : Finset ℤ) (a : ℤ → ℤ), ∀ (D : ℕ) [NeZero D],
      gram C Q D ls s t = ∑ n ∈ F, QSeries.single (D * n) (a n) := by
  classical
  obtain ⟨F, hF⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _
    (GradedModuleCatB.regular (grading C Q 1 ls ν)) (isFiniteDimensional_regular C Q 1 ls ν)
  have h0 : ∀ n ∉ F, gramDim C Q 1 s t n = 0 := fun n hn => by
    have hb : grading C Q 1 ls ν n = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
      rw [← hF x]
      exact Finset.sum_eq_zero fun m hm => GradedModule.component_of_mem_ne _ hx
        fun h => hn (h ▸ hm)
    rw [gramDim, hb, Submodule.map_bot, finrank_bot]
  have h1 : ∀ (D : ℕ) [NeZero D] (n : ℤ), QSeries.coeff (gram C Q D ls s t) (D * n) =
      gramDim C Q 1 s t n := fun D _ n => by
    have h := (coeff_gram_mul (C := C) (Q := Q) (D := 1) s t n).symm
    rw [Nat.cast_one, one_mul, coeff_gram] at h
    exact (coeff_gram_mul s t n).trans h
  refine ⟨F, fun n => gramDim C Q 1 s t n, fun D _ => qSeries_ext fun j => ?_⟩
  have hD : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne D)
  rw [coeff_finsetSum]
  have hs : ∀ n a : ℤ, QSeries.coeff (QSeries.single (D * n) a) j = if j = D * n then a else 0 :=
    fun n a => by
      refine (HahnSeries.coeff_single (a := (D * n : ℤ)) (r := a) (b := j)).trans ?_
      congr
  simp only [hs]
  by_cases hj : (D : ℤ) ∣ j
  · obtain ⟨n, rfl⟩ := hj
    rw [h1 D n]
    simp only [mul_right_inj' hD]
    rw [Finset.sum_ite_eq]
    split_ifs with hn
    · rfl
    · rw [h0 n hn, Nat.cast_zero]
  · rw [coeff_gram_eq_zero s t hj]
    exact (Finset.sum_eq_zero fun n _ => if_neg fun h => hj (Dvd.intro n h.symm)).symm

variable {N D : ℕ} [NeZero N] [NeZero D]

/-- The change of the unit takes graded dimensions to graded dimensions. -/
theorem changeUnit_mul_gram {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
    (s t : StendhalTriple ls ν) (f : QSeries) :
    changeUnit N D (f * gram C Q D ls s t) = changeUnit N D f * gram C Q N ls s t := by
  obtain ⟨F, a, h⟩ := exists_gram_eq_sum (C := C) (Q := Q) s t
  rw [h D, h N, Finset.mul_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => changeUnit_mul_single f n (a n)

variable [Fintype I] [DecidableEq I] {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized}
  {S : STData C hC hN w} {col : Colouring C hC hN S.q w} {n : ℕ} {r : Fin n → (I → ℕ) × Bool}

omit [NeZero D] in
/-- **An object has at most one class.** -/
theorem eq_of_isClass {X : Cat C Q D (labels C w r)} {x y : Completion col r}
    (hx : IsClass Q D col X x) (hy : IsClass Q D col X y) : x = y := by
  have : NeZero C.index.natAbs := ⟨Int.natAbs_ne_zero.2 (C.index_ne_zero hC)⟩
  exact FloerLinks.Webster.eq_of_isClass
    (vectorsSeparated Q col (Int.natAbs_of_nonneg (C.index_pos hC).le) r) hx hy

/-- **An object has a class exactly when its Euler characteristics have only exponents that are
multiples of `1 / det C`.** -/
theorem exists_isClass_iff {X : Cat C Q D (labels C w r)} :
    (∃ x : Completion col r, IsClass Q D col X x) ↔
      ∀ (ν : Multiset I) (s : StendhalTriple (labels C w r) ν) (j : ℤ), ¬(D : ℤ) ∣ j * C.index →
        eulerCoeff C Q D (labels C w r) s (X ν) j = 0 := by
  refine ⟨fun ⟨x, a, _, ha, _⟩ ν s => (ha ν s).2.2, fun h => ?_⟩
  have : NeZero C.index.natAbs := ⟨Int.natAbs_ne_zero.2 (C.index_ne_zero hC)⟩
  have hi : ((C.index.natAbs : ℕ) : ℤ) = C.index := Int.natAbs_of_nonneg (C.index_pos hC).le
  obtain ⟨a, hfin, ha⟩ := exists_eulerSeries_eq_finite_sum_gram hC X
  refine ⟨_, fun ν t => changeUnit C.index.natAbs D (a ν t), hfin.subset fun ν ⟨t, ht⟩ =>
    ⟨t, fun h0 => ht ((congrArg (changeUnit C.index.natAbs D) h0).trans (map_zero _))⟩,
    fun ν s => ?_, rfl⟩
  have h1 := isSameSeries_changeUnit (N := C.index.natAbs) (D := D) (f := eulerSeries s (X ν))
    fun j hj => h ν s j (by rwa [hi] at hj)
  rw [hi] at h1
  have h2 : ∑ᶠ t, changeUnit C.index.natAbs D (a ν t) *
      gram C Q C.index.natAbs (labels C w r) s t =
      changeUnit C.index.natAbs D (eulerSeries s (X ν)) := by
    rw [finsum_eq_sum_of_fintype, ha ν s, map_sum]
    exact Finset.sum_congr rfl fun t _ => (changeUnit_mul_gram s t (a ν t)).symm
  rw [h2]
  exact h1

end FurtherNotions.WebsterClass

end
