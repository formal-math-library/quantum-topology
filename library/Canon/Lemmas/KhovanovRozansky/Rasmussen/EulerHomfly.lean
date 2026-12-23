import Canon.Lemmas.KhovanovRozansky.Rasmussen.EulerHomflyCollapsed
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Markov
import Canon.Lemmas.Algebra.LaurentSeriesSpecialize
import Canon.Lemmas.Soergel.EulerSeries
import Canon.Lemmas.Soergel.EulerHomfly

/-!
# The Euler characteristic of `sl(n)` homology on closed braids is the HOMFLY-PT polynomial

For a braid word `w` on `m ≥ 1` strands and every `n`, the Euler characteristic
`χ = ∑ (-1) ^ i q ^ j dim Hₙ^{i,j}` of the `sl(n)` homology of the closure diagram of `w` satisfies
`(q - q⁻¹) χ = (-1) ^ (c + m + 1) (q ^ n - q ^ (-n)) P(q ^ (-n), q - q⁻¹)`, where `c` is the number
of letters of `w` and `P(a, z)` is the HOMFLY-PT polynomial of the closure diagram.

The Euler characteristic of `sl(n)` homology is that of the collapsed triply graded homology
(the limit and the second page of Rasmussen's spectral sequence), which is the value at
`a = q ^ (-n)` of the Euler characteristic of the triply graded homology, up to the sign
`(-1) ^ (e + m)` with `e` the writhe; and the latter is `(a - a⁻¹) / (q - q⁻¹)` times the
HOMFLY-PT polynomial at `z = q - q⁻¹`.  The value at `a = q ^ (-n)` of a Laurent series in `q`
whose coefficients are Laurent polynomials in `a` is formed for the series in which only
finitely many powers of `a` occur: here the `m + 1` powers `a ^ (2 * I - m - e)`, `0 ≤ I ≤ m`.

## Main statements

* `KhovanovRozansky.Rasmussen.coeff_coeff_eulerCharacteristic_eq_zero`: the powers of `a` that
  do not occur in the Euler characteristic of the triply graded homology.
* `KhovanovRozansky.Rasmussen.coeff_specialize_eulerCharacteristic`: the coefficients of its value
  at `a = q ^ (-n)`.
* `KhovanovRozansky.Rasmussen.exists_eulerCharacteristic_linkHomology_closureDiagram`: the Euler
  characteristic of `sl(n)` homology on closed braids.
-/

open LaurentPolynomial Module

namespace KhovanovRozansky
namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The coefficient of `q ^ g` in the Euler characteristic of a braid word is the sum that
defines it: no default value is taken. -/
theorem coeff_eulerCharacteristic_rouquierEH (e g : ℤ) :
    (Soergel.eulerCharacteristic (Soergel.rouquierEH ℚ m w) e).coeff g =
      Soergel.eulerCoeff (Soergel.rouquierEH ℚ m w) e g := by
  have hb : BddBelow (Function.support (Soergel.eulerCoeff (Soergel.rouquierEH ℚ m w) e)) := by
    obtain ⟨c, hc⟩ := (Soergel.finite_tripleHomology_rouquierEH (K := ℚ) w).2.2
    refine ⟨c + m, fun g hg => ?_⟩
    by_contra hlt
    refine hg (finsum_eq_zero_of_forall_eq_zero fun x => ?_)
    have hs : Subsingleton
        (Soergel.tripleHomology (Soergel.rouquierEH ℚ m w) x.1 (g - m) x.2) := by
      by_contra hns
      have := hc ⟨x.1, x.2, not_subsingleton_iff_nontrivial.mp hns⟩
      omega
    rw [Module.finrank_zero_of_subsingleton]
    simp
  rw [Soergel.eulerCharacteristic, dif_pos hb, HahnSeries.coeff_ofSuppBddBelow]

/-- The coefficient of `a ^ A q ^ g` in the Euler characteristic of a braid word is the sum of
the terms `(-1) ^ (i + k) * dim H^{i, g - m, k}` over the pairs `(i, k)` with
`2 * i - m - e = A`. -/
theorem coeff_coeff_eulerCharacteristic_rouquierEH (e g A : ℤ) :
    ((Soergel.eulerCharacteristic (Soergel.rouquierEH ℚ m w) e).coeff g).coeff A =
      ∑ᶠ x : ℤ × ℤ, if 2 * x.1 - m - e = A then
        (((x.1 + x.2).negOnePow : ℤ) * (finrank ℚ (Soergel.tripleHomology
          (Soergel.rouquierEH ℚ m w) x.1 (g - m) x.2) : ℤ)) else 0 := by
  rw [coeff_eulerCharacteristic_rouquierEH, Soergel.eulerCoeff]
  have hfin : (Function.support fun x : ℤ × ℤ =>
      (((x.1 + x.2).negOnePow : ℤ) * (finrank ℚ (Soergel.tripleHomology
        (Soergel.rouquierEH ℚ m w) x.1 (g - m) x.2) : ℤ)) •
          (T (2 * x.1 - m - e) : LaurentPolynomial ℤ)).Finite := by
    refine ((Soergel.finite_tripleHomology_rouquierEH (K := ℚ) w).2.1 (g - m)).subset
      fun x hx => ?_
    by_contra hns
    apply hx
    have hs : Subsingleton
        (Soergel.tripleHomology (Soergel.rouquierEH ℚ m w) x.1 (g - m) x.2) :=
      not_nontrivial_iff_subsingleton.mp hns
    simp [Module.finrank_zero_of_subsingleton]
  have h := AddMonoidHom.map_finsum ((Finsupp.applyAddHom A).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := ℤ) (M := ℤ)).toAddMonoidHom) hfin
  refine h.trans (finsum_congr fun x => ?_)
  show ((_ : ℤ) • (T (2 * x.1 - m - e) : LaurentPolynomial ℤ)).coeff A = _
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, T_apply]
  simp

/-- The exponents of `a` in the Euler characteristic of the triply graded homology of a braid
word on `m` strands: the `2 * I - m - e` with `0 ≤ I ≤ m`, where `e` is the writhe. -/
def eulerWindow : Finset ℤ :=
  (Finset.range (m + 1)).image fun I : ℕ => 2 * (I : ℤ) - m - writhe w

/-- The powers of `a` outside the window do not occur in the Euler characteristic of a braid
word: the Hochschild degrees of its triply graded homology lie between `0` and the number of
strands. -/
theorem coeff_coeff_eulerCharacteristic_eq_zero (g A : ℤ) (hA : A ∉ eulerWindow w) :
    ((Soergel.eulerCharacteristic (Soergel.rouquierEH ℚ m w) (writhe w)).coeff g).coeff A = 0 := by
  rw [coeff_coeff_eulerCharacteristic_rouquierEH]
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  split_ifs with h
  · have hx : x.1 < 0 ∨ (m : ℤ) < x.1 := by
      by_contra hx
      apply hA
      rw [eulerWindow, Finset.mem_image]
      refine ⟨x.1.toNat, Finset.mem_range.mpr (by omega), ?_⟩
      rw [← h, Int.toNat_of_nonneg (by omega)]
    rw [Soergel.finrank_tripleHomology_eq_zero_of_degree _ _ _ hx]
    simp
  · rfl

/-- The coefficient of `a ^ (2 * I - m - e) q ^ g` in the Euler characteristic of a braid word is
the alternating sum over the homological degrees of the dimensions of the pieces of Hochschild
degree `I` and polynomial degree `g - m`. -/
theorem coeff_coeff_eulerCharacteristic_window (e g I : ℤ) :
    ((Soergel.eulerCharacteristic (Soergel.rouquierEH ℚ m w) e).coeff g).coeff
        (2 * I - m - e) =
      ∑ᶠ k : ℤ, (((I + k).negOnePow : ℤ) * (finrank ℚ (Soergel.tripleHomology
          (Soergel.rouquierEH ℚ m w) I (g - m) k) : ℤ)) := by
  rw [coeff_coeff_eulerCharacteristic_rouquierEH]
  set F : ℤ × ℤ → ℤ := fun x => if 2 * x.1 - m - e = 2 * I - m - e then
    (((x.1 + x.2).negOnePow : ℤ) * (finrank ℚ (Soergel.tripleHomology
      (Soergel.rouquierEH ℚ m w) x.1 (g - m) x.2) : ℤ)) else 0 with hF
  have h1 : ∑ᶠ x, F x = ∑ᶠ x ∈ Set.range (fun k : ℤ => (I, k)), F x := by
    rw [finsum_mem_def, Set.indicator_eq_self.mpr]
    intro x hx
    refine ⟨x.2, Prod.ext ?_ rfl⟩
    by_contra hne
    apply hx
    have hne' : ¬ (2 * x.1 - m - e = 2 * I - m - e) := fun h => hne (by simp; omega)
    simp only [hF, if_neg hne']
  rw [h1, finsum_mem_range (Prod.mk_right_injective I)]
  refine finsum_congr fun k => ?_
  simp [hF]

/-- **The coefficients of the value at `a = q ^ (-n)`.**  The coefficient of `q ^ j` in the value
at `a = q ^ (-n)` of the Euler characteristic of a braid word on `m` strands with writhe `e` is
the sum over the Hochschild degrees `I` from `0` to `m` of the alternating sums over the
homological degrees of the dimensions of the pieces of polynomial degree
`j - m + n * (2 * I - m - e)`. -/
theorem coeff_specialize_eulerCharacteristic (j : ℤ) :
    (LaurentSeries.specialize ℤ n (eulerWindow w)
        (Soergel.eulerCharacteristic (Soergel.rouquierEH ℚ m w) (writhe w))).coeff j =
      ∑ I ∈ Finset.range (m + 1), ∑ᶠ k : ℤ,
        ((((I : ℤ) + k).negOnePow : ℤ) * (finrank ℚ (Soergel.tripleHomology
          (Soergel.rouquierEH ℚ m w) I (j - m + n * (2 * I - m - writhe w)) k) : ℤ)) := by
  rw [LaurentSeries.coeff_specialize, eulerWindow, Finset.sum_image fun a _ b _ h => by
    simpa using h]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [coeff_coeff_eulerCharacteristic_window,
    show j + (n : ℤ) * (2 * (I : ℤ) - m - writhe w) - m =
      j - m + n * (2 * I - m - writhe w) by ring]

/-- The writhe `e` of a braid word and the number `c` of its letters have the same parity:
`(-1) ^ (e + k) = (-1) ^ (c + k)` for every natural number `k`. -/
theorem negOnePow_writhe_add (k : ℕ) :
    (((writhe w + k).negOnePow : ℤˣ) : ℤ) = (-1) ^ (w.length + k) := by
  have h : writhe w + k = ((w.length + k : ℕ) : ℤ) - 2 * (w.countP fun a => !a.2) := by
    have := List.length_eq_countP_add_countP (fun a : Fin (m - 1) × Bool => a.2) (l := w)
    simp only [Bool.not_eq_true] at this
    have h2 : (w.countP fun a => !a.2) = w.countP fun a => decide (a.2 = false) :=
      List.countP_congr fun x _ => by cases x.2 <;> simp
    rw [writhe, h2]
    push_cast
    omega
  rw [h, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one, Int.coe_negOnePow_natCast]

/-- **The Euler characteristic of `sl(n)` homology on closed braids is the HOMFLY-PT polynomial
at `a = q ^ (-n)`.**  Let `w` be a braid word on `m ≥ 1` strands with `c` letters, and let `χ` be
the Laurent series in `q` whose coefficient of `q ^ j` is the alternating sum over the
cohomological degrees `i` of the dimensions of the `sl(n)` homology `Hₙ^{i,j}` of the closure
diagram of `w`.  Then `(q - q⁻¹) χ = (-1) ^ (c + m + 1) (q ^ n - q ^ (-n)) P(q ^ (-n), q - q⁻¹)`,
where `P(a, z)` is the HOMFLY-PT polynomial of the closure diagram; the units `u` and `v` of the
ring of Laurent series are `q - q⁻¹` and `q ^ (-n)`. -/
theorem exists_eulerCharacteristic_linkHomology_closureDiagram (hm : 1 ≤ m) :
    ∃ (u v : (LaurentSeries ℤ)ˣ) (χ : LaurentSeries ℤ),
      (u : LaurentSeries ℤ) = HahnSeries.single 1 1 - HahnSeries.single (-1) 1 ∧
      (v : LaurentSeries ℤ) = HahnSeries.single (-(n : ℤ)) 1 ∧
      (∀ j : ℤ, χ.coeff j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ (linkHomology n
        (Braid.closureDiagram w) (Braid.closureOrientation w) i j) : ℤ)) ∧
      (u : LaurentSeries ℤ) * χ = (-1) ^ (w.length + m + 1) *
        ((HahnSeries.single (n : ℤ) 1 - HahnSeries.single (-(n : ℤ)) 1) *
          LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ HahnSeries.C v) u
            (LinkPoly.homflyPT (Braid.closureDiagram w) (Braid.closureOrientation w))) := by
  obtain ⟨u, hu⟩ := LaurentSeries.exists_unit_eq_single_sub_single (k := ℤ)
  obtain ⟨u', hu'⟩ := LaurentSeries.exists_unit_eq_single_sub_single (k := ℤ[T;T⁻¹])
  have h := Soergel.eulerCharacteristic_rouquierEH_mul_eq_homflyPT hm w u' hu'
  rw [← writhe_eq_toAdd_exponentSum] at h
  have key := LaurentSeries.mul_specialize_eq ℤ n (eulerWindow w) _
    (coeff_coeff_eulerCharacteristic_eq_zero w) _ u hu u' hu' h
  refine ⟨u, LaurentSeries.unitSingle ℤ (-n), ((writhe w + m).negOnePow : ℤ) •
    LaurentSeries.specialize ℤ n (eulerWindow w)
      (Soergel.eulerCharacteristic (Soergel.rouquierEH ℚ m w) (writhe w)), hu, rfl,
    fun j => ?_, ?_⟩
  · rw [finsum_negOnePow_finrank_linkHomology_closureDiagram,
      finsum_negOnePow_finrank_collapsedHHH_eq_sum, HahnSeries.coeff_smul,
      coeff_specialize_eulerCharacteristic, smul_eq_mul]
  · rw [mul_smul_comm, key, negOnePow_writhe_add, pow_succ, zsmul_eq_mul]
    push_cast
    ring

end Rasmussen
end KhovanovRozansky
