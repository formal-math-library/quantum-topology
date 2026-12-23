import Canon.Lemmas.FurtherNotions.StableMap.DoubleCover
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The genus of a double cover

## Main results

* `FurtherNotions.StableMap.finrank_quotient_doubleCover`: the double cover of the projective line that
  is branched over `2 * m` points has genus `m - 1`.
-/

noncomputable section

universe u

open Polynomial LaurentPolynomial

namespace FurtherNotions.StableMap

section Coefficients

variable {k : Type u} [CommRing k]

/-- The coefficient of a polynomial, read as a Laurent polynomial, in a degree `n ≥ 0` is that of
the polynomial. -/
theorem coeff_toLaurent_natCast (f : k[X]) (n : ℕ) : (toLaurent f).coeff n = f.coeff n := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.cast_injective _ n

/-- A polynomial, read as a Laurent polynomial, has no coefficients in negative degrees. -/
theorem coeff_toLaurent_of_neg (f : k[X]) {n : ℤ} (hn : n < 0) : (toLaurent f).coeff n = 0 := by
  rw [coeff_toLaurent]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨i, rfl⟩
  exact absurd hn (by simp)

/-- Multiplication by `T m` shifts the coefficients of a Laurent polynomial by `m`. -/
theorem coeff_mul_T (f : k[T;T⁻¹]) (m n : ℤ) : (f * T m).coeff n = f.coeff (n - m) :=
  (AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (n - m) fun _ _ => eq_sub_iff_add_eq.symm).trans
    (mul_one _)

/-- The truncation of a Laurent polynomial has its coefficients in the degrees `n ≥ 0`. -/
theorem coeff_trunc (f : k[T;T⁻¹]) (n : ℕ) : (trunc f).coeff n = f.coeff n := by
  rfl

/-- A Laurent polynomial without negative coefficients is a polynomial. -/
theorem toLaurent_trunc {f : k[T;T⁻¹]} (hf : ∀ n < 0, f.coeff n = 0) : toLaurent (trunc f) = f := by
  refine LaurentPolynomial.ext fun n => ?_
  obtain hn | hn := lt_or_ge n 0
  · rw [coeff_toLaurent_of_neg _ hn, hf n hn]
  · lift n to ℕ using hn
    exact coeff_toLaurent_natCast _ n

/-- A Laurent polynomial without coefficients between `-N` and `0` is the sum of a polynomial and
one in the inverse coordinate. -/
theorem exists_eq_add_mul_T {f : k[T;T⁻¹]} {N : ℕ}
    (hf : ∀ n ∈ Finset.Ioo (-N : ℤ) 0, f.coeff n = 0) :
    ∃ p q : k[X], f = toLaurent p + invert (toLaurent q) * T (-N) := by
  let r := f - toLaurent (trunc f)
  have hr (n : ℤ) : r.coeff n = f.coeff n - (toLaurent (trunc f)).coeff n := rfl
  have hq : toLaurent (trunc (invert (r * T N))) = invert (r * T N) :=
    toLaurent_trunc fun n hn => by
      rw [invert_apply, coeff_mul_T, hr]
      obtain h | h := lt_or_ge (-n - N) 0
      · rw [hf _ (Finset.mem_Ioo.2 ⟨by lia, h⟩), coeff_toLaurent_of_neg _ h, sub_zero]
      · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h
        rw [hi, coeff_toLaurent_natCast, coeff_trunc, sub_self]
  refine ⟨trunc f, trunc (invert (r * T N)), ?_⟩
  rw [hq, involutive_invert, mul_T_assoc, add_neg_cancel, T_zero, mul_one, add_sub_cancel]

end Coefficients

section Genus

variable {k : Type u} [Field k] {m : ℕ} {b : k[X]} (hb : b.natDegree ≤ 2 * m)

/-- The coefficients of the square root in negative degrees above `-m`. -/
def middleCoeff : (doubleCover k hb).L →ₗ[k] Finset.Ioo (-m : ℤ) 0 → k where
  toFun z j := QuadraticAlgebra.im (R := k[T;T⁻¹]) (a := toLaurent b) (b := 0) z |>.coeff j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The genus of a double cover.** On the double cover of the projective line given by a
polynomial of degree at most `2 * m`, the functions on the overlap of the two charts, modulo sums of
functions on the charts, have dimension `m - 1`, or `0` for `m = 0`. -/
theorem finrank_quotient_doubleCover :
    Module.finrank k ((doubleCover k hb).L ⧸
      (LinearMap.range ((doubleCover k hb).res 0).toLinearMap ⊔
        LinearMap.range ((doubleCover k hb).res 1).toLinearMap)) = m - 1 := by
  have hs : Function.Surjective (middleCoeff hb) := fun g =>
    ⟨⟨0, .ofCoeff (Finsupp.extendDomain (Finsupp.equivFunOnFinite.symm g))⟩,
      funext fun j => DFunLike.congr_fun (Finsupp.subtypeDomain_extendDomain _) j⟩
  have hk : LinearMap.ker (middleCoeff hb) =
      LinearMap.range ((doubleCover k hb).res 0).toLinearMap ⊔
        LinearMap.range ((doubleCover k hb).res 1).toLinearMap := by
    refine le_antisymm (fun z hz => ?_) (sup_le ?_ ?_)
    · obtain ⟨p₀, q₀, h₀⟩ := exists_eq_add_mul_T (N := 0) (f := QuadraticAlgebra.re z) (by simp)
      obtain ⟨p₁, q₁, h₁⟩ := exists_eq_add_mul_T (N := m) (f := QuadraticAlgebra.im z)
        fun n hn => congrFun hz ⟨n, hn⟩
      refine Submodule.mem_sup.2
        ⟨_, ⟨⟨p₀, p₁⟩, rfl⟩, _, ⟨⟨q₀, q₁⟩, rfl⟩, QuadraticAlgebra.ext ?_ ?_⟩
      · change toLaurent p₀ + invert (toLaurent q₀) = _
        rw [h₀, Nat.cast_zero, neg_zero, T_zero, mul_one]
      · change toLaurent p₁ * 1 + invert (toLaurent q₁) * T (-m) = _
        rw [h₁, mul_one]
    · rintro _ ⟨a, rfl⟩
      refine funext fun j => ?_
      change (toLaurent (QuadraticAlgebra.im a) * 1).coeff (j : ℤ) = 0
      rw [mul_one, coeff_toLaurent_of_neg _ (Finset.mem_Ioo.1 j.2).2]
    · rintro _ ⟨a, rfl⟩
      refine funext fun j => ?_
      have := Finset.mem_Ioo.1 j.2
      change (invert (toLaurent (QuadraticAlgebra.im a)) * T (-m)).coeff (j : ℤ) = 0
      rw [coeff_mul_T, invert_apply, coeff_toLaurent_of_neg _ (by lia)]
  rw [← hk, ((middleCoeff hb).quotKerEquivOfSurjective hs).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Int.card_Ioo]
  lia

end Genus

end FurtherNotions.StableMap
