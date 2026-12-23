import Canon.Lemmas.Cluster.Positivity.Exponents
import Canon.Published3.Cluster.ElementaryAutomorphism

/-!
# The elementary maps of the proof of positivity

The proof of positivity composes the elementary maps `Cluster.Positivity.SkewForm.elem` of a skew
form. For the form of an exchange matrix they are the elementary wall-crossing automorphisms
`Published3.Cluster.elementaryAutomorphism`. For any other form they have the same series as soon as
the exponents agree.

## Main results

* `Published3.Links.ElementaryAutomorphism.elem_toFun_eq`: the series of any skew form.
* `Published3.Links.ElementaryAutomorphism.elem_classicalForm`: the maps of an exchange matrix.
-/

namespace Published3.Links.ElementaryAutomorphism

open Cluster.Positivity

/-- To read a series along the multiples of a degree is to substitute the monomial of the degree. -/
theorem rayHom_eq_subst {σ : Type*} {v : σ →₀ ℕ} (hv : v ≠ 0) (f : PowerSeries ℚ) :
    rayHom hv f = f.subst (MvPowerSeries.monomial v (1 : ℚ)) := by
  classical
  have hpow (j : ℕ) : MvPowerSeries.monomial v (1 : ℚ) ^ j = MvPowerSeries.monomial (j • v) 1 := by
    rw [MvPowerSeries.monomial_pow, one_pow]
  ext ν
  rw [PowerSeries.coeff_subst (.monomial hv 1)]
  simp only [hpow]
  by_cases h : ∃ j : ℕ, ν = j • v
  · obtain ⟨j, rfl⟩ := h
    obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hv
    rw [coeff_rayHom, finsum_eq_single _ j fun i hi => ?_]
    · rw [MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
    · rw [MvPowerSeries.coeff_monomial_ne fun h => hi (Nat.eq_of_mul_eq_mul_right
        (Nat.pos_of_ne_zero ha) (DFunLike.congr_fun h a)).symm, smul_zero]
  · push Not at h
    rw [coeff_rayHom_of_forall_ne hv f h, finsum_eq_zero_of_forall_eq_zero fun j => ?_]
    rw [MvPowerSeries.coeff_monomial_ne (h j), smul_zero]

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The series of an elementary map is that of an elementary automorphism with the same exponent. -/
theorem elem_toFun_eq {V : Type*} [AddCommGroup V] (S : SkewForm ex V) {v : ex →₀ ℕ} {c c' : ℚ}
    {x : V} {m : ι → ℤ} (h : c * S.normal v x = c' * Cluster.wallHeight v m) :
    (S.elem (v, c)).toFun x = Published3.Cluster.elementaryAutomorphism ℚ v c' m := by
  rw [Published3.Cluster.elementaryAutomorphism]
  split_ifs with hv
  · rw [hv, S.elem_zero_left, MonomialMap.one_toFun]
  · rw [S.elem_toFun hv, h, rayHom_eq_subst]

/-- **The elementary maps agree.** For the skew form of an exchange matrix they are the elementary
wall-crossing automorphisms. -/
theorem elem_classicalForm {B : Matrix ι ex ℤ} (hB : ∀ i j : ex, B i j = -B j i) (v : ex →₀ ℕ)
    (c : ℚ) : ((classicalForm hB).elem (v, c)).toFun =
      Published3.Cluster.elementaryAutomorphism ℚ v c :=
  funext fun _ => elem_toFun_eq _ rfl

end Published3.Links.ElementaryAutomorphism
