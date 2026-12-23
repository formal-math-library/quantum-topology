/-
Identities between Euler classes, with their signs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.EulerUnit
import Canon.Lemmas.GromovWitten.FixedMaps.PositiveEuler
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundleClasses

/-!
# Signs in identities between Euler classes

The equivariant Euler class of a torus bundle is the product of the weights of the torus, up to
nilpotent classes.  So it is a positive number up to nilpotent classes, in the orientation in which
the circle turns every plane in the positive sense, and the factors in identities between such Euler
classes are positive.

## Main results

* `GromovWitten.CurveBundle.isNilpotent_eulerAt_sub`: the Euler class up to nilpotent classes.
* `GromovWitten.FixedMaps.TorusBundle.positiveEulerClass_eq_abs_smul`: the sign in an identity
  between Euler classes.
-/

open Finset FurtherTheory FurtherNotions StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

namespace FixedMaps.TorusBundle

variable {V : Type} {g n : V → ℕ} {B B' : TorusBundle g n} (hg : ∀ v, 2 < 2 * g v + n v)

theorem negativeRank_line (v : V) (a : ℂ) :
    (line v a : TorusBundle g n).negativeRank = if a.re < 0 then 1 else 0 :=
  Fintype.sum_unique (ι := Unit) _

variable (B B') in
theorem positiveEulerClass_sum :
    (B.sum B').positiveEulerClass hg = B.positiveEulerClass hg * B'.positiveEulerClass hg := by
  rw [positiveEulerClass, positiveEulerClass, positiveEulerClass, eulerClass_sum, negativeRank_sum,
    pow_add, smul_mul_smul_comm]

variable (B B') in
theorem positiveEulerClass_moving_sum : (B.sum B').moving.positiveEulerClass hg =
    B.moving.positiveEulerClass hg * B'.moving.positiveEulerClass hg := by
  simp only [positiveEulerClass, eulerClass_moving_sum, negativeRank_moving, negativeRank_sum,
    pow_add, smul_mul_smul_comm]

theorem positiveEulerClass_moving_of_ne_zero (h0 : ∀ i, B.weight i ≠ 0) :
    B.moving.positiveEulerClass hg = B.positiveEulerClass hg := by
  rw [positiveEulerClass, positiveEulerClass, negativeRank_moving,
    eulerClass_moving_of_ne_zero B hg h0]

variable (B) in
theorem isUnit_positiveEulerClass_moving : IsUnit (B.moving.positiveEulerClass hg) := by
  rw [positiveEulerClass, Algebra.smul_def]
  exact ((isUnit_neg_one.pow _).map _).mul (isUnit_eulerClass_moving B hg)

variable (B) in
/-- The Euler class is the product of the weights, up to nilpotent classes. -/
theorem isNilpotent_eulerClass_sub : IsNilpotent
    (B.eulerClass hg - algebraMap ℂ _ (∏ i, B.weight i ^ Fintype.card (B.coord i))) := by
  let π := Ideal.Quotient.mkₐ ℂ (nilradical (evenRing (∀ v, Moduli (g v) (n v))))
  have hπ {x y : evenRing (∀ v, Moduli (g v) (n v))} : IsNilpotent (x - y) ↔ π x = π y :=
    mem_nilradical.symm.trans (Ideal.Quotient.eq).symm
  rw [hπ, eulerClass, map_prod, map_prod, map_prod]
  refine prod_congr rfl fun i _ => hπ.1 ?_
  have h := ((B.bundle i).isNilpotent_eulerAt_sub (hg _) (B.weight i)).map
    (evenPullback ⟨fun x : ∀ v, Moduli (g v) (n v) => x (B.vertex i), continuous_apply _⟩)
  rwa [map_sub, AlgHom.commutes] at h

variable (B) in
/-- The Euler class of a bundle that the torus fixes is nilpotent, unless the fibres vanish. -/
theorem isNilpotent_eulerClass (hw : ∀ i, B.weight i = 0) (hr : B.rank ≠ 0) :
    IsNilpotent (B.eulerClass hg) := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hr
  have h := B.isNilpotent_eulerClass_sub hg
  rwa [prod_eq_zero (mem_univ i) (by rw [hw, zero_pow hi]), map_zero, sub_zero] at h

/-- In the positive orientation, the Euler class is a positive number up to nilpotent classes. -/
theorem exists_isNilpotent_positiveEulerClass_sub (hw : ∀ i, (B.weight i).im = 0)
    (h0 : ∀ i, B.weight i ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ IsNilpotent (B.positiveEulerClass hg - algebraMap ℂ _ r) := by
  refine ⟨∏ i, |(B.weight i).re| ^ Fintype.card (B.coord i), prod_pos fun i _ =>
    pow_pos (abs_pos.2 fun h => h0 i (Complex.ext h (hw i))) _, ?_⟩
  have h1 : ((∏ i, |(B.weight i).re| ^ Fintype.card (B.coord i) : ℝ) : ℂ) =
      (-1) ^ B.negativeRank * ∏ i, B.weight i ^ Fintype.card (B.coord i) := by
    rw [negativeRank, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    have h2 : B.weight i = ((B.weight i).re : ℂ) := Complex.ext rfl (hw i)
    split_ifs with h3
    · rw [← mul_pow, abs_of_neg h3, h2]
      push_cast
      simp
    · rw [pow_zero, one_mul, abs_of_nonneg (not_lt.1 h3), Complex.ofReal_pow, ← h2]
  rw [h1, map_mul, ← Algebra.smul_def, positiveEulerClass, ← smul_sub]
  exact (B.isNilpotent_eulerClass_sub hg).smul _

/-- **The sign in an identity between Euler classes** is positive in the orientation in which the
circle turns every plane in the positive sense. -/
theorem positiveEulerClass_eq_abs_smul (hw : ∀ i, (B.weight i).im = 0) (h0 : ∀ i, B.weight i ≠ 0)
    (hw' : ∀ i, (B'.weight i).im = 0) (h0' : ∀ i, B'.weight i ≠ 0) {c : ℝ}
    (h : B.eulerClass hg = (c : ℂ) • B'.eulerClass hg) :
    B.positiveEulerClass hg = ((|c| : ℝ) : ℂ) • B'.positiveEulerClass hg := by
  obtain hs | hs := subsingleton_or_nontrivial (evenRing (∀ v, Moduli (g v) (n v)))
  · exact Subsingleton.elim _ _
  obtain ⟨r, hr, h1⟩ := exists_isNilpotent_positiveEulerClass_sub hg hw h0
  obtain ⟨r', hr', h1'⟩ := exists_isNilpotent_positiveEulerClass_sub hg hw' h0'
  set s : ℝ := (-1) ^ (B.negativeRank + B'.negativeRank) * c with hsc
  have h2 : B.positiveEulerClass hg = (s : ℂ) • B'.positiveEulerClass hg := by
    rw [positiveEulerClass, positiveEulerClass, h, smul_smul, smul_smul, hsc]
    congr 1
    push_cast
    rw [pow_add, mul_right_comm, mul_assoc ((-1 : ℂ) ^ _), ← pow_add, ← two_mul, pow_mul]
    simp
  have h3 : r = s * r' := by
    have h4 := (Commute.all _ _).isNilpotent_sub (h1'.smul (s : ℂ)) h1
    rw [h2, smul_sub, sub_sub_sub_cancel_left, Algebra.smul_def, ← map_mul, ← map_sub,
      IsNilpotent.map_iff (algebraMap ℂ _).injective, isNilpotent_iff_eq_zero] at h4
    exact_mod_cast sub_eq_zero.1 h4
  have h4 : 0 < s := pos_of_mul_pos_left (h3 ▸ hr) hr'.le
  rw [h2, ← abs_of_pos h4, hsc, abs_mul, abs_neg_one_pow, one_mul]

end FixedMaps.TorusBundle

end GromovWitten
