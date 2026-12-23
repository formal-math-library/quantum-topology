/-
The Euler classes of the polar bundle and of the target of the branch map.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.Data
import Canon.Lemmas.GromovWitten.BranchMap.PolarBundle
import Canon.Lemmas.GromovWitten.CurveBundle.EulerLaws
import Canon.Lemmas.GromovWitten.ELSV.EulerQuotient
import Canon.Lemmas.GromovWitten.Hodge.ChernClass
import Canon.Lemmas.GromovWitten.Tangent.Euler

/-!
# The Euler classes for the branch map

The Euler class of the polar bundle is given by the cotangent line classes, that of the target of
the branch map by the Chern classes of the Hodge bundle.

## Main results

* `GromovWitten.euler_polarBundle`, `GromovWitten.euler_branchTarget`.
-/

open StableMappingClass.Moduli Polynomial Finset
open FurtherTheory.DeligneMumford (data psiClass_data)

noncomputable section

namespace GromovWitten

section data

variable (M : ModuliIntersectionData.{1}) (lam : ∀ g n, ℕ → evenRing (M.space g n))

/-- The Euler class of the target of the branch map, as a class. -/
theorem coe_branchEuler (g n r : ℕ) (m : ℂ) :
    (branchEuler M lam g n r m : ComplexCohomology (M.space g n)) =
      (∑ j ∈ range (g + 1), ((-1) ^ j * m ^ (g - j)) •
        (lam g n j : ComplexCohomology (M.space g n))) *
          algebraMap ℂ _ (∏ k ∈ Ico 2 (r + 1), (k : ℂ) * m) := by
  rw [branchEuler, ← map_prod, coe_mul_evenRing, coe_algebraMap_evenRing, coe_sum_evenRing]
  refine congrArg (· * _) (sum_congr rfl fun j _ => ?_)
  rw [coe_mul_evenRing, coe_algebraMap_evenRing, Algebra.smul_def]

/-- The Euler class of the polar parts at one marked point, as a class. -/
theorem coe_polarFactor {g n : ℕ} (i : Fin n) (c : ℂ) (s : Finset ℕ) (f : ℕ → ℂ) :
    (((algebraMap ℂ _ c - evenPsi M i) * ∏ j ∈ s, algebraMap ℂ _ (f j) :
        evenRing (M.space g n)) : ComplexCohomology (M.space g n)) =
      (algebraMap ℂ _ c - M.psiClass i) * algebraMap ℂ _ (∏ j ∈ s, f j) := by
  rw [← map_prod, coe_mul_evenRing, coe_sub_evenRing, coe_algebraMap_evenRing,
    coe_algebraMap_evenRing]
  rfl

end data

open StableNodalCurve (Moduli)
open CurveBundle

variable {g n : ℕ} (hg : 2 < 2 * g + n)

/-- **The Euler class of the target of the branch map.** -/
theorem euler_branchTarget {m : ℕ} (hm : 0 < m) (r : ℕ) (hw) :
    (((hodgeBundle g n).dual.power m).sum (trivial g n fun l : Fin r => m * (l.1 + 2))).euler hw
      hg = (branchEuler data hodgeClass g n (r + 1) m).1 := by
  refine Eq.trans ?_ (coe_branchEuler data hodgeClass g n (r + 1) m).symm
  refine (euler_sum _ _ hg (fun i => hw (.inl i)) (fun i => hw (.inr i)) hw).trans ?_
  refine congrArg₂ (· * ·) ((euler_power _ hg (fun _ => one_pos) hm _).trans ?_)
    ((euler_trivial hg _).trans (congrArg _ ?_))
  · rw [Fintype.card_fin, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ g := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show g + 1 - 1 - j = g - j by omega]
    refine (congrArg (_ • ·) (coeff_eulerPolynomial_dual _ hg _ _)).trans ?_
    rw [← coe_hodgeClass hg hj, Fintype.card_fin, smul_smul]
    refine congrArg (· • _) ?_
    rw [mul_comm, show g + (g - j) = j + 2 * (g - j) by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  · rw [prod_Ico_eq_prod_range, show r + 1 + 1 - 2 = r by omega, ← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun l _ => ?_
    rw [Sum.elim_inr]
    push_cast
    ring

/-- **The Euler class of the polar bundle.** -/
theorem euler_polarBundle (w : Fin n → ℕ+) {k : Fin n → ℕ} {m : ℕ} (hk : ∀ i, k i * w i = m) (hw) :
    (polarBundle g (fun i => w i) k).euler hw hg = (polarEuler data g w m).1 := by
  refine euler_pi hg _ hw (a := fun i => (algebraMap ℂ _ (m / (w i : ℕ)) - evenPsi data i) *
    ∏ j ∈ Ico 1 (w i : ℕ), algebraMap ℂ _ (m * j / (w i : ℕ))) fun i => ?_
  have hw' : ((w i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (w i).ne_zero
  have hki : (k i : ℂ) = m / (w i : ℕ) := by
    rw [eq_div_iff hw']
    exact_mod_cast hk i
  refine Eq.trans ?_ (coe_polarFactor data i (m / (w i : ℕ)) (Ico 1 (w i : ℕ)) fun j =>
    m * j / (w i : ℕ)).symm
  refine (euler_sum _ _ hg (fun j => hw ⟨i, .inl j⟩) (fun j => hw ⟨i, .inr j⟩) _).trans ?_
  refine congrArg₂ (· * ·) ((euler_power _ hg (fun _ => one_pos) ?_ _).trans ?_)
    ((euler_trivial hg _).trans (congrArg _ ?_))
  · simpa using hw ⟨i, .inl ()⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
    rw [Fintype.card_unit, sum_range_succ, sum_range_one, eulerPolynomial_tangentBundle, hki]
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, coeff_X_one, coeff_C_succ, pow_zero, pow_one,
      one_smul, sub_zero, zero_sub]
    exact (neg_add_eq_sub _ _).trans (congrArg₂ (· - ·) (Algebra.algebraMap_eq_smul_one _).symm
      (psiClass_data i).symm)
  · rw [prod_Ico_eq_prod_range, ← prod_range_reflect, ← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun l _ => ?_
    rw [mul_div_right_comm, ← hki, ← Nat.cast_mul]
    exact congrArg (fun x : ℕ => ((k i * x : ℕ) : ℂ))
      (show (w i : ℕ) - (l.1 + 1) = 1 + ((w i : ℕ) - 1 - 1 - l.1) by omega)

end GromovWitten
