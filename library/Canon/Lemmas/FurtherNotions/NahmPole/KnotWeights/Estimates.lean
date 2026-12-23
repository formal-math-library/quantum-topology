/-
The estimates of the system of a model at all weights next to `(1/2, 1/2)`.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Critical
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Duality
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Perturbation
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Symmetry
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Gap

/-!
# The estimates at all weights without roots

If `μ - 3/2` lies in an interval round `-1` without roots and `ν` in `(-1/2, 3/2)`, the system and
its adjoint have the bounds at `(μ, ν)` and at `(1 - μ, 1 - ν)`.

## Main results

* `KapustinWitten.KnotEstimate.System.hasBound_of_not_hasRoot`: the bound.
* `KapustinWitten.KnotEstimate.System.exists_estimates_of_not_hasRoot`: the two estimates.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The bounds without roots.** -/
theorem hasBound_of_not_hasRoot [FiniteDimensional ℝ F] (S : System F) {a b μ ν : ℝ}
    (hab : -1 ∈ Ioo a b) (hμ : μ - 3 / 2 ∈ Ioo a b) (hν : ν ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (hroot : ∀ d ∈ Ioo a b, ¬S.HasRoot d) : S.HasBound μ ν := by
  obtain ⟨h1, h2⟩ := hab
  obtain ⟨h3, h4⟩ := hμ
  have hm : ∀ d ∈ Icc (-1 - |μ - 1 / 2|) (-1 + |μ - 1 / 2|), ¬S.HasRoot d := by
    rintro d ⟨hd1, hd2⟩ hd
    have hd' := hd.symm
    rcases abs_cases (μ - 1 / 2) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hd1 hd2 <;>
      rcases le_total d (-1) with hle | hle
    · exact hroot _ ⟨by linarith, by linarith⟩ hd'
    · exact hroot _ ⟨by linarith, by linarith⟩ hd
    · exact hroot _ ⟨by linarith, by linarith⟩ hd
    · exact hroot _ ⟨by linarith, by linarith⟩ hd'
  obtain ⟨γ, hγ, hgap⟩ := S.exists_gap_of_not_hasRoot (abs_nonneg _) hm
  obtain ⟨γ', hγ', hgap'⟩ := S.adjointSystem.exists_gap_of_not_hasRoot (abs_nonneg _)
    fun d hd hd' => hm d hd (hasRoot_of_adjointSystem hd')
  have h := S.hasBound_one_of_gap hgap hγ
  have h' := S.adjointSystem.hasBound_one_of_gap (μ := 1 - μ) hgap' (by
    rwa [show 1 - μ - 1 / 2 = -(μ - 1 / 2) by ring, abs_neg])
  have h1 : (1 : ℝ) ≤ max 1 (1 - ν) := le_max_left _ _
  have h2 : max 1 (1 - ν) < 3 / 2 := max_lt (by norm_num) (by linarith [hν.1])
  have key := (h'.mono (by norm_num) h1 h2).adjoint h1 h2 (by
    rwa [adjointSystem_adjointSystem, sub_sub_cancel])
  rw [adjointSystem_adjointSystem, sub_sub_cancel] at key
  exact key.mono (by linarith) (by linarith [le_max_right 1 (1 - ν)]) hν.2

/-- **The estimates of a system and of its formal adjoint.** -/
theorem exists_estimates_of_not_hasRoot [FiniteDimensional ℝ F] (S : System F) {a b μ ν : ℝ}
    (hab : -1 ∈ Ioo a b) (hμ : μ - 3 / 2 ∈ Ioo a b) (hν : ν ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (hroot : ∀ d ∈ Ioo a b, ¬S.HasRoot d) :
    ∃ η > (0 : ℝ), ∃ C : ℝ,
      (∀ u f : Coord → F, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ {z | 0 < z 3} →
        Continuous f → (∀ z, ‖f z - S.op u z‖ ≤ η * (‖fderiv ℝ u z‖ + ‖u z‖ / z 3)) →
        (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (-ν) * ‖u z‖) ^ 2) +
            (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖fderiv ℝ u z‖) ^ 2) ≤
          C * ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖f z‖) ^ 2) ∧
      (∀ v g : Coord → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ {z | 0 < z 3} →
        Continuous g → (∀ z, ‖g z - S.opAdj v z‖ ≤ η * (‖fderiv ℝ v z‖ + ‖v z‖ / z 3)) →
        (∫ z, (axisDist z ^ (μ - ν) * z 3 ^ (ν - 1) * ‖v z‖) ^ 2) +
            (∫ z, (axisDist z ^ (μ - ν) * z 3 ^ ν * ‖fderiv ℝ v z‖) ^ 2) ≤
          C * ∫ z, (axisDist z ^ (μ - ν) * z 3 ^ ν * ‖g z‖) ^ 2) := by
  obtain ⟨η, hη, C, h⟩ := (S.hasBound_of_not_hasRoot hab hμ hν hroot).exists_estimate
  obtain ⟨η', hη', C', h'⟩ := (S.adjointSystem.hasBound_of_not_hasRoot (μ := 1 - μ) (ν := 1 - ν)
    (a := -2 - b) (b := -2 - a) ⟨by linarith [hab.2], by linarith [hab.1]⟩
    ⟨by linarith [hμ.2], by linarith [hμ.1]⟩ ⟨by linarith [hν.2], by linarith [hν.1]⟩
    fun d hd hd' => hroot _ ⟨by linarith [hd.2], by linarith [hd.1]⟩
      (hasRoot_of_adjointSystem hd').symm).exists_estimate
  have hle : ∀ {u : Coord → F} {a b : ℝ}, a ≤ b → tsupport u ⊆ {z | 0 < z 3} → ∀ z,
      a * (‖fderiv ℝ u z‖ + ‖u z‖ / z 3) ≤ b * (‖fderiv ℝ u z‖ + ‖u z‖ / z 3) := by
    intro u a b hab hu z
    refine mul_le_mul_of_nonneg_right hab (add_nonneg (norm_nonneg _) ?_)
    by_cases hz : z ∈ tsupport u
    · exact div_nonneg (norm_nonneg _) (hu hz).le
    · simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨min η η', lt_min hη hη', max C C', fun u f hu huc hus hf hfu => ?_,
    fun v g hv hvc hvs hg hgv => ?_⟩
  · exact (h u f hu huc hus hf fun z => (hfu z).trans (hle (min_le_left _ _) hus z)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun z => sq_nonneg _))
  · have key := h' v (-g) hv hvc hvs hg.neg fun z => by
      rw [Pi.neg_apply, show S.adjointSystem.op v z = -S.opAdj v z by rw [opAdj_eq_neg, neg_neg],
        ← neg_sub', norm_neg]
      exact (hgv z).trans (hle (min_le_right _ _) hvs z)
    simp only [show 1 - ν - (1 - μ) = μ - ν by ring, neg_sub, sub_sub_cancel, Pi.neg_apply,
      norm_neg] at key
    exact key.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun z => sq_nonneg _))

end KapustinWitten.KnotEstimate.System

end
