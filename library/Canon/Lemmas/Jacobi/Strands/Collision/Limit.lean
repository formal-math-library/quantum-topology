/-
The weight of a diagram on lines that move together.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Pattern

/-!
# The weight on lines that move together

For feet `p + s r` the integrand at each slope is eventually constant as `s` falls to zero.  Its
limit differs from the integrand of `p` only at collapsed configurations.  At parameters where the
lines are separated these give nothing: the exchange of the slopes at a vertex with two collapsed
edges changes their sign.

## Main definitions

* `Jacobi.Strands.slopeIntegrand`: the density, zero where not admissible.
* `Jacobi.Strands.limitIntegrand`: its limit.

## Main results

* `Jacobi.Strands.eventually_slopeIntegrand`
* `Jacobi.Strands.limitIntegrand_level`
* `Jacobi.Strands.integral_limitIntegrand`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Module
open scoped Topology

noncomputable section

namespace Jacobi.Strands

/-- The sign as a real number. -/
theorem coe_sign_eq (x : ℝ) : ((SignType.sign x : SignType) : ℝ) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h, Real.sign_of_neg]
  · simp
  · simp [h, Real.sign_of_pos]

variable {t s n : ℕ} (p r v : Feet n) (col : Fin s → Fin n) (root : Fin s)
  (D : Diagram (Fin t) (Fin s))

/-- The density, zero where the configuration is not admissible. -/
def slopeIntegrand : Coord t s → ℝ :=
  (admissibleSlopes p v col root D univ).indicator (weightDensity p v col root D)

/-- The difference of the heights of two legs. -/
def heightGap (l l' : Fin s) : Coord t s →ᵃ[ℝ] ℝ := height root l' - height root l

/-- The leading sign of a denominator when the feet move apart. -/
def leadDenSign (u : Coord t s) (h : HalfEdge (Fin t) (Fin s)) : SignType :=
  (system p v col root D).solveSign (feetRate r col root D) 0 ((system p v col root D).den h) 0 u

/-- The leading sign of the difference of two heights when the feet move apart. -/
def gapSign (u : Coord t s) (l l' : Fin s) : SignType :=
  (system p v col root D).solveSign (feetRate r col root D) 0 (heightGap root l l') 0 u

open Classical in
/-- The limit of the integrand when the feet move together. -/
def limitIntegrand (u : Coord t s) : ℝ :=
  if ((system p v col root D).matrix u).det ≠ 0 ∧ (∀ h, leadDenSign p r v col root D u h ≠ 0) ∧
      ∀ l l', col l = col l' → l < l' → gapSign p r v col root D u l l' = 1
  then Real.sign ((system p v col root D).matrix u).det *
    ((∏ h ∈ D.edgeTails, (leadDenSign p r v col root D u h : ℝ)) *
      ∏ h ∈ D.edgeTails, hemisphereDensity (u h) (u (D.pair h)))
  else 0

/-- **The integrand is eventually its limit.** -/
theorem eventually_slopeIntegrand (u : Coord t s) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, slopeIntegrand (p + c • r) v col root D u =
      limitIntegrand p r v col root D u := by
  classical
  set S := system p v col root D with hS
  set a := feetRate r col root D
  have hden : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ h, SignType.sign ((S.shift a 0 c).den h
      ((S.shift a 0 c).solve u)) = leadDenSign p r v col root D u h := by
    refine eventually_all.2 fun h => ?_
    filter_upwards [S.eventually_sign_shift a 0 (S.den h) 0 u] with c hc
    simpa [leadDenSign] using hc
  have hgap : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ q : Fin s × Fin s, SignType.sign
      (heightGap (t := t) root q.1 q.2 ((S.shift a 0 c).solve u)) =
        gapSign p r v col root D u q.1 q.2 := by
    refine eventually_all.2 fun q => ?_
    filter_upwards [S.eventually_sign_shift a 0 (heightGap root q.1 q.2) 0 u] with c hc
    simpa [gapSign] using hc
  filter_upwards [hden, hgap] with c h1 h2
  have hSc : system (p + c • r) v col root D = S.shift a 0 c := system_add_smul p r v col root D c
  have hdet : (S.shift a 0 c).matrix u = S.matrix u := S.matrix_shift a 0 c u
  have hiff : u ∈ admissibleSlopes (p + c • r) v col root D univ ↔
      (S.matrix u).det ≠ 0 ∧ (∀ h, leadDenSign p r v col root D u h ≠ 0) ∧
        ∀ l l', col l = col l' → l < l' → gapSign p r v col root D u l l' = 1 := by
    simp only [admissibleSlopes, admissible, mem_ofPred_eq, hSc, hdet, SlopeSystem.Regular,
      mem_univ, true_and, ← h1]
    refine and_congr_right fun _ => and_congr (forall_congr' fun h => sign_ne_zero.symm)
      (forall₂_congr fun l l' => imp_congr_right fun _ => imp_congr_right fun _ => ?_)
    rw [← h2 (l, l'), sign_eq_one_iff]
    simp [heightGap]
  rw [slopeIntegrand, indicator_apply, limitIntegrand]
  refine if_congr hiff ?_ rfl
  rw [weightDensity, hSc, hdet]
  exact congrArg _ (congrArg (· * _) (Finset.prod_congr rfl fun h _ => by rw [← h1, coe_sign_eq]))

/-- The integrand is bounded by the product of the hemisphere densities. -/
theorem abs_slopeIntegrand_le (u : Coord t s) :
    |slopeIntegrand p v col root D u| ≤
      ∏ h ∈ D.edgeTails, hemisphereDensity (u h) (u (D.pair h)) := by
  have hρ : 0 ≤ ∏ h ∈ D.edgeTails, hemisphereDensity (u h) (u (D.pair h)) :=
    Finset.prod_nonneg fun h _ => hemisphereDensity_nonneg _ _
  have hsign : ∀ x : ℝ, |Real.sign x| ≤ 1 := fun x => by
    rcases Real.sign_apply_eq x with h | h | h <;> simp [h]
  classical
  rw [slopeIntegrand, indicator_apply]
  split_ifs
  · rw [weightDensity, abs_mul, abs_mul, Finset.abs_prod, abs_of_nonneg hρ]
    exact (mul_le_of_le_one_left (mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) hρ)
      (hsign _)).trans (mul_le_of_le_one_left hρ
        (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun h _ => hsign _))
  · simpa using hρ

/-- The limit is bounded by the product of the hemisphere densities. -/
theorem abs_limitIntegrand_le (u : Coord t s) :
    |limitIntegrand p r v col root D u| ≤
      ∏ h ∈ D.edgeTails, hemisphereDensity (u h) (u (D.pair h)) := by
  obtain ⟨c, hc⟩ := (eventually_slopeIntegrand p r v col root D u).exists
  exact hc ▸ abs_slopeIntegrand_le (p + c • r) v col root D u

/-- The integrand is measurable. -/
theorem measurable_slopeIntegrand : Measurable (slopeIntegrand p v col root D) := by
  set S := system p v col root D
  have hm : Measurable Real.sign :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  refine Measurable.indicator ?_ ?_
  · refine (hm.comp S.continuous_det.measurable).mul ((Finset.measurable_prod _ fun h _ =>
      hm.comp ((SlopeSystem.continuous_affine (S.den h)).measurable.comp S.measurable_solve)).mul
      (Finset.measurable_prod _ fun h _ => ?_))
    exact (continuous_hemisphereDensity.comp ((continuous_apply (A := fun _ => ℝ) h).prodMk
      (continuous_apply (A := fun _ => ℝ) (D.pair h)))).measurable
  · exact S.isOpen_nonsingular.measurableSet.inter
      (S.measurable_solve (measurableSet_admissible p v col root D MeasurableSet.univ))

/-- The limit is measurable. -/
theorem measurable_limitIntegrand : Measurable (limitIntegrand p r v col root D) :=
  measurable_of_tendsto_metrizable'
    (𝓝[>] (0 : ℝ)) (fun c => measurable_slopeIntegrand (p + c • r) v col root D)
    (tendsto_pi_nhds.2 fun u => tendsto_const_nhds.congr'
      ((eventually_slopeIntegrand p r v col root D u).mono fun _ h => h.symm))

/-- The limit is integrable. -/
theorem integrable_limitIntegrand : Integrable (limitIntegrand p r v col root D) :=
  (integrable_prod_hemisphereDensity D.pair_pair
    (Invariance.isEdgeDirection_edgeTails D)).mono'
    (measurable_limitIntegrand p r v col root D).aestronglyMeasurable
    (ae_of_all _ fun u => abs_limitIntegrand_le p r v col root D u)

/-- The limit vanishes where the system is singular. -/
theorem det_ne_zero_of_limitIntegrand {u : Coord t s}
    (h : limitIntegrand p r v col root D u ≠ 0) :
    ((system p v col root D).matrix u).det ≠ 0 := fun hd =>
  h (if_neg fun hh => hh.1 hd)

/-- **A level of the parameter at separated lines carries nothing.** -/
theorem limitIntegrand_level {c : ℝ} (hc : Separated p v c) :
    ∀ᵐ u, (system p v col root D).solve u (Sum.inr root) = c →
      limitIntegrand p r v col root D u = 0 := by
  set S := system p v col root D
  have hnull : ∀ Z : Finset (HalfEdge (Fin t) (Fin s)),
      ∀ᵐ u, (S.matrix u).det ≠ 0 → pattern p v col root D u = Z →
        S.solve u (Sum.inr root) = c → False := by
    intro Z
    rcases eq_empty_or_nonempty
      {u | (S.matrix u).det ≠ 0 ∧ pattern p v col root D u = Z ∧
        S.solve u (Sum.inr root) = c} with he | ⟨u₁, h1, h2, h3⟩
    · exact ae_of_all _ fun u a b d => (he ▸ (⟨a, b, d⟩ : u ∈ {u | (S.matrix u).det ≠ 0 ∧
        pattern p v col root D u = Z ∧ S.solve u (Sum.inr root) = c}) : u ∈ (∅ : Set _)).elim
    obtain ⟨x, hx, hx1⟩ := exists_parameter_of_separated (D := D) h1 (h3.symm ▸ hc)
    rw [ae_iff]
    refine measure_mono_null (fun u hu => ?_)
      (volume_pattern p v col root D Z (coordinate (Sum.inr root)) c
        ⟨x, h2 ▸ hx, by simp [coordinate, hx1]⟩)
    simp only [mem_ofPred_eq, Classical.not_imp, not_false_eq_true, and_true] at hu
    exact ⟨hu.1, hu.2.1, by simpa [coordinate] using hu.2.2⟩
  filter_upwards [ae_all_iff.2 hnull] with u hu hx
  by_contra hne
  exact hu _ (det_ne_zero_of_limitIntegrand p r v col root D hne) rfl hx

end Jacobi.Strands

end
