import Canon.Lemmas.FloerTheory.TorsionNonvanishing.EulerArcs
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.TurnLogs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FixedValues

/-!
# Euler measures on the windings

The Euler measure of a function whose jumps are short arcs is the sum of its values at the zeros
of a field, weighted by their indices, and of the turns of the arcs against the field.  For a field
vertical on the dual bands all of these are bounded independently of the number of turns and of the
small translate.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_eulerMeasure_bound`:
  the bound. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand bandDeriv)

open FloerAnalysis.TransverseField (IsContinuousField component)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- The angle of a line has absolute value at most `π`. -/
theorem abs_lineAngle_le (a b : ℂ) : |lineAngle a b| ≤ π := by
  unfold lineAngle
  split_ifs <;> exact Complex.abs_arg_le_pi _

/-- The turns of the lower circles against a field without zeros on them grow at most linearly. -/
theorem exists_lowerTurnLog {Y : X → ℂ} (hY : IsContinuousField Y)
    (hY0 : ∀ p ∈ circleSet F.lower, Y p ≠ 0) :
    ∃ (l : Fin d → ℝ → ℂ) (K : ℝ), (∀ j, Continuous (l j)) ∧
      (∀ j θ, Complex.exp (l j θ) =
        velocity (F.lower j) (Circle.exp θ) / Y (F.lower j (Circle.exp θ))) ∧
      ∀ j s t, |(l j t).im - (l j s).im| ≤ K * (|t - s| + 1) := by
  have hc := F.isCurveFamily_lower
  have hne : ∀ j θ, velocity (F.lower j) (Circle.exp θ) / Y (F.lower j (Circle.exp θ)) ≠ 0 :=
    fun j θ => div_ne_zero (hc.velocity_ne_zero j _) (hY0 _ (mem_iUnion.2 ⟨j, _, rfl⟩))
  have hcont : ∀ j, Continuous fun θ : ℝ =>
      velocity (F.lower j) (Circle.exp θ) / Y (F.lower j (Circle.exp θ)) := fun j =>
    SpinPairing.continuous_velocity_div (hc.contMDiff j) (O := {p | Y p ≠ 0})
      (fun φ hφ => (hY φ hφ).mono inter_subset_left) (fun _ h => h)
      fun θ => hY0 _ (mem_iUnion.2 ⟨j, _, rfl⟩)
  choose l K hl hle hK using fun j => exists_log_growth (hcont j) (hne j)
    fun θ => by simp
  refine ⟨l, ∑ j, |K j|, hl, hle, fun j s t => (hK j s t).trans ?_⟩
  have := (le_abs_self (K j)).trans (Finset.single_le_sum (f := fun j => |K j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **The Euler measures of functions with short arcs on the windings are bounded** independently
of the number of turns and of the small translate. -/
theorem exists_eulerMeasure_bound (L : ℝ) :
    ∃ C : ℚ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ A g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
      (∀ j, F.family A n h j (Circle.exp (sb j)) ∈ circleSet F.lower) →
      (∀ j, F.family A n h j (Circle.exp (tb j)) ∈ circleSet F.lower) →
      |eulerMeasure (range ∘ F.lower) (range ∘ F.family A n h) g| ≤ C := by
  classical
  have := F.isOfType.compactSpace
  obtain ⟨Y, Z₀, j, w, hw, -, hY, hY₀, hj, hYd, hZ₀⟩ := F.exists_windingField
  set Z := Z₀.filter fun q => Y q = 0
  have hY0 : ∀ p ∉ Z, Y p ≠ 0 := fun p hp e =>
    hp (Finset.mem_filter.2 ⟨by_contra fun h => hY₀ p h e, e⟩)
  have hlow : ∀ q ∈ Z, q ∉ circleSet F.lower ∧
      (∀ i (p : ℝ × ℝ), |p.2| ≤ 39 / 40 → F.dual i p ≠ q) ∧
        ∀ l (p : ℝ × ℝ), |p.2| ≤ w → F.band l p ≠ q := fun q hq =>
    hZ₀ q (Finset.mem_of_mem_filter q hq)
  have hYb : ∀ l (p : ℝ × ℝ), |p.2| ≤ w → Y (F.band l p) ≠ 0 := fun l p hp =>
    hY0 _ fun h => (hlow _ h).2.2 l p hp rfl
  obtain ⟨Kb, hKb⟩ := F.exists_turnLog hY hYd hw hYb
  obtain ⟨La, Ka, hLac, hLae, hLaK⟩ := F.exists_lowerTurnLog hY
    fun p hp => hY0 p fun h => (hlow p h).1 hp
  have hval : ∀ s : Finset (Fin k) × Z, ∃ C : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ n h, IsFlatTranslate δ h → F.IsWinding n h → ∀ g sa ta sb tb,
        F.IsArcFunction (F.family s.1 n h) g sa ta sb tb L → |g s.2| ≤ C := by
    rintro ⟨A, q, hq⟩
    obtain ⟨hql, hqd, -⟩ := hlow q hq
    refine F.exists_value_bound A hql (fun i _ p hp => hqd i p (hp.trans (by norm_num))) ?_ L
    intro hmem
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hmem
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [F.family_exp A 0 (fun _ => rfl)] at hu
    refine F.field_windBand_ne_zero hYd hYb A l (p := (θ, 0)) ?_
      (hu ▸ (Finset.mem_filter.1 hq).2)
    rw [abs_zero]
    exact le_min hw.le (by norm_num)
  choose V hV using hval
  set M : ℝ := 2 * π * (∑ s : Finset (Fin k) × Z, |(j s.2 : ℝ)| * |(V s : ℝ)|) +
    (d : ℝ) * (|Ka| * (|L| + 1)) + (d : ℝ) * (|Kb| * (|L| + 1) + 2 * π)
  obtain ⟨C, hC⟩ := exists_rat_gt (M / (2 * π))
  refine ⟨C, ?_⟩
  filter_upwards [hKb, eventually_all.2 hV] with δ hlog hvb n h hf hW A g sa ta sb tb hg hs ht
  have hh := hW.isSmallTranslate
  have hb := hh.isCurveFamily A
  choose Lb hLbc hLbe hLbK using hlog n h hf hW A
  choose ia ua hua using fun l => mem_iUnion.1 (hs l)
  choose ib ub hub using fun l => mem_iUnion.1 (ht l)
  have hoff : ↑Z ⊆ offCurves (range ∘ F.lower) (range ∘ F.family A n h) := by
    rintro q hq (hm | hm)
    · exact (hlow q hq).1 hm
    · obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have he := hLbe l θ
      rw [show Y (F.family A n h l (Circle.exp θ)) = 0 from hu ▸ (Finset.mem_filter.1 hq).2,
        div_zero] at he
      exact Complex.exp_ne_zero _ he
  have hreg : ∀ R ∈ regions (range ∘ F.lower) (range ∘ F.family A n h), ∀ p ∈ R,
      g p = regionValue g R := by
    rintro _ ⟨p, hp, rfl⟩ q hq
    have hne : (connectedComponentIn
        (offCurves (range ∘ F.lower) (range ∘ F.family A n h)) p).Nonempty := ⟨q, hq⟩
    rw [regionValue, dif_pos hne]
    exact (hg.eq_of_mem_component p hp q hq).trans
      (hg.eq_of_mem_component p hp _ hne.some_mem).symm
  have key := eulerMeasure_eq_sum_of_field_arcs F.isCurveFamily_lower hb
    (hh.crosses_lower_family A)
    (fun i => (F.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp)
    (fun i => (F.isSmoothEmbedding_family A n (hh.contDiff i) (hh.periodic i)
      (hh.abs_lt i)).contMDiff.comp contMDiff_circleExp)
    hreg hoff (fun φ hφ => (hY φ hφ).mono sdiff_subset) hY0
    (fun q hq => hj q (Finset.mem_of_mem_filter q hq)) hLac hLbc hLae hLbe
    (fun i θ hθ => hg.hasJump_lower i θ fun hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm; exact hθ l hl)
    (fun i θ hθ => hg.hasJump_upper i θ fun hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm; exact hθ l hl)
    hua hub
  have hL : ∀ {a b K : ℝ}, |b - a| ≤ L → K * (|b - a| + 1) ≤ |K| * (|L| + 1) := fun {a b K} hab =>
    mul_le_mul (le_abs_self K) (by linarith [le_abs_self L]) (by positivity) (abs_nonneg K)
  have hbound : |2 * π * (eulerMeasure (range ∘ F.lower) (range ∘ F.family A n h) g : ℝ)| ≤ M := by
    rw [key]
    refine (abs_add_three _ _ _).trans (add_le_add_three ?_ ?_ ?_)
    · rw [abs_mul, abs_of_pos Real.two_pi_pos]
      refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_coe_sort]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (Finset.univ.map
          ⟨fun q : Z => (A, q), fun _ _ e => (Prod.ext_iff.1 e).2⟩)) fun _ _ _ => by positivity)
      rw [Finset.sum_map]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h := hvb (A, q) n h hf hW g sa ta sb tb hg
      exact_mod_cast h.trans (le_abs_self _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ =>
        (hLaK i (sa i) (ta i)).trans (hL (hg.abs_lower_le i))).trans ?_
      simp
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans (add_le_add
        ((hLbK i (sb i) (tb i)).trans (hL (hg.abs_upper_le i)))
        ((abs_sub _ _).trans ((add_le_add (abs_lineAngle_le _ _) (abs_lineAngle_le _ _)).trans
          (two_mul π).ge)))).trans ?_
      refine le_of_eq ?_
      simp
      ring
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at hbound
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs]
  refine le_trans ?_ hC.le
  rw [le_div_iff₀ Real.two_pi_pos]
  linarith

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
