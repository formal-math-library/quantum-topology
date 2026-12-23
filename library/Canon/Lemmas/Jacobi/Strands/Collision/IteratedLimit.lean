/-
Limits of iterated integrals with a parameter.
-/
import Canon.Lemmas.Jacobi.Strands.Iterated

/-!
# Limits of iterated integrals

Densities and parameters depend on a variable.  At each point the density is eventually a limit
density, whose integral against functions of the parameter supported inside the limit interval is
that of a family with negligible levels.  Then the iterated integrals tend to those of this family,
if the limit parameters at the ends of the interval are eventually outside.

## Main results

* `Jacobi.Strands.tendsto_iterated`
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Jacobi.Strands

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasureSpace (X i)]

/-- **Limits of iterated integrals.** -/
theorem tendsto_iterated {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {g π : α → ∀ i, X i → ℝ} {G g₀ π₀ : ∀ i, X i → ℝ} {bound : ∀ i, X i → ℝ} {A B : α → ℝ}
    {a b : ℝ} (hab : a < b) (hfam : ∀ c, IsDensityFamily (g c) (π c))
    (h₀ : IsDensityFamily g₀ π₀)
    (hπ : ∀ i x, Tendsto (fun c => π c i x) l (𝓝 (π₀ i x)))
    (hg : ∀ i x, ∀ᶠ c in l, g c i x = G i x)
    (hbound : ∀ i, Integrable (bound i)) (hle : ∀ c i x, |g c i x| ≤ bound i x)
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hlevel : ∀ i, ∀ c ∈ Ioo a b, ∀ᵐ x, π₀ i x = c → G i x = 0)
    (hleft : ∀ i, ∀ᵐ x, π₀ i x = a → G i x ≠ 0 → ∀ᶠ c in l, π c i x ≤ A c)
    (hright : ∀ i, ∀ᵐ x, π₀ i x = b → G i x ≠ 0 → ∀ᶠ c in l, B c ≤ π c i x)
    (heq : ∀ i (ψ : ℝ → ℝ) (C : ℝ), Measurable ψ → (∀ c, |ψ c| ≤ C) →
      (∀ c, ψ c ≠ 0 → c ∈ Ioo a b) →
        ∫ x, G i x * ψ (π₀ i x) = ∫ x, g₀ i x * ψ (π₀ i x))
    (L : List ι) : Tendsto (fun c => iterated (g c) (π c) L (A c) (B c)) l
      (𝓝 (iterated g₀ π₀ L a b)) := by
  suffices key : ∀ (x : α → ℝ) (x₀ : ℝ), Tendsto x l (𝓝 x₀) →
      (x₀ ∈ Ioo a b ∨ (x = A ∧ x₀ = a)) →
        Tendsto (fun c => iterated (g c) (π c) L (x c) (B c)) l
          (𝓝 (iterated g₀ π₀ L x₀ b)) from key A a hA (Or.inr ⟨rfl, rfl⟩)
  induction L with
  | nil =>
    intro x x₀ _ _
    simpa [iterated] using tendsto_const_nhds
  | cons i L ih =>
    intro x x₀ hx hcase
    have hx₀ : a ≤ x₀ := by rcases hcase with h | h; exacts [h.1.le, h.2.ge]
    have hxb : x₀ < b := by rcases hcase with h | h; exacts [h.2, h.2.symm ▸ hab]
    set M := (L.map fun j => ∫ y, bound j y).prod
    have hM : ∀ c u w, |iterated (g c) (π c) L u w| ≤ M := fun c u w => by
      refine (abs_iterated_le (hfam c) L u w).trans ?_
      refine List.prod_map_le_prod_map₀ _ _ (fun j _ => integral_nonneg fun y => abs_nonneg _)
        fun j _ => ?_
      exact integral_mono ((hfam c).integrable j).abs (hbound j) fun y => hle c j y
    set ψ : ℝ → ℝ := (Ioo x₀ b).indicator fun t => iterated g₀ π₀ L t b with hψ
    have hψm : Measurable ψ :=
      (((continuous_iterated h₀ L).comp
        (continuous_id.prodMk continuous_const)).measurable).indicator measurableSet_Ioo
    have hψb : ∀ t, |ψ t| ≤ (L.map fun j => ∫ y, |g₀ j y|).prod := fun t => by
      rw [hψ, ← Real.norm_eq_abs]
      exact (norm_indicator_le_norm_self _ t).trans (abs_iterated_le h₀ L t b)
    have hψs : ∀ t, ψ t ≠ 0 → t ∈ Ioo a b := fun t ht =>
      Ioo_subset_Ioo_left hx₀ (mem_of_indicator_ne_zero ht)
    have e₀ : iterated g₀ π₀ (i :: L) x₀ b = ∫ y, G i y * ψ (π₀ i y) := by
      rw [iterated_cons_eq_indicator h₀, heq i ψ _ hψm hψb hψs]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      by_cases hy : π₀ i y ∈ Ioo x₀ b
      · rw [indicator_of_mem (show y ∈ {z | π₀ i z ∈ Ioo x₀ b} from hy), hψ, indicator_of_mem hy]
      · rw [indicator_of_notMem (show y ∉ {z | π₀ i z ∈ Ioo x₀ b} from hy), hψ,
          indicator_of_notMem hy, mul_zero]
    rw [e₀]
    simp only [iterated_cons_eq_indicator (hfam _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => bound i y * M) ?_ ?_
      ((hbound i).mul_const _) ?_
    · refine Eventually.of_forall fun c => AEStronglyMeasurable.indicator
        (((hfam c).integrable i).1.mul ?_) ((hfam c).measurable i measurableSet_Ioo)
      exact (((continuous_iterated (hfam c) L).comp
        (continuous_id.prodMk continuous_const)).measurable.comp
          ((hfam c).measurable i)).aestronglyMeasurable
    · refine Eventually.of_forall fun c => ae_of_all _ fun y => ?_
      refine (norm_indicator_le_norm_self _ y).trans ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hle c i y) (hM c _ _) (abs_nonneg _) ((abs_nonneg _).trans (hle c i y))
    · have hx₀lev : ∀ᵐ y, π₀ i y = x₀ → G i y ≠ 0 →
          ∀ᶠ c in l, π c i y ∉ Ioo (x c) (B c) := by
        rcases hcase with h | ⟨rfl, rfl⟩
        · filter_upwards [hlevel i x₀ h] with y hy e hne
          exact absurd (hy e) hne
        · filter_upwards [hleft i] with y hy e hne
          filter_upwards [hy e hne] with c hc hmem
          exact hc.not_gt hmem.1
      filter_upwards [hx₀lev, hright i] with y h1 h2
      by_cases hG : G i y = 0
      · rw [hG, zero_mul]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hg i y] with c hc
        simp [indicator_apply, hc, hG]
      have hnone : π₀ i y ∉ Ioo x₀ b → (∀ᶠ c in l, π c i y ∉ Ioo (x c) (B c)) →
          Tendsto (fun c => {z | π c i z ∈ Ioo (x c) (B c)}.indicator
            (fun z => g c i z * iterated (g c) (π c) L (π c i z) (B c)) y) l
            (𝓝 (G i y * ψ (π₀ i y))) := by
        intro hn he
        rw [hψ, indicator_of_notMem hn, mul_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [he] with c hc
        rw [indicator_of_notMem (show y ∉ {z | π c i z ∈ Ioo (x c) (B c)} from hc)]
      rcases lt_trichotomy (π₀ i y) x₀ with hlt | heq' | hgt
      · refine hnone (fun hm => hlt.not_gt hm.1) ?_
        filter_upwards [(hπ i y).eventually_lt hx hlt] with c hc hmem
        exact hc.not_gt hmem.1
      · exact hnone (fun hm => hm.1.ne' heq') (h1 heq' hG)
      rcases lt_trichotomy (π₀ i y) b with hlt | heq' | hgt'
      · rw [hψ, indicator_of_mem (show π₀ i y ∈ Ioo x₀ b from ⟨hgt, hlt⟩)]
        refine (tendsto_const_nhds.mul (ih (fun c => π c i y) (π₀ i y) (hπ i y)
          (Or.inl ⟨lt_of_le_of_lt hx₀ hgt, hlt⟩))).congr' ?_
        filter_upwards [hg i y, hx.eventually_lt (hπ i y) hgt, (hπ i y).eventually_lt hB hlt] with
          c hc h3 h4
        rw [indicator_of_mem (show y ∈ {z | π c i z ∈ Ioo (x c) (B c)} from ⟨h3, h4⟩), hc]
      · refine hnone (fun hm => hm.2.ne heq') ?_
        filter_upwards [h2 heq' hG] with c hc hmem
        exact hc.not_gt hmem.2
      · refine hnone (fun hm => hgt'.not_gt hm.2) ?_
        filter_upwards [hB.eventually_lt (hπ i y) hgt'] with c hc hmem
        exact hc.not_gt hmem.2

end Jacobi.Strands

end
