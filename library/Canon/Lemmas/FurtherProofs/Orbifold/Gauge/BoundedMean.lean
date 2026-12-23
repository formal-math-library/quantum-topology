/-
Means over the fibres of the manifold over an orbifold, with bounds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series

/-!
# Sections which are near to given ones

Sections on parts of the manifold over an orbifold have means over the fibres, which a partition of
unity glues to a section on the orbifold.  It is near to each vector which is near to the values of
the given sections.  Its size and its derivatives are bounded in terms of those of the given
sections: the bound is the same for all bundles.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_isSmooth_near`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] {n : ℕ}

/-- **Means over the fibres**, multiplied with a function. -/
private theorem exists_mean (T : MetricFrame I X n) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Set (Cover I X)} {a : Finset (Move I X)}
    (hW : IsUniformized W a) {θ : X → ℝ} (hθ : IsSmoothFunction I θ) (hc : HasCompactSupport θ)
    (hθW : tsupport θ ⊆ proj '' W) (C : ℝ) : ∃ B, ∀ (F : MetricBundle T V) (s : Cover I X → V),
      (∀ u ∈ W, F.cover.IsSmoothAt s u ∧ ‖s u‖ ≤ C ∧ ∀ i, ‖F.cover.deriv i s u‖ ≤ C) →
        ∃ f, F.IsSmooth f ∧ ∀ u ∈ (regular : Set (Cover I X)), ‖f (proj u)‖ ≤ B ∧
          (∀ i, ‖F.deriv i f (proj u)‖ ≤ B) ∧ ∀ v r,
            (∀ w ∈ W, (proj w : X) = proj u → ‖s w - v‖ ≤ r) →
              ‖f (proj u) - θ (proj u) • v‖ ≤ |θ (proj u)| * r := by
  set χ : Cover I X → ℝ := W.indicator (θ ∘ proj) with hχ
  have hχc : HasCompactSupport χ := hW.hasCompactSupport_indicator_comp_proj hc hθW
  have hχW : tsupport χ ⊆ W :=
    (hW.tsupport_indicator_comp_proj_subset hc hθW).trans inter_subset_left
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ := InstantonKnot.MetricBundle.isSmooth_trivial.1
    (((MetricBundle.isSmooth_trivial (T := T)).2 hθ).indicator_comp_proj hc hW hθW)
  -- the bounds of the function
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ u, |χ u| ≤ D ∧
      ∀ i, |Manifold.frameDeriv T.cover.frame i χ u| ≤ D := by
    set F := InstantonKnot.MetricBundle.trivial T.cover ℝ
    have hF : F.IsSmooth χ := InstantonKnot.MetricBundle.isSmooth_trivial.2 hχs
    obtain ⟨D₁, h₁⟩ := hχc.isCompact.exists_bound_of_continuousOn hχs.continuous.continuousOn
    obtain ⟨D₂, h₂⟩ := hχc.isCompact.exists_bound_of_continuousOn
      (f := fun u => ‖F.gradient χ u‖) (continuous_iff_continuousAt.2 fun u =>
        (hF.isSmoothAt u).gradient.continuousAt_norm).continuousOn
    refine ⟨max 0 (max D₁ D₂), fun u => ?_⟩
    by_cases hu : u ∈ tsupport χ
    · refine ⟨(h₁ u hu).trans ((le_max_left _ _).trans (le_max_right _ _)), fun i => ?_⟩
      have h3 := (PiLp.norm_apply_le (F.gradient χ u) i).trans ((le_abs_self _).trans (h₂ u hu))
      rw [InstantonKnot.MetricBundle.gradient_apply,
        InstantonKnot.MetricBundle.deriv_trivial] at h3
      exact h3.trans ((le_max_right _ _).trans (le_max_right _ _))
    · refine ⟨by simp [image_eq_zero_of_notMem_tsupport hu], fun i => ?_⟩
      rw [← InstantonKnot.MetricBundle.deriv_trivial,
        InstantonKnot.MetricBundle.deriv_eq_zero_of_notMem_tsupport i hu]
      simp
  have hD0 (u : Cover I X) : 0 ≤ D := (abs_nonneg _).trans (hD u).1
  refine ⟨2 * D * |C|, fun F s hs => ?_⟩
  have h1 : tsupport (fun u => χ u • s u) ⊆ tsupport χ := tsupport_smul_subset_left χ s
  have h2 : F.cover.IsSmooth fun u => χ u • s u :=
    InstantonKnot.MetricBundle.isSmooth_iff.2 fun u => by
      by_cases hu : u ∈ W
      · exact (hs u hu).1.smul (hχs u)
      · exact (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt u).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 fun h => hu (hχW (h1 h)))
  obtain ⟨g, hg, hgs, hgW⟩ := F.exists_push hW h2 hχc.smul_right (h1.trans hχW)
  have h3 : Function.support g ⊆ Function.support θ := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hgs hx
    have h4 : χ u ≠ 0 := fun h => hu (by simp [h])
    exact fun h => h4 (indicator_apply_eq_zero.2 fun _ => h)
  have ha {u : Cover I X} (hu : u ∈ W) : (0 : ℝ) < a.card := by
    obtain ⟨m, hm, -⟩ := hW.surjOn hu ⟨hu, rfl⟩
    exact_mod_cast Finset.card_pos.2 ⟨m, hm⟩
  have hmean {u : Cover I X} (hu : u ∈ W) {v : Move I X → V} {B : ℝ} (hv : ∀ m ∈ a, ‖v m‖ ≤ B) :
      ‖(a.card : ℝ)⁻¹ • ∑ m ∈ a, v m‖ ≤ B := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (ha hu).le, inv_mul_le_iff₀ (ha hu)]
    refine (norm_sum_le_of_le a hv).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : Function.support (fun x => (a.card : ℝ)⁻¹ • g x) ⊆ Function.support θ :=
    fun x hx => h3 fun h => hx (by simp [h])
  refine ⟨fun x => (a.card : ℝ)⁻¹ • g x, hg.const_smul _, fun u hu => ?_⟩
  by_cases hx : proj u ∈ proj '' W
  · obtain ⟨v, hv, hvu⟩ := hx
    have hvr : v ∈ regular := by rwa [← lift_mem_regular_iff, hvu, lift_mem_regular_iff]
    have hC {m : Move I X} (hm : m ∈ a) := hs _ (hW.mapsTo hm hv)
    rw [← hvu]
    refine ⟨?_, fun i => ?_, fun v₀ r hr => ?_⟩
    · beta_reduce
      rw [(hgW v hv hvr).1]
      refine hmean hv fun m hm => ?_
      rw [norm_smul, two_mul, add_mul]
      exact le_add_of_le_of_nonneg (mul_le_mul (hD _).1 ((hC hm).2.1.trans (le_abs_self C))
        (norm_nonneg _) (hD0 u)) (mul_nonneg (hD0 u) (abs_nonneg C))
    · rw [MetricBundle.deriv_const_smul (hg.isDiffAt _), (hgW v hv hvr).2 i]
      refine hmean hv fun m hm => ?_
      rw [InstantonKnot.MetricBundle.deriv_smul ((hχs _).mdifferentiableAt (by simp))
        (hC hm).1.isDiffAt, two_mul, add_mul]
      refine norm_add_le_of_le ?_ ?_ <;> rw [norm_smul]
      · exact mul_le_mul ((hD _).2 i) ((hC hm).2.1.trans (le_abs_self C)) (norm_nonneg _) (hD0 u)
      · exact mul_le_mul (hD _).1 (((hC hm).2.2 i).trans (le_abs_self C)) (norm_nonneg _) (hD0 u)
    · have h5 : (a.card : ℝ)⁻¹ • g (proj v) - θ (proj v) • v₀ =
          (a.card : ℝ)⁻¹ • ∑ m ∈ a, θ (proj v) • (s (move m v) - v₀) := by
        rw [(hgW v hv hvr).1, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
          smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm (θ (proj v)) (a.card : ℝ) v₀,
          inv_smul_smul₀ (ha hv).ne', Finset.smul_sum (r := θ (proj v))]
        refine congrArg (_ • · - _) (Finset.sum_congr rfl fun m hm => congrArg (· • _) ?_)
        exact (indicator_of_mem (hW.mapsTo hm hv) _).trans
          (congrArg θ (proj_move m (hW.subset_source hm hv)))
      beta_reduce
      rw [h5]
      refine hmean hv fun m hm => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hr _ (hW.mapsTo hm hv)
        (proj_move m (hW.subset_source hm hv))) (norm_nonneg _)
  · have h5 : proj u ∉ tsupport fun x => (a.card : ℝ)⁻¹ • g x := fun h =>
      hx (hθW (closure_mono h4 h))
    have h6 : 0 ≤ 2 * D * |C| := mul_nonneg (mul_nonneg two_pos.le (hD0 u)) (abs_nonneg C)
    have h7 := image_eq_zero_of_notMem_tsupport h5
    have h8 : θ (proj u) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hθW h)
    beta_reduce at h7 ⊢
    refine ⟨?_, fun i => ?_, fun v r _ => ?_⟩
    · rwa [h7, norm_zero]
    · rwa [MetricBundle.deriv_eq_zero_of_notMem_tsupport i h5, norm_zero]
    · simp [h7, h8]

/-- **A section near to given ones** on parts of the manifold, with bounds. -/
theorem MetricFrame.exists_isSmooth_near (T : MetricFrame I X n) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    {W : ι → Set (Cover I X)} {a : ι → Finset (Move I X)} (hW : ∀ k, IsUniformized (W k) (a k))
    {θ : ι → X → ℝ} (hθ : ∀ k, IsSmoothFunction I (θ k)) (hc : ∀ k, HasCompactSupport (θ k))
    (hθW : ∀ k, tsupport (θ k) ⊆ proj '' W k) (h0 : ∀ k x, 0 ≤ θ k x) (C : ℝ) :
    ∃ B, ∀ (F : MetricBundle T V) (s : ι → Cover I X → V), (∀ k, ∀ u ∈ W k,
      F.cover.IsSmoothAt (s k) u ∧ ‖s k u‖ ≤ C ∧ ∀ i, ‖F.cover.deriv i (s k) u‖ ≤ C) →
        ∃ f, F.IsSmooth f ∧ ∀ u ∈ (regular : Set (Cover I X)), ‖f (proj u)‖ ≤ B ∧
          (∀ i, ‖F.deriv i f (proj u)‖ ≤ B) ∧ (∑ k, θ k (proj u) = 1 → ∀ v r,
            (∀ k, ∀ w ∈ W k, (proj w : X) = proj u → ‖s k w - v‖ ≤ r) →
              ‖f (proj u) - v‖ ≤ r) := by
  choose B hB using fun k => exists_mean T V (hW k) (hθ k) (hc k) (hθW k) C
  refine ⟨∑ k, B k, fun F s hs => ?_⟩
  choose f hf hfB using fun k => hB k F (s k) (hs k)
  refine ⟨fun x => ∑ k, f k x, MetricBundle.isSmooth_sum _ hf, fun u hu => ⟨?_, fun i => ?_,
    fun h1 v r hr => ?_⟩⟩
  · exact norm_sum_le_of_le _ fun k _ => (hfB k u hu).1
  · have h2 := congrArg (· i) (MetricBundle.gradient_sum Finset.univ hf (proj u))
    simp only [WithLp.ofLp_sum, Finset.sum_apply, MetricBundle.gradient_apply] at h2
    rw [h2]
    exact norm_sum_le_of_le _ fun k _ => (hfB k u hu).2.1 i
  · have h2 : ∑ k, f k (proj u) - v = ∑ k, (f k (proj u) - θ k (proj u) • v) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
    rw [h2]
    refine (norm_sum_le_of_le _ fun k _ => (hfB k u hu).2.2 v r (hr k)).trans_eq ?_
    simp only [abs_of_nonneg (h0 _ _), ← Finset.sum_mul, h1, one_mul]

end FurtherProofs.Orbifold
