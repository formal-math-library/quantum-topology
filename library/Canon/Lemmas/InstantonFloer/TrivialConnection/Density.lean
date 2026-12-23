/-
Products of functions of the time and functions on the 3-sphere are dense in `L²`.
-/
import Canon.Lemmas.InstantonFloer.TrivialConnection.SquareIntegrable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Products are dense in `L²`

## Main results

* `SingularInstanton.TrivialConnection.eq_top_of_mode_mem`: a closed subspace of `L²(ℝ × S³)` that
  contains the products `η(t) f(x)` of smooth functions with compact support and of polynomials is
  the whole space.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Pointwise
open MeasureTheory Metric

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- The functions `c(t) f(x)` over the sphere. -/
def products : Set (ℝ × EuclideanSpace ℝ (Fin 4) → ℝ) :=
  {G | ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ ∃ W, IsFrameSpace W ∧ ∃ f ∈ W,
    G = fun q => c q.1 * f (toQuaternion q.2)}

/-- The sums of products `c(t) f(x)` are closed under multiplication. -/
theorem mul_mem_span_products {G G' : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ}
    (hG : G ∈ Submodule.span ℝ products) (hG' : G' ∈ Submodule.span ℝ products) :
    G * G' ∈ Submodule.span ℝ products := by
  have h1 := Submodule.mul_mem_mul hG hG'
  rw [Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨c, hc, W, hW, f, hf, rfl⟩, _, ⟨c', hc', W', hW', f', hf', rfl⟩, rfl⟩
  exact ⟨_, hc.mul hc', _, hW.mul hW', _, Submodule.mul_mem_mul hf hf', funext fun q =>
    mul_mul_mul_comm _ _ _ _⟩

/-- The continuous functions that are over the sphere sums of products. -/
def productAlgebra : Subalgebra ℝ C(ℝ × EuclideanSpace ℝ (Fin 4), ℝ) where
  carrier := {g | ∃ G ∈ Submodule.span ℝ products, ∀ q, ‖toQuaternion q.2‖ = 1 → g q = G q}
  mul_mem' := by
    rintro g g' ⟨G, hG, h1⟩ ⟨G', hG', h1'⟩
    exact ⟨_, mul_mem_span_products hG hG', fun q hq => congrArg₂ (· * ·) (h1 q hq) (h1' q hq)⟩
  add_mem' := by
    rintro g g' ⟨G, hG, h1⟩ ⟨G', hG', h1'⟩
    exact ⟨_, add_mem hG hG', fun q hq => congrArg₂ (· + ·) (h1 q hq) (h1' q hq)⟩
  algebraMap_mem' r := ⟨_, Submodule.subset_span ⟨fun _ => 1, contDiff_const, _,
    isFrameSpace_affineOnSphere, _, ⟨(r, 0), rfl⟩, rfl⟩, fun q hq => by
      rw [affineOnSphere_apply _ hq, inner_zero_left, add_zero, one_mul]
      rfl⟩

/-- The sums of products separate the points. -/
theorem separatesPoints_productAlgebra : productAlgebra.SeparatesPoints := by
  intro q q' hq
  by_cases h1 : q.1 = q'.1
  · have h2 : toQuaternion q.2 - toQuaternion q'.2 ≠ 0 := fun h => hq (Prod.ext h1
      (Quaternion.linearIsometryEquivTuple.symm.injective
        (by simpa only [toQuaternion_eq_symm, sub_eq_zero] using h)))
    set v := toQuaternion q.2 - toQuaternion q'.2
    refine ⟨_, ⟨⟨fun q => ⟪v, toQuaternion q.2⟫, continuous_const.inner
      (continuous_toQuaternion.comp continuous_snd)⟩, ⟨_, Submodule.subset_span ⟨fun _ => 1,
        contDiff_const, _, isFrameSpace_affineOnSphere, _, ⟨(0, v), rfl⟩, rfl⟩, fun q hq => ?_⟩,
          rfl⟩, fun h => ?_⟩
    · rw [affineOnSphere_apply _ hq, zero_add, one_mul]
      rfl
    · exact h2 (inner_self_eq_zero.1 ((inner_sub_right _ _ _).trans (sub_eq_zero.2 h)))
  · refine ⟨_, ⟨⟨fun q => q.1, continuous_fst⟩, ⟨_, Submodule.subset_span ⟨fun t => t, contDiff_id,
      _, isFrameSpace_affineOnSphere, _, ⟨(1, 0), rfl⟩, rfl⟩, fun q hq => ?_⟩, rfl⟩, h1⟩
    rw [affineOnSphere_apply _ hq, inner_zero_left, add_zero, mul_one]
    rfl

/-- The products `η(t) f(x)` are square integrable if `η` has compact support. -/
theorem memLp_mode {W : Submodule ℝ (ℍ[ℝ] → ℝ)} (h : IsFrameSpace W) {η : ℝ → ℝ}
    (hη : η ∈ lineTest) {f : ℍ[ℝ] → ℝ} (hf : f ∈ W) :
    MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => η q.1 * f (toQuaternion q.2)) 2
      cylinderMeasure := by
  have h1 := (memLp_of_mem_testSpace (h.mode_mem_testSpace hη hf 0)).const_inner (𝕜 := ℝ) (imUnit 0)
  simpa only [inner_smul_right, real_inner_self_eq_norm_sq, norm_imUnit, one_pow, mul_one] using h1

/-- A closed subspace of `L²` that contains the products `η(t) f(x)` is the whole space. -/
theorem eq_top_of_mode_mem {K : Submodule ℝ (Lp ℝ 2 cylinderMeasure)}
    (hK : IsClosed (K : Set (Lp ℝ 2 cylinderMeasure)))
    (h : ∀ W, ∀ hW : IsFrameSpace W, ∀ η, ∀ hη : η ∈ lineTest, ∀ f, ∀ hf : f ∈ W,
      (memLp_mode hW hη hf).toLp ∈ K) : K = ⊤ := by
  let T : Submodule ℝ (ℝ × EuclideanSpace ℝ (Fin 4) → ℝ) :=
    { carrier := {F | ∃ hm : MemLp F 2 cylinderMeasure, hm.toLp ∈ K}
      zero_mem' := ⟨MemLp.zero, by rw [MemLp.toLp_zero]; exact K.zero_mem⟩
      add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨a.add c, by rw [a.toLp_add c]; exact K.add_mem b d⟩
      smul_mem' := fun r _ ⟨a, b⟩ => ⟨a.const_smul r, by
        rw [a.toLp_const_smul r]; exact K.smul_mem r b⟩ }
  have h1 : ∀ η ∈ lineTest, ∀ G ∈ Submodule.span ℝ products, (fun q => η q.1 * G q) ∈ T :=
    fun η hη G hG => by
      refine (Submodule.span_le (p := T.comap (LinearMap.mulLeft ℝ fun q => η q.1))).2 ?_ hG
      rintro _ ⟨c, hc, W, hW, f, hf, rfl⟩
      have h2 : (fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
          η q.1 * c q.1 * f (toQuaternion q.2)) ∈ T :=
        ⟨_, h W hW (fun t => η t * c t) ⟨hη.1.mul hc, hη.2.mul_right⟩ f hf⟩
      simp only [mul_assoc] at h2
      exact h2
  have hd : ∀ {f g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ} (hf : MemLp f 2 cylinderMeasure)
      (hg : MemLp g 2 cylinderMeasure),
      dist hf.toLp hg.toLp = (eLpNorm (f - g) 2 cylinderMeasure).toReal := fun hf hg => by
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  refine eq_top_iff.2 fun U _ => ?_
  rw [← SetLike.mem_coe, ← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk, h2, hkc, hkm⟩ := (Lp.memLp U).exists_hasCompactSupport_eLpNorm_sub_le (by simp)
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hs : IsCompact
      (closedBall (0 : ℝ) (|R| + 2) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  set s := closedBall (0 : ℝ) (|R| + 2) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
  set M := (cylinderMeasure s ^ (1 / 2 : ℝ)).toReal
  obtain ⟨g, ⟨G, hG, hgG⟩, h3⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separatesPoints_productAlgebra ⟨k, hkc⟩ hs (ε := ε / 2 / (M + 1)) (by positivity)
  obtain ⟨h4, h5⟩ := h1 χ ⟨χ.contDiff, χ.hasCompactSupport⟩ G hG
  refine ⟨_, h5, ?_⟩
  have h6 : ∀ q, k q = χ q.1 * k q := fun q => by
    by_cases hq : q ∈ tsupport k
    · have h7 := (norm_fst_le q).trans (mem_closedBall_zero_iff.1 (hR hq))
      rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
        (h7.trans ((le_abs_self R).trans (by simp [χ])))), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
  have h7 : ∀ᵐ q ∂cylinderMeasure, (q ∈ s → ‖k q - χ q.1 * G q‖ ≤ ε / 2 / (M + 1)) ∧
      (q ∉ s → k q - χ q.1 * G q = 0) := by
    filter_upwards [SobolevData.ae_norm_eq_one] with q hq
    constructor <;> intro hqs
    · rw [h6, ← mul_sub, norm_mul, ← hgG q hq, norm_sub_rev]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h3 q hqs).le
      rw [Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact χ.le_one
    · have h8 : |R| + 2 ≤ dist q.1 0 := le_of_lt <| not_le.1 fun h => hqs ⟨h, ?_⟩
      · rw [h6, χ.zero_of_le_dist h8, zero_mul, zero_mul, sub_zero]
      · rw [mem_closedBall_zero_iff, ← norm_toQuaternion, hq]
  have h8 : eLpNorm (k - fun q => χ q.1 * G q) 2 cylinderMeasure ≤
      cylinderMeasure s ^ (1 / 2 : ℝ) * ENNReal.ofReal (ε / 2 / (M + 1)) := by
    have h9 : (k - fun q => χ q.1 * G q) =ᵐ[cylinderMeasure]
        s.indicator (k - fun q => χ q.1 * G q) := h7.mono fun q hq => by
      by_cases hqs : q ∈ s
      · rw [Set.indicator_of_mem hqs]
      · rw [Set.indicator_of_notMem hqs]
        exact hq.2 hqs
    rw [eLpNorm_congr_ae h9, eLpNorm_indicator_eq_eLpNorm_restrict hs.measurableSet]
    refine (eLpNorm_le_of_ae_bound ((ae_restrict_iff' hs.measurableSet).2
      (h7.mono fun q hq => hq.1))).trans_eq ?_
    rw [Measure.restrict_apply_univ]
    simp
  have hM : cylinderMeasure s ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hs.measure_lt_top.ne
  have h9 : dist hkm.toLp h4.toLp < ε / 2 := by
    rw [hd hkm h4]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top) h8).trans_lt ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_div_assoc',
      div_lt_iff₀ (by positivity)]
    nlinarith
  have h10 : dist U hkm.toLp ≤ ε / 2 := by
    have h11 := hd (Lp.memLp U) hkm
    rw [Lp.toLp_coeFn] at h11
    rw [h11]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h2
  linarith [dist_triangle U hkm.toLp h4.toLp]

end SingularInstanton.TrivialConnection
