/-
Connections which extend over the points that a four-orbifold is punctured at.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PointSingularity
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Rays
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Solutions

/-!
# Connections over punctured four-orbifolds which extend

A connection on a four-orbifold without some points is smooth on the whole orbifold if it is
anti-self-dual near these points, decays towards a smooth connection on the ends which stand for
them, and has the same component as this one in the direction of the time.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_pull_eq`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Manifold Function
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_apply_eq re_apply_of_map_mul)
open FurtherProofs.PropertyP (FormSpace rotated rotated_rotated rotated_one)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

open OrbifoldSpace

private abbrev Space := EuclideanSpace ℝ (Fin 4)

/-- Exponential decay as growth with the distance from the point. -/
private theorem growth_le {C δ e r ρ n : ℝ} (he : 0 < e) (hr : 0 < r) (hρ : 0 < ρ)
    (hn : n = ρ * e) : C * e ^ δ / (r * e) ≤
      (|C| / r / ρ ^ (δ - 1) + 16 * |C| / r ^ 2 / ρ ^ (δ - 2)) * n ^ (δ - 1) ∧
    16 * (C * e ^ δ) / (r * e) ^ 2 ≤
      (|C| / r / ρ ^ (δ - 1) + 16 * |C| / r ^ 2 / ρ ^ (δ - 2)) * n ^ (δ - 2) := by
  have h1 : 0 < ρ ^ (δ - 1) := Real.rpow_pos_of_pos hρ _
  have h2 : 0 < ρ ^ (δ - 2) := Real.rpow_pos_of_pos hρ _
  have h3 : 0 < e ^ δ := Real.rpow_pos_of_pos he _
  rw [hn, Real.mul_rpow hρ.le he.le, Real.mul_rpow hρ.le he.le, Real.rpow_sub he,
    Real.rpow_sub he, Real.rpow_one, Real.rpow_two]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    rw [show |C| / r / ρ ^ (δ - 1) * (ρ ^ (δ - 1) * (e ^ δ / e)) = |C| * e ^ δ / (r * e) by
      field_simp]
    gcongr
    exact le_abs_self C
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by positivity))
    rw [show 16 * |C| / r ^ 2 / ρ ^ (δ - 2) * (ρ ^ (δ - 2) * (e ^ δ / e ^ 2)) =
      16 * (|C| * e ^ δ) / (r * e) ^ 2 by field_simp]
    gcongr
    exact le_abs_self C

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)
  {A' : M' → FormSpace}

/-- A connection without the points as one off the points. -/
private def push (A' : M' → FormSpace) (x : M) : FormSpace :=
  formMap (p.matrix (j.symm x))⁻¹ (p.turn (j.symm x) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A' (j.symm x)) +
    -formMap (p.matrix (j.symm x))⁻¹ (p.turn (j.symm x) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (p.shift (j.symm x))

private theorem pull_push (A' : M' → FormSpace) : p.pull (p.push A') = A' := by
  funext y
  have h1 := (p.isBundleMap.det_pos p.isPositive (p.source_eq ▸ mem_univ y)).ne'.isUnit
  have h2 (a : FormSpace) : formMap (p.matrix y) ((p.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (formMap (p.matrix y)⁻¹ (p.turn y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a) = a := by
    rw [formMap_formMap, Matrix.mul_nonsing_inv _ h1]
    simp
  rw [pull, push, p.symm_apply_apply, map_add, map_neg, h2, h2, neg_add_cancel_right]

private theorem sub_pull_eq (A' : M' → FormSpace) (A : M → FormSpace) (y : M') :
    A' y - p.pull A y =
      formMap (p.matrix y) ((p.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (p.push A' (j y) - A (j y)) := by
  rw [← congrFun (p.pull_push A') y, pull, pull, add_sub_add_right_eq_sub, ← map_sub]

private theorem isSmoothAt_push (hA' : F'.IsConnection A') {x : M} (hx : x ∈ j.target) :
    F.forms.IsSmoothAt (p.push A') x :=
  ((p.isBundleMap.symm p.isPositive).isSmoothAt_form hx (hA'.1.isSmoothAt _)).add
    ((p.isBundleMap.symm p.isPositive).isSmoothAt_shift hx)

private theorem re_push (hA' : F'.IsConnection A') (x : M) (i : Fin 4) :
    (p.push A' x i).re = 0 := by
  rw [push, PiLp.add_apply, Quaternion.re_add, (p.isBundleMap.symm p.isPositive).re_eq_zero x i,
    add_zero, formMap_apply_eq, re_apply_of_map_mul (p.isBundleMap.map_mul _)]
  exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [hA'.2]

/-- Connections which agree in the direction of the time agree on the radial vectors. -/
private theorem value_mfderiv_eq_zero {A₀ : M → FormSpace} {i : ι} {P : Space → Cover I M}
    {z : Space} (hP : MDifferentiableAt 𝓘(ℝ, Space) I P z) (hz : P z ∈ regular) {t : ℝ} (ht : 0 < t)
    {y : (N₀ i).Slice} {y' : M'} (hy' : (W'.endAt (.inr i)).map (t, y) = y')
    (h : ∀ s, 0 < s → proj (P (Real.exp (t - s) • z)) = j ((W'.endAt (.inr i)).map (s, y)))
    (h0 : (A' y' - p.pull A₀ y') 0 = 0) :
    T.cover.value (p.push A' (proj (P z)) - A₀ (proj (P z))) (P z)
      (mfderiv 𝓘(ℝ, Space) I P z z) = 0 := by
  have h1 : (t, y) ∈ (W'.endAt (.inr i)).map.source :=
    ((W'.endAt (.inr i)).mem_source_map (t, y)).2 ((one_mul t).symm ▸ ht)
  rw [mfderiv_self_eq (W'.endAt (.inr i)).isIdentification.toIsIdentification p.isBundleMap hP hz
    h1 (p.source_eq ▸ mem_univ _) ((eventually_gt_nhds ht).mono h)]
  have h2 : proj (P z) = j ((W'.endAt (.inr i)).map (t, y)) := by simpa using h t ht
  subst hy'
  set y' := (W'.endAt (.inr i)).map (t, y)
  rw [p.sub_pull_eq, formMap_apply_eq] at h0
  rw [h2, map_neg, map_sum, neg_eq_zero]
  refine (Finset.sum_congr rfl fun l _ => ?_).trans ((p.turn y').symm.map_eq_zero_iff.1 h0)
  rw [map_smul, T.cover.value_frame]

variable [T2Space M]

omit [I.Boundaryless] in
include p in
/-- Coordinates in which the lines of the end are rays from the point. -/
private theorem exists_eventually_ray (i : ι) : ∃ (P : Space → Cover I M) (ρ : ℝ), 0 < ρ ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ P 0 ∧ proj (P 0) = q i ∧
      ∀ R, ∀ᶠ z in 𝓝[≠] (0 : Space), ∃ (t : ℝ) (y : (N₀ i).Slice), R < t ∧ 0 < t ∧
        ‖z‖ = ρ * Real.exp (-t) ∧ ∀ s, 0 < s →
          proj (P (Real.exp (t - s) • z)) = j ((W'.endAt (.inr i)).map (s, y)) := by
  obtain ⟨P, ρ, hρ, hP, hray⟩ := p.exists_rays i
  refine ⟨P, ρ, hρ, hP, ?_, fun R => ?_⟩
  · set θ : Space := EuclideanSpace.single 0 1
    obtain ⟨y, hy⟩ := hray θ (by simp [θ])
    have h1 : Tendsto (fun t => proj (P ((ρ * Real.exp (-t)) • θ))) atTop (𝓝 (proj (P 0))) := by
      refine (continuous_proj.tendsto _).comp (hP.contMDiffAt.continuousAt.tendsto.comp ?_)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ρ).smul_const θ
    have h2 : Tendsto (fun t => j ((W'.endAt (.inr i)).map (t, y))) atTop (𝓝 (q i)) :=
      (p.tendsto i).comp (tendsto_comap_iff.2 tendsto_id)
    exact tendsto_nhds_unique_of_eventuallyEq h1 h2 ((eventually_gt_atTop 0).mono hy)
  · have h1 : ∀ᶠ z in 𝓝 (0 : Space), ‖z‖ < ρ * Real.exp (-max R 0) :=
      continuous_norm.continuousAt.eventually_lt_const (by simpa using by positivity)
    filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds] with z hz hzR
    have hz : 0 < ‖z‖ := norm_pos_iff.2 hz
    obtain ⟨y, hy⟩ := hray (‖z‖⁻¹ • z) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz.ne'])
    have h2 : Real.exp (Real.log (ρ / ‖z‖)) = ρ / ‖z‖ := Real.exp_log (by positivity)
    have h3 : max R 0 < Real.log (ρ / ‖z‖) := by
      rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hz]
      rwa [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), mul_comm] at hzR
    refine ⟨Real.log (ρ / ‖z‖), y, (le_max_left _ _).trans_lt h3, (le_max_right _ _).trans_lt h3,
      ?_, fun s hs => ?_⟩
    · rw [Real.exp_neg, h2]
      field_simp
    · rw [← hy s hs, sub_eq_add_neg, Real.exp_add, h2, smul_smul]
      congr 3
      ring

private theorem exists_eventuallyEq_push (hA' : F'.IsConnection A') {x : M} (hx : x ∈ j.target) :
    ∃ B, F.IsConnection B ∧ B =ᶠ[𝓝 x] p.push A' := by
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  obtain ⟨C, hC, hCc, hCj⟩ := exists_mem_nhds_isClosed_subset (j.open_target.mem_nhds hx)
  obtain ⟨B, hB, h⟩ := QuaternionBundle.exists_isConnection_eqOn (A := p.push A') hCc j.open_target
    hCj fun y hy => ⟨p.isSmoothAt_push hA' hy, p.re_push hA' y⟩
  exact ⟨B, hB, h.eventuallyEq_of_mem hC⟩

/-- The curvature off the points. -/
private theorem exists_curvature_push_eq (hA' : F'.IsConnection A') (y : M') :
    ∃ B, F.IsConnection B ∧ (∀ a b, F'.curvature (p.pull B) a b y = F'.curvature A' a b y) ∧
    ∀ c : Cover I M, proj c = j y →
      ∀ a b, F.onCover.curvature (p.push A' ∘ proj) a b c = F.curvature B a b (j y) := by
  obtain ⟨B, hB, h⟩ := p.exists_eventuallyEq_push hA' (j.map_source (p.source_eq ▸ mem_univ y))
  refine ⟨B, hB, fun a b => ?_, fun c hc a b => ?_⟩
  · refine InstantonKnot.QuaternionBundle.curvature_congr (F := F'.onCover) ?_ a b
    have h1 : Tendsto (j ∘ proj) (𝓝 (lift y : Cover I M')) (𝓝 (j y)) := by
      have h2 := (p.continuous.comp continuous_proj).tendsto (lift y : Cover I M')
      rwa [Function.comp_apply, proj_lift] at h2
    filter_upwards [h1.eventually h] with z hz
    rw [Function.comp_apply, Function.comp_apply, ← congrFun (p.pull_push A') (proj z), pull, pull]
    exact congrArg (formMap _ _ · + _) hz
  · have h0 : Tendsto proj (𝓝 c) (𝓝 (j y)) := hc ▸ continuous_proj.tendsto c
    have h1 : B ∘ proj =ᶠ[𝓝 c] p.push A' ∘ proj := h0.eventually h
    rw [← hc, ← curvature_proj (hB.1.isDiffAt _)]
    exact InstantonKnot.QuaternionBundle.curvature_congr (F := F.onCover) h1.symm a b

private theorem norm_curvature_push_le (hA' : F'.IsConnection A') {y : M'} {c : Cover I M}
    (hc : proj c = j y) {D : ℝ} (hD : ∀ a b, ‖F'.curvature A' a b y‖ ≤ D) (a b : Fin 4) :
    ‖F.onCover.curvature (p.push A' ∘ proj) a b c‖ ≤ 16 * D / p.factor y ^ 2 := by
  obtain ⟨B, hB, h1, h2⟩ := p.exists_curvature_push_eq hA' y
  have hf := p.factor_pos y
  set R : Matrix (Fin 4) (Fin 4) ℝ := (p.factor y ^ 2)⁻¹ • (p.matrix y)ᵀ with hR
  have h3 : R * p.matrix y = 1 := by
    rw [mul_eq_one_comm, hR, Matrix.mul_smul, p.matrix_mul_transpose, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hf.ne'), one_smul]
  have h4 (k l : Fin 4) : |R k l| ≤ (p.factor y)⁻¹ := by
    have h5 := congrFun (congrFun (p.matrix_mul_transpose y) l) l
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h5
    have h6 : |p.matrix y l k| ≤ p.factor y := abs_le_of_sq_le_sq ((sq _).trans_le (h5 ▸
      Finset.single_le_sum (f := fun k => p.matrix y l k * (p.matrix y)ᵀ k l)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ k))) hf.le
    rw [hR, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, abs_mul, abs_inv, abs_pow,
      abs_of_pos hf, sq, mul_inv, mul_assoc]
    exact mul_le_of_le_one_right (inv_nonneg.2 hf.le) ((inv_mul_le_one₀ hf).2 h6)
  have h5 : (fun k l => F.curvature B k l (j y)) =
      rotated R fun k l => p.turn y (F'.curvature A' k l y) := by
    rw [← rotated_one fun k l => F.curvature B k l (j y), ← h3, ← rotated_rotated]
    refine congrArg (rotated R) (funext fun k => funext fun l => ?_)
    rw [← h1, p.curvature_pull hB, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [h2 c hc, congrFun (congrFun h5 a) b]
  refine (norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ (n := fun _ => D / p.factor y ^ 2)
    fun l _ => ?_).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, LinearIsometryEquiv.norm_map, div_eq_inv_mul, sq,
      mul_inv]
    exact mul_le_mul (mul_le_mul (h4 a k) (h4 b l) (abs_nonneg _) (inv_nonneg.2 hf.le)) (hD k l)
      (norm_nonneg _) (by positivity)
  · simp
    ring

private theorem selfDualCurvature_push (hA' : F'.IsConnection A') {y : M'} {c : Cover I M}
    (hc : proj c = j y) (hD : ∀ a, F'.selfDualCurvature A' a y = 0) (a : Fin 3) :
    F.onCover.selfDualCurvature (p.push A' ∘ proj) a c = 0 := by
  obtain ⟨B, hB, h1, h2⟩ := p.exists_curvature_push_eq hA' y
  have h3 : F.onCover.selfDualCurvature (p.push A' ∘ proj) a c = F.selfDualCurvature B a (j y) := by
    simp only [selfDualCurvature, InstantonKnot.QuaternionBundle.selfDualCurvature, h2 c hc]
  rw [h3]
  refine (p.selfDualCurvature_pull_eq_zero_iff hB y).1 (fun i => ?_) a
  rw [← hD i]
  simp only [selfDualCurvature, h1]

/-- The connection is smooth at the point `q i` if it has the right value there. -/
private theorem exists_isSmoothAt (hA' : F'.IsConnection A') {A₀ : M → FormSpace}
    (hA₀ : F.IsConnection A₀) (i : ι) {C δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ (z : ℝ × (N₀ i).Slice) y, R < z.1 → (W'.endAt (.inr i)).map z = y →
      (A' y - p.pull A₀ y) 0 = 0 ∧ ‖A' y - p.pull A₀ y‖ ≤ C * Real.exp (-z.1) ^ δ ∧
        (∀ a b, ‖F'.curvature A' a b y‖ ≤ C * Real.exp (-z.1) ^ δ) ∧
          ∀ a, F'.selfDualCurvature A' a y = 0) :
    ∃ a : FormSpace, (∀ k, (a k).re = 0) ∧
      ∀ B : M → FormSpace, B (q i) = a → B =ᶠ[𝓝[≠] q i] p.push A' → F.forms.IsSmoothAt B (q i) := by
  obtain ⟨P, ρ, hρ, hP, h0, key⟩ := p.exists_eventually_ray i
  obtain ⟨r, hr⟩ := p.exists_factor_eq i
  have hPz : ∀ᶠ z in 𝓝 (0 : Space), MDifferentiableAt 𝓘(ℝ, Space) I P z := by
    obtain ⟨Φ, h0Φ, hΦ⟩ := hP
    filter_upwards [Φ.open_source.mem_nhds h0Φ] with z hz
    exact ((Φ.contMDiffOn_toFun.congr hΦ).contMDiffAt (Φ.open_source.mem_nhds hz)).mdifferentiableAt
      (by simp)
  obtain ⟨A₁, h1, h2, h3⟩ := InstantonKnot.QuaternionBundle.exists_isSmoothAt_eventuallyEq
    (F := F.onCover) (q := P) (A := p.push A' ∘ proj) (A₀ := A₀ ∘ proj) (D := regular)
    (K := |C| / r / ρ ^ (δ - 1) + 16 * |C| / r ^ 2 / ρ ^ (δ - 2)) hP
    (fun c => p.re_push hA' (proj c)) (isConnection_comp_proj_iff.2 hA₀) dense_regular hδ hδ1 (by
      filter_upwards [key R, hPz.filter_mono nhdsWithin_le_nhds] with z ⟨t, y, ht, ht0, hz, hs⟩ hPz
      have hy : proj (P z) = j ((W'.endAt (.inr i)).map (t, y)) := by simpa using hs t ht0
      obtain ⟨h1, h2, h3, h4⟩ := h (t, y) _ ht rfl
      have hf : p.factor ((W'.endAt (.inr i)).map (t, y)) = r * Real.exp (-t) := hr (t, y) ht0
      have hr0 : 0 < r := by
        have h5 := p.factor_pos ((W'.endAt (.inr i)).map (t, y))
        rw [hf] at h5
        exact pos_of_mul_pos_left h5 (Real.exp_pos _).le
      have hg := growth_le (C := C) (δ := δ) (Real.exp_pos (-t)) hr0 hρ hz
      refine ⟨?_, fun hzr => p.value_mfderiv_eq_zero hPz hzr ht0 rfl hs h1, ?_, fun a b => ?_,
        p.selfDualCurvature_push hA' hy h4⟩
      · obtain ⟨B, hB, hBA⟩ := p.exists_eventuallyEq_push hA' (x := proj (P z))
          (hy ▸ j.map_source (p.source_eq ▸ mem_univ _))
        exact ⟨B ∘ proj, isConnection_comp_proj_iff.2 hB,
          (continuous_proj.tendsto (P z)).eventually hBA⟩
      · refine le_trans ?_ hg.1
        rw [p.sub_pull_eq, p.norm_formMap] at h2
        rw [← hf, le_div_iff₀' (p.factor_pos _)]
        exact (congrArg (fun x => _ * ‖p.push A' x - A₀ x‖) hy).trans_le h2
      · refine (p.norm_curvature_push_le hA' hy h3 a b).trans ?_
        rw [hf]
        exact hg.2)
  refine ⟨A₁ (P 0), h1, fun B hB hBA => ?_⟩
  rw [← h0, MetricBundle.isSmoothAt_proj]
  refine InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq h2 ?_
  have h4 : ∀ᶠ c in 𝓝[≠] (P 0), proj c ≠ q i := by
    obtain ⟨Φ, h0Φ, hΦ⟩ := hP
    have h5 : P 0 ∈ Φ.target := hΦ h0Φ ▸ Φ.map_source h0Φ
    have h6 : Φ.symm (P 0) = 0 := hΦ h0Φ ▸ Φ.left_inv h0Φ
    have h7 {c : Cover I M} (hc : c ∈ Φ.target) : P (Φ.symm c) = c :=
      (hΦ (Φ.map_target hc)).trans (Φ.right_inv hc)
    have h8 : ∀ᶠ c in 𝓝[≠] (P 0), c ∈ Φ.target :=
      (Φ.open_target.eventually_mem h5).filter_mono nhdsWithin_le_nhds
    have h9 : Tendsto Φ.symm (𝓝[≠] (P 0)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h10 := (Φ.contMDiffOn_invFun.continuousOn.continuousAt
          (Φ.open_target.mem_nhds h5)).tendsto.mono_left (nhdsWithin_le_nhds (s := {P 0}ᶜ))
        rwa [show Φ.invFun (P 0) = 0 from h6] at h10
      · filter_upwards [h8, self_mem_nhdsWithin] with c hc hc0 h10
        exact hc0 ((h7 hc).symm.trans (congrArg P h10))
    filter_upwards [h9.eventually (key R), h8] with c ⟨t, y, _, ht, _, hs⟩ hc hcq
    have h10 := hs t ht
    rw [sub_self, Real.exp_zero, one_smul, h7 hc, hcq] at h10
    have h11 := j.map_source (x := (W'.endAt (.inr i)).map (t, y)) (p.source_eq ▸ mem_univ _)
    rw [← h10, p.target_eq] at h11
    exact h11 (mem_range_self i)
  rw [← nhdsNE_sup_pure, EventuallyEq, eventually_sup]
  refine ⟨?_, ?_⟩
  · have h5 : Tendsto proj (𝓝[≠] (P 0)) (𝓝[≠] (q i)) := tendsto_nhdsWithin_iff.2
      ⟨h0 ▸ (continuous_proj.tendsto _).mono_left nhdsWithin_le_nhds, h4⟩
    filter_upwards [h3, h5.eventually hBA] with c hc hc'
    exact hc'.trans hc.symm
  · rw [eventually_pure, Function.comp_apply, h0, hB]

/-- **Removable singularities.**  A connection without the points which approaches a smooth
connection near them, agrees with it in the radial direction and is anti-self-dual there is smooth
on the whole orbifold. -/
theorem exists_pull_eq [Finite ι] (hA' : F'.IsConnection A') {A₀ : M → FormSpace}
    (hA₀ : F.IsConnection A₀) (h : ∀ i, ∃ C δ R : ℝ, 0 < δ ∧ ∀ (z : ℝ × (N₀ i).Slice) y, R < z.1 →
      (W'.endAt (.inr i)).map z = y → (A' y - p.pull A₀ y) 0 = 0 ∧
        ‖A' y - p.pull A₀ y‖ ≤ C * Real.exp (-δ * z.1) ∧
          (∀ a b, ‖F'.curvature A' a b y‖ ≤ C * Real.exp (-δ * z.1)) ∧
            ∀ a, F'.selfDualCurvature A' a y = 0) : ∃ A, F.IsConnection A ∧ p.pull A = A' := by
  have h1 (i : ι) : ∃ a : FormSpace, (∀ k, (a k).re = 0) ∧ ∀ B : M → FormSpace, B (q i) = a →
      B =ᶠ[𝓝[≠] q i] p.push A' → F.forms.IsSmoothAt B (q i) := by
    obtain ⟨C, δ, R, hδ, h⟩ := h i
    have h2 {t : ℝ} (ht : 0 < t) : C * Real.exp (-δ * t) ≤ |C| * Real.exp (-t) ^ min δ 1 := by
      rw [← Real.exp_mul]
      refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
      nlinarith [min_le_left δ 1]
    refine p.exists_isSmoothAt hA' hA₀ i (C := |C|) (R := max R 0) (lt_min hδ one_pos)
      (min_le_right _ _) fun z y hz hy => ?_
    obtain ⟨h3, h4, h5, h6⟩ := h z y ((le_max_left _ _).trans_lt hz) hy
    have h7 := h2 ((le_max_right _ _).trans_lt hz)
    exact ⟨h3, h4.trans h7, fun a b => (h5 a b).trans h7, h6⟩
  choose a ha0 ha using h1
  have h2 {x : M} (hx : x ∈ j.target) : extend q a (p.push A') x = p.push A' x :=
    extend_apply' _ _ _ (by rwa [p.target_eq] at hx)
  have h3 {x : M} (hx : x ∉ j.target) : ∃ i, q i = x := by rwa [p.target_eq, notMem_compl_iff] at hx
  refine ⟨extend q a (p.push A'), ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x k => ?_⟩, ?_⟩
  · by_cases hx : x ∈ j.target
    · exact (p.isSmoothAt_push hA' hx).congr_of_eventuallyEq
        ((j.open_target.eventually_mem hx).mono fun y => h2)
    · obtain ⟨i, rfl⟩ := h3 hx
      refine ha i _ (p.injective.extend_apply _ _ i) ?_
      have h4 : {x | x ∈ range q ∧ x ≠ q i}ᶜ ∈ 𝓝 (q i) :=
        ((finite_range q).subset fun x hx => hx.1).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with x hx hxi
      exact h2 (p.target_eq ▸ fun h => hx ⟨h, hxi⟩)
  · by_cases hx : x ∈ j.target
    · rw [h2 hx, p.re_push hA']
    · obtain ⟨i, rfl⟩ := h3 hx
      rw [p.injective.extend_apply, ha0]
  · refine Eq.trans (funext fun y => ?_) (p.pull_push A')
    rw [pull, pull, h2 (j.map_source (p.source_eq ▸ mem_univ y))]

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
