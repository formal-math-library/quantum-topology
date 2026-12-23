/-
Necks of every length on a manifold whose ends are joined.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OverlappingHalves

/-!
# Joined ends and long necks

Let the ends of two manifolds `L` and `R` be the two sides of slices of a manifold `M`.  The slices
are pulled out to necks: the ends of `L` run through the necks up to their last part, and those of
`R` back to their first part.  So `M` has metrics with necks of every length.

## Main results

* `FurtherProofs.InstantonKnot.exists_neckPlace`: the places on a neck at the times of a long one.
* `FurtherProofs.InstantonKnot.IsJoined.symm`: the two halves in the other order.
* `FurtherProofs.InstantonKnot.IsJoined.neck_injective`: the necks are disjoint and injective.
* `FurtherProofs.InstantonKnot.IsJoined.exists_longNeck`: the long neck and its halves.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function
open FurtherProofs.PropertyP (lateTime contDiff_lateTime hasDerivAt_lateTime lateTime_of_nonpos
  monotone_lateTime lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The places on a neck of length `ℓ`, which up to the time `T` are those of the two halves. -/
theorem exists_neckPlace {ℓ T : ℝ} (hℓ : 2 * T < ℓ) : ∃ b : ℝ → ℝ,
    (∀ t ∈ Ioo 0 ℓ, |b t| < 1 ∧ ContDiffAt ℝ ∞ b t ∧ 0 < deriv b t) ∧
      (∀ t ∈ Ioc 0 T, b t = -(1 / (1 + t))) ∧ ∀ t ∈ Ioc 0 T, b (ℓ - t) = 1 / (1 + t) := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - T) / (ℓ - 2 * T)) with hχ
  have hℓ' : 0 < ℓ - 2 * T := sub_pos.2 hℓ
  refine ⟨fun t => (1 - χ t) * -(1 / (1 + t)) + χ t * (1 / (1 + ℓ - t)), fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have h0 : 0 ≤ χ t := Real.smoothTransition.nonneg _
    have h1 : χ t ≤ 1 := Real.smoothTransition.le_one _
    have h2 : 0 < 1 + t := by linarith [ht.1]
    have h3 : 0 < 1 + ℓ - t := by linarith [ht.2]
    have hA : 0 < 1 / (1 + t) ∧ 1 / (1 + t) < 1 :=
      ⟨by positivity, (div_lt_one h2).2 (by linarith [ht.1])⟩
    have hB : 0 < 1 / (1 + ℓ - t) ∧ 1 / (1 + ℓ - t) < 1 :=
      ⟨by positivity, (div_lt_one h3).2 (by linarith [ht.2])⟩
    have hc : ContDiff ℝ ∞ χ :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hm : Monotone χ := fun s t h =>
      Real.smoothTransition.monotone (by gcongr)
    have hχ' := (hc.differentiable (by simp) t).hasDerivAt
    have hA' : HasDerivAt (fun t : ℝ => -(1 / (1 + t))) (1 / (1 + t) ^ 2) t := by
      simpa [neg_div] using (((hasDerivAt_id t).const_add 1).fun_inv h2.ne').fun_neg
    have hB' : HasDerivAt (fun t : ℝ => 1 / (1 + ℓ - t)) (1 / (1 + ℓ - t) ^ 2) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 + ℓ)).fun_inv h3.ne'
    refine ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
    · exact ((contDiffAt_const.sub hc.contDiffAt).mul (contDiffAt_const.div (contDiffAt_const.add
        contDiffAt_id) h2.ne').neg).add (hc.contDiffAt.mul (contDiffAt_const.div
          (contDiffAt_const.sub contDiffAt_id) h3.ne'))
    · rw [(((hχ'.const_sub 1).fun_mul hA').fun_add (hχ'.fun_mul hB')).deriv]
      have h4 : 0 ≤ deriv χ t := hm.deriv_nonneg
      have h5 : 0 < 1 / (1 + t) ^ 2 := by positivity
      have h6 : 0 < 1 / (1 + ℓ - t) ^ 2 := by positivity
      have h7 : 0 < (1 - χ t) * (1 / (1 + t) ^ 2) + χ t * (1 / (1 + ℓ - t) ^ 2) := by
        rcases h0.eq_or_lt with h | h
        · simpa [← h] using h5
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) h5.le) (mul_pos h h6)
      have h8 := mul_nonneg h4 hA.1.le
      have h9 := mul_nonneg h4 hB.1.le
      linarith
  · have h0 : χ t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hℓ'.le)
    simp [h0]
  · have h0 : χ (ℓ - t) = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hℓ').2 (by linarith [ht.2]))
    simp [h0]
    ring_nf

/-- The places take all values between `-1` and `1`. -/
theorem exists_place_eq {ℓ : ℝ} (hℓ : 4 < ℓ) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ioo 0 ℓ)) (h0 : ∀ t ∈ Ioc 0 2, b t = -(1 / (1 + t)))
    (h1 : ∀ t ∈ Ioc 0 2, b (ℓ - t) = 1 / (1 + t)) {u : ℝ} (hu : |u| < 1) :
    ∃ t ∈ Ioo 0 ℓ, b t = u := by
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  have h2 {v : ℝ} (hv : 1 / 3 ≤ v) (hv1 : v < 1) : v⁻¹ - 1 ∈ Ioc 0 2 ∧
      1 / (1 + (v⁻¹ - 1)) = v := by
    have h3 := (one_lt_inv₀ (by linarith)).2 hv1
    have h4 : v⁻¹ ≤ 3 := (inv_le_comm₀ (by linarith) (by norm_num)).2 (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, by rw [add_sub_cancel, one_div, inv_inv]⟩
  rcases le_or_gt u (-(1 / 3)) with h3 | h3
  · obtain ⟨h4, h5⟩ := h2 (v := -u) (by linarith) (by linarith)
    exact ⟨_, ⟨h4.1, by linarith [h4.2]⟩, (h0 _ h4).trans (by rw [h5, neg_neg])⟩
  rcases le_or_gt (1 / 3) u with h6 | h6
  · obtain ⟨h4, h5⟩ := h2 h6 hu2
    exact ⟨_, ⟨by linarith [h4.2], by linarith [h4.1]⟩, (h1 _ h4).trans h5⟩
  · have h7 := h0 2 ⟨two_pos, le_rfl⟩
    have h8 := h1 2 ⟨two_pos, le_rfl⟩
    norm_num at h7 h8
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (show 2 ≤ ℓ - 2 by linarith)
      (hb.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (show u ∈ Icc (b 2) (b (ℓ - 2)) from ⟨by linarith, by linarith⟩)
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

/-- The time has started. -/
theorem neg_one_lt_lateTime_one : -1 < lateTime 1 := by
  have h1 : StrictMonoOn lateTime (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    contDiff_lateTime.continuous.continuousOn fun t ht => by
      rw [interior_Ici, mem_Ioi] at ht
      rw [(hasDerivAt_lateTime t).deriv]
      exact Real.smoothTransition.pos_of_pos (half_pos ht)
  rw [← lateTime_of_nonpos le_rfl]
  exact h1 self_mem_Ici (mem_Ici.2 zero_le_one) one_pos

/-- The times of the places in the first half of a neck. -/
theorem neck_pos {u : ℝ} (hu : u ∈ Ioo (-1) 0) : 0 < -u⁻¹ - 1 := by
  have h1 := (one_lt_inv₀ (neg_pos.2 hu.2)).2 (by linarith [hu.1])
  rw [inv_neg] at h1
  linarith

/-- Changes of the time in one of the two directions. -/
theorem isLocalDiffeomorphAt_mul {ε : ℝ} (hε : ε * ε = 1) {f : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ f u) (hd : deriv f t ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s => ε * f (ε * s)) (ε * t) := by
  have h1 : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  have h2 : HasDerivAt (fun s => ε * f (ε * s)) (deriv f t) (ε * t) := by
    have h3 : HasDerivAt f (deriv f t) (ε * (ε * t)) :=
      h1.symm ▸ (hf.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have h4 := (h3.comp (ε * t) ((hasDerivAt_id _).const_mul ε)).const_mul ε
    have h5 : ε * (deriv f t * (ε * 1)) = deriv f t := by
      linear_combination deriv f t * hε
    rwa [h5] at h4
  have h3 : ∀ᶠ s in 𝓝 (ε * t), ContDiffAt ℝ ∞ (fun s => ε * f (ε * s)) s := by
    have h4 : Filter.Tendsto (fun s => ε * s) (𝓝 (ε * t)) (𝓝 t) := by
      simpa [h1] using (continuous_const_mul ε).tendsto (ε * t)
    filter_upwards [h4.eventually hf] with s hs
    exact contDiffAt_const.mul (hs.comp s (contDiffAt_const.mul contDiffAt_id))
  exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective h3 h2.hasFDerivAt
    ⟨fun a b h => mul_right_cancel₀ hd h, fun b => ⟨b / deriv f t, div_mul_cancel₀ b hd⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T₁ : MetricFrame I₁ L (n + 1)}
  {T₂ : MetricFrame I₂ R (n + 1)} {K : Type*} {Φ : K → T₁.End J} {Φ' : K → T₂.End J}
  {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice} {a : L → M} {a' : R → M}
  {c : ∀ k, ℝ × (Φ k).Slice → M} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

/-- The ends in the other order. -/
theorem AreOpposite.symm (h : AreOpposite Φ Φ' g) : AreOpposite Φ' Φ fun k => (g k).symm where
  disjoint_left := h.disjoint_right
  disjoint_right := h.disjoint_left
  sign_eq k := by rw [h.sign_eq, neg_neg]
  isIdentification k := (h.isIdentification k).symm

/-- The identifications of the slices are local diffeomorphisms. -/
theorem AreOpposite.isLocalDiffeomorphAt (h : AreOpposite Φ Φ' g) (k : K) (y : (Φ k).Slice) :
    IsLocalDiffeomorphAt J J ∞ (g k) y :=
  isLocalDiffeomorphAt_of_symm_contMDiffOn (g k).toOpenPartialHomeomorph
    (h.isIdentification k).contMDiffOn (h.isIdentification k).contMDiffOn_symm (mem_univ y)

/-- The sign of an end is not zero. -/
theorem MetricFrame.End.sign_ne_zero (e : T₁.End J) : e.sign ≠ 0 := fun h => by
  simpa [h] using e.sign_mul_self

/-- The square of the sign is one. -/
private theorem MetricFrame.End.sign_mul_sign_mul (e : T₁.End J) (t : ℝ) :
    e.sign * (e.sign * t) = t := by
  rw [← mul_assoc, e.sign_mul_self, one_mul]

/-- Changes of the time on an end. -/
theorem MetricFrame.End.isLocalDiffeomorphAt_sign_mul (e : T₁.End J) {f : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ f u) (hd : deriv f t ≠ 0) (y : e.Slice) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      (fun p : ℝ × e.Slice => (e.sign * f (e.sign * p.1), p.2)) (e.sign * t, y) :=
  (isLocalDiffeomorphAt_mul e.sign_mul_self hf hd).prodMap
    ((Diffeomorph.refl J e.Slice ∞).isLocalDiffeomorph y)

/-- The identification of an end is a local diffeomorphism. -/
theorem MetricFrame.End.isLocalDiffeomorphAt_map (e : T₁.End J) {p : ℝ × e.Slice}
    (hp : p ∈ e.map.source) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I₁ ∞ e.map p :=
  isLocalDiffeomorphAt_of_symm_contMDiffOn e.map e.isIdentification.contMDiffOn
    e.isIdentification.contMDiffOn_symm hp

namespace IsJoined

variable (h : IsJoined I Φ Φ' g a a' c)
include h

/-- The two halves in the other order. -/
theorem symm : IsJoined I Φ' Φ (fun k => (g k).symm) a' a
    fun k p => c k (p.1, (g k).symm p.2) where
  toAreOpposite := h.toAreOpposite.symm
  isLocalDiffeomorph_left := h.isLocalDiffeomorph_right
  isLocalDiffeomorph_right := h.isLocalDiffeomorph_left
  injective_left := h.injective_right
  injective_right := h.injective_left
  disjoint := h.disjoint.symm
  isLocalDiffeomorphAt_neck k y := by
    have h1 := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap
      (h.toAreOpposite.symm.isLocalDiffeomorphAt k y)
    exact h1.comp I M (h.isLocalDiffeomorphAt_neck k ((g k).symm y))
  injective_neck := by
    rintro ⟨k, y⟩ ⟨l, z⟩ hyz
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 (h.injective_neck
      (a₁ := ⟨k, (g k).symm y⟩) (a₂ := ⟨l, (g l).symm z⟩) hyz)
    rw [(g k).symm.injective (eq_of_heq h1)]
  compl_eq := by
    rw [union_comm, h.compl_eq]
    exact iUnion_congr fun k => ((g k).symm.surjective.range_comp fun y => c k (0, y)).symm
  neck_left k t y h0 h1 := by
    simpa [h.sign_eq] using h.neck_right k t ((g k).symm y) h0 h1
  neck_right k t y h0 h1 := by
    simpa [h.sign_eq] using h.neck_left k t ((g k).symm y) h0 h1

/-- The ends of the first half lie on the necks. -/
theorem left_map (k : K) {t : ℝ} (ht : 0 < t) (y : (Φ k).Slice) :
    |-(1 / (1 + t))| < 1 ∧
      a ((Φ k).map ((Φ k).sign * t, y)) = c k ((Φ k).sign * -(1 / (1 + t)), y) := by
  have h1 : 0 < 1 / (1 + t) := by positivity
  have h2 : 1 / (1 + t) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h3 := h.neck_left k (1 / (1 + t)) y h1 h2
  rw [one_div_one_div, add_sub_cancel_left, neg_mul, ← mul_neg] at h3
  exact ⟨by rwa [abs_neg, abs_of_pos h1], h3.symm⟩

/-- The part of a neck in the first half. -/
theorem neck_of_neg (k : K) {u : ℝ} (hu : u ∈ Ioo (-1) 0) (y : (Φ k).Slice) :
    c k ((Φ k).sign * u, y) = a ((Φ k).map ((Φ k).sign * (-u⁻¹ - 1), y)) := by
  have h1 := h.neck_left k (-u) y (by linarith [hu.2]) (by linarith [hu.1])
  rwa [neg_mul_neg, one_div, inv_neg] at h1

theorem mem_range_left_of_neg (k : K) {u : ℝ} (hu : u ∈ Ioo (-1) 0) (y : (Φ k).Slice) :
    c k ((Φ k).sign * u, y) ∈ range a :=
  ⟨_, (h.neck_of_neg k hu y).symm⟩

theorem mem_range_right_of_pos (k : K) {u : ℝ} (hu : u ∈ Ioo 0 1) (y : (Φ k).Slice) :
    c k ((Φ k).sign * u, y) ∈ range a' :=
  ⟨_, (h.neck_right k u y hu.1 hu.2).symm⟩

theorem neck_zero_notMem (k : K) (y : (Φ k).Slice) : c k (0, y) ∉ range a ∪ range a' :=
  h.compl_eq.ge (mem_iUnion.2 ⟨k, mem_range_self y⟩)

/-- The points of a neck in the first half. -/
theorem mem_range_left_iff (k : K) {u : ℝ} (hu : |u| < 1) (y : (Φ k).Slice) :
    c k ((Φ k).sign * u, y) ∈ range a ↔ u < 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  refine ⟨fun hc => ?_, fun h0 => h.mem_range_left_of_neg k ⟨h1, h0⟩ y⟩
  by_contra! h0
  rcases h0.eq_or_lt with rfl | h0
  · rw [mul_zero] at hc
    exact h.neck_zero_notMem k y (Or.inl hc)
  · exact disjoint_left.1 h.disjoint hc (h.mem_range_right_of_pos k ⟨h0, h2⟩ y)

/-- The points of the ends have one place there. -/
theorem map_injective {k l : K} {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') {y : (Φ k).Slice}
    {z : (Φ l).Slice} (he : (Φ k).map ((Φ k).sign * t, y) = (Φ l).map ((Φ l).sign * t', z)) :
    (⟨k, y⟩ : Σ k, (Φ k).Slice) = ⟨l, z⟩ ∧ t = t' := by
  have h1 := ((Φ k).mem_source_sign_mul y).2 ht
  have h2 := ((Φ l).mem_source_sign_mul z).2 ht'
  obtain rfl : k = l := by
    by_contra hkl
    exact disjoint_left.1 (h.disjoint_left hkl) ((Φ k).map.map_source h1)
      (he ▸ (Φ l).map.map_source h2)
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((Φ k).map.injOn h1 h2 he)
  obtain rfl : y = z := h4
  exact ⟨rfl, mul_left_cancel₀ (Φ k).sign_ne_zero h3⟩

private theorem neck_injective_of_neg {k l : K} {u v : ℝ} (hu : u ∈ Ioo (-1) 0)
    (hv : v ∈ Ioo (-1) 0) {y : (Φ k).Slice} {z : (Φ l).Slice}
    (he : c k ((Φ k).sign * u, y) = c l ((Φ l).sign * v, z)) :
    (⟨k, y⟩ : Σ k, (Φ k).Slice) = ⟨l, z⟩ ∧ u = v := by
  rw [h.neck_of_neg k hu, h.neck_of_neg l hv] at he
  obtain ⟨h1, h2⟩ := h.map_injective (neck_pos hu) (neck_pos hv) (h.injective_left he)
  exact ⟨h1, inv_injective (by linarith)⟩

/-- **Different places of the necks are different points.** -/
theorem neck_injective {k l : K} {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) {y : (Φ k).Slice}
    {z : (Φ l).Slice} (he : c k ((Φ k).sign * u, y) = c l ((Φ l).sign * v, z)) :
    (⟨k, y⟩ : Σ k, (Φ k).Slice) = ⟨l, z⟩ ∧ u = v := by
  have h1 := h.mem_range_left_iff k hu y
  have h2 := h.symm.mem_range_left_iff k (u := -u) (by rwa [abs_neg]) (g k y)
  have h3 := h.symm.mem_range_left_iff l (u := -v) (by rwa [abs_neg]) (g l z)
  simp only [h.sign_eq, neg_mul_neg, Homeomorph.symm_apply_apply, neg_lt_zero] at h2 h3
  rw [he, h.mem_range_left_iff l hv] at h1
  rw [he, h3] at h2
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · exact h.neck_injective_of_neg ⟨hu1, hu0⟩ ⟨hv1, h1.2 hu0⟩ he
  · obtain rfl : v = 0 := le_antisymm (not_lt.1 fun h => (h2.1 h).false)
      (not_lt.1 fun h => (h1.1 h).false)
    rw [mul_zero, mul_zero] at he
    exact ⟨h.injective_neck he, rfl⟩
  · have hv0 := h2.2 hu0
    obtain ⟨h4, h5⟩ := h.symm.neck_injective_of_neg (k := k) (l := l) (u := -u) (v := -v)
      (y := g k y) (z := g l z) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by simpa [h.sign_eq] using he)
    obtain ⟨rfl, h6⟩ := Sigma.mk.inj_iff.1 h4
    rw [(g k).injective (eq_of_heq h6)]
    exact ⟨rfl, neg_injective h5⟩

private theorem isLocalDiffeomorphAt_neck_of_neg (k : K) {u : ℝ} (hu : u ∈ Ioo (-1) 0)
    (y : (Φ k).Slice) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ (c k) ((Φ k).sign * u, y) := by
  have h1 : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ (fun v : ℝ => -v⁻¹ - 1) v := by
    filter_upwards [isOpen_ne.mem_nhds hu.2.ne] with v hv
    exact ((contDiffAt_id.inv hv).neg).sub contDiffAt_const
  have h2 : deriv (fun v : ℝ => -v⁻¹ - 1) u ≠ 0 := by
    rw [((hasDerivAt_inv hu.2.ne).fun_neg.sub_const 1).deriv, neg_neg]
    exact inv_ne_zero (pow_ne_zero 2 hu.2.ne)
  have h3 := ((Φ k).isLocalDiffeomorphAt_sign_mul h1 h2 y).comp I₁ L
    ((Φ k).isLocalDiffeomorphAt_map (by
      rw [(Φ k).sign_mul_sign_mul]
      exact ((Φ k).mem_source_sign_mul y).2 (neck_pos hu)))
  refine (h3.comp I M (h.isLocalDiffeomorph_left _)).congr_of_eventuallyEq ?_
  have h4 : Filter.Tendsto (fun p : ℝ × (Φ k).Slice => (Φ k).sign * p.1) (𝓝 ((Φ k).sign * u, y))
      (𝓝 u) := by
    have h5 : Continuous fun p : ℝ × (Φ k).Slice => (Φ k).sign * p.1 := by fun_prop
    simpa [(Φ k).sign_mul_sign_mul] using h5.tendsto ((Φ k).sign * u, y)
  filter_upwards [h4.eventually (isOpen_Ioo.mem_nhds hu)] with p hp
  have h5 := h.neck_of_neg k hp p.2
  rwa [(Φ k).sign_mul_sign_mul] at h5

/-- **The necks are local diffeomorphisms.** -/
theorem isLocalDiffeomorphAt_neck_of_abs_lt (k : K) {u : ℝ} (hu : |u| < 1) (y : (Φ k).Slice) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ (c k) ((Φ k).sign * u, y) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · exact h.isLocalDiffeomorphAt_neck_of_neg k ⟨h1, h0⟩ y
  · rw [mul_zero]
    exact h.isLocalDiffeomorphAt_neck k y
  · have h3 := h.symm.isLocalDiffeomorphAt_neck_of_neg k (u := -u)
      ⟨by linarith, by linarith⟩ (g k y)
    rw [h.sign_eq, neg_mul_neg] at h3
    have h4 := (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph ((Φ k).sign * u)).prodMap
      (h.toAreOpposite.isLocalDiffeomorphAt k y)).comp I M h3
    refine h4.congr_of_eventuallyEq (.of_forall fun p => ?_)
    show c k p = c k (p.1, (g k).symm (g k p.2))
    rw [Homeomorph.symm_apply_apply]

/-- The points of the first half off the ends are not on the necks. -/
theorem neck_ne_left (k : K) {u : ℝ} (hu : |u| < 1) (y : (Φ k).Slice) {x : L}
    (hx : x ∉ ⋃ k, (Φ k).map.target) : c k ((Φ k).sign * u, y) ≠ a x := fun he => by
  have h1 : u ∈ Ioo (-1) 0 := ⟨(abs_lt.1 hu).1, (h.mem_range_left_iff k hu y).1 ⟨x, he.symm⟩⟩
  rw [h.neck_of_neg k h1] at he
  exact hx (mem_iUnion.2 ⟨k, h.injective_left he ▸ (Φ k).map.map_source
    (((Φ k).mem_source_sign_mul y).2 (neck_pos h1))⟩)

open scoped Classical in
/-- The map of the first half, with its ends along the necks at the places `b t`. -/
private def halfMap (Φ : K → T₁.End J) (a : L → M) (c : ∀ k, ℝ × (Φ k).Slice → M) (b : ℝ → ℝ)
    (x : L) : M :=
  if hx : ∃ k, x ∈ (Φ k).map.target then
    c hx.choose ((Φ hx.choose).sign * b ((Φ hx.choose).sign * ((Φ hx.choose).map.symm x).1),
      ((Φ hx.choose).map.symm x).2)
  else a x

private theorem halfMap_map (b : ℝ → ℝ) (k : K) {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) :
    halfMap Φ a c b ((Φ k).map p) = c k ((Φ k).sign * b ((Φ k).sign * p.1), p.2) := by
  have hx : ∃ l, (Φ k).map p ∈ (Φ l).map.target := ⟨k, (Φ k).map.map_source hp⟩
  have hl : hx.choose = k := by
    by_contra hl
    exact disjoint_left.1 (h.disjoint_left hl) hx.choose_spec ((Φ k).map.map_source hp)
  rw [halfMap, dif_pos hx]
  generalize hx.choose = l at hl
  subst hl
  rw [(Φ l).map.left_inv hp]

/-- **The first half of a long neck.** -/
private theorem exists_half [Nonempty L] (hs : IsEndTime Φ s) (hr : 0 < r) {b : ℝ → ℝ}
    (hb : ∀ t ∈ Ioo 0 (2 * r + 3), |b t| < 1 ∧ ContDiffAt ℝ ∞ b t ∧ 0 < deriv b t)
    (hb' : ∀ t ∈ Ioc 0 2, b t = -(1 / (1 + t))) :
    ∃ j : OpenPartialHomeomorph L M, j.source = {x | s x < 2 * r} ∧
      ContMDiffOn I₁ I ∞ j j.source ∧ ContMDiffOn I I₁ ∞ j.symm j.target ∧
      (∀ x ∉ ⋃ k, (Φ k).map.target, j x = a x) ∧
      ∀ k t y, 0 < t → j ((Φ k).map ((Φ k).sign * t, y)) = c k ((Φ k).sign * b t, y) := by
  have h1 (x : L) (hx : x ∉ ⋃ k, (Φ k).map.target) : halfMap Φ a c b x = a x :=
    dif_neg fun hx' => hx (mem_iUnion.2 hx')
  have h2 (k : K) (t : ℝ) (y : (Φ k).Slice) (ht : 0 < t) :
      halfMap Φ a c b ((Φ k).map ((Φ k).sign * t, y)) = c k ((Φ k).sign * b t, y) := by
    rw [h.halfMap_map b k (((Φ k).mem_source_sign_mul y).2 ht), (Φ k).sign_mul_sign_mul]
  have h4 (k : K) {t : ℝ} (ht : 0 < t) (y : (Φ k).Slice) :
      s ((Φ k).map ((Φ k).sign * t, y)) < 2 * r ↔ t < 2 * r + 3 := by
    rw [hs.apply_map_sign_mul k ht, lateTime_lt_iff (by linarith)]
    constructor <;> intro h <;> linarith
  have hU : IsOpen {x | s x < 2 * r} := isOpen_lt hs.contMDiff.continuous continuous_const
  have hm : StrictMonoOn b (Ioo 0 (2 * r + 3)) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (hb t ht).2.1.continuousAt.continuousWithinAt) fun t ht =>
      (hb t (interior_subset ht)).2.2
  have hinj : InjOn (halfMap Φ a c b) {x | s x < 2 * r} := by
    intro x hx x' hx' he
    by_cases hxe : x ∈ ⋃ k, (Φ k).map.target <;> by_cases hxe' : x' ∈ ⋃ k, (Φ k).map.target
    · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
      obtain ⟨l, t', ht', z, rfl⟩ := exists_map_sign_mul_eq hxe'
      have ht1 := (h4 k ht y).1 hx
      have ht1' := (h4 l ht' z).1 hx'
      rw [h2 k t y ht, h2 l t' z ht'] at he
      obtain ⟨h6, h7⟩ := h.neck_injective (hb t ⟨ht, ht1⟩).1 (hb t' ⟨ht', ht1'⟩).1 he
      obtain ⟨rfl, h8⟩ := Sigma.mk.inj_iff.1 h6
      rw [eq_of_heq h8, hm.injOn ⟨ht, ht1⟩ ⟨ht', ht1'⟩ h7]
    · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
      rw [h2 k t y ht, h1 x' hxe'] at he
      exact absurd he (h.neck_ne_left k (hb t ⟨ht, (h4 k ht y).1 hx⟩).1 y hxe')
    · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe'
      rw [h2 k t y ht, h1 x hxe] at he
      exact absurd he.symm (h.neck_ne_left k (hb t ⟨ht, (h4 k ht y).1 hx'⟩).1 y hxe)
    · rw [h1 x hxe, h1 x' hxe'] at he
      exact h.injective_left he
  have hloc (x : L) (hx : x ∈ {x | s x < 2 * r}) :
      IsLocalDiffeomorphAt I₁ I ∞ (halfMap Φ a c b) x := by
    by_cases hxe : x ∈ ⋃ k, (Φ k).map.target
    · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
      have ht1 : t ∈ Ioo 0 (2 * r + 3) := ⟨ht, (h4 k ht y).1 hx⟩
      have hp := ((Φ k).mem_source_sign_mul y).2 ht
      have h5 : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ b u := by
        filter_upwards [isOpen_Ioo.mem_nhds ht1] with u hu using (hb u hu).2.1
      have h6 := ((Φ k).isLocalDiffeomorphAt_sign_mul h5 (hb t ht1).2.2.ne' y).comp I M
        (h.isLocalDiffeomorphAt_neck_of_abs_lt k (u := b ((Φ k).sign * ((Φ k).sign * t))) (by
          rw [(Φ k).sign_mul_sign_mul]
          exact (hb t ht1).1) y)
      have h7 : IsLocalDiffeomorphAt I₁ (𝓘(ℝ, ℝ).prod J) ∞ (Φ k).map.symm
          ((Φ k).map ((Φ k).sign * t, y)) :=
        isLocalDiffeomorphAt_of_symm_contMDiffOn (Φ k).map.symm
          (Φ k).isIdentification.contMDiffOn_symm
          (by simpa using (Φ k).isIdentification.contMDiffOn) ((Φ k).map.map_source hp)
      refine (h7.comp I M (by rwa [(Φ k).map.left_inv hp])).congr_of_eventuallyEq ?_
      filter_upwards [(Φ k).map.open_target.mem_nhds ((Φ k).map.map_source hp)] with z hz
      have h8 := h.halfMap_map b k ((Φ k).map.map_target hz)
      rwa [(Φ k).map.right_inv hz] at h8
    · refine (h.isLocalDiffeomorph_left x).congr_of_eventuallyEq ?_
      have h5 : s x < lateTime 1 := (hs.eq_neg_one x hxe).trans_lt neg_one_lt_lateTime_one
      filter_upwards [(isOpen_lt hs.contMDiff.continuous continuous_const).mem_nhds h5] with z hz
      by_cases hze : z ∈ ⋃ k, (Φ k).map.target
      · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hze
        have h6 : lateTime (t - 1) < lateTime 1 := (hs.apply_map_sign_mul k ht y).symm.trans_lt hz
        have h7 := monotone_lateTime.reflect_lt h6
        rw [h2 k t y ht, hb' t ⟨ht, by linarith⟩, (h.left_map k ht y).2]
      · exact h1 z hze
  obtain ⟨j, hj, -, hj', hj1, hj2⟩ := exists_openPartialHomeomorph_of_injOn hU hinj hloc
  exact ⟨j, hj, hj1, hj2, by simpa [hj'] using h1, by simpa [hj'] using h2⟩

/-- Each point lies off the ends of one half or on a neck. -/
theorem exists_eq {ℓ : ℝ} (hℓ : 4 < ℓ) {b : ℝ → ℝ} (hb : ContinuousOn b (Ioo 0 ℓ))
    (hb0 : ∀ t ∈ Ioc 0 2, b t = -(1 / (1 + t))) (hb1 : ∀ t ∈ Ioc 0 2, b (ℓ - t) = 1 / (1 + t))
    (p : M) : (∃ x ∉ ⋃ k, (Φ k).map.target, a x = p) ∨ (∃ x ∉ ⋃ k, (Φ' k).map.target, a' x = p) ∨
      ∃ k, ∃ t ∈ Ioo 0 ℓ, ∃ y, c k ((Φ k).sign * b t, y) = p := by
  have h1 (k : K) {u : ℝ} (hu : |u| < 1) (y : (Φ k).Slice) (he : c k ((Φ k).sign * u, y) = p) :
      ∃ k, ∃ t ∈ Ioo 0 ℓ, ∃ y, c k ((Φ k).sign * b t, y) = p := by
    obtain ⟨t, ht, rfl⟩ := exists_place_eq hℓ hb hb0 hb1 hu
    exact ⟨k, t, ht, y, he⟩
  by_cases hp : p ∈ range a ∪ range a'
  · rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hx : x ∈ ⋃ k, (Φ k).map.target
      · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hx
        obtain ⟨h2, h3⟩ := h.left_map k ht y
        exact .inr (.inr (h1 k h2 y h3.symm))
      · exact .inl ⟨x, hx, rfl⟩
    · by_cases hx : x ∈ ⋃ k, (Φ' k).map.target
      · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hx
        obtain ⟨h2, h3⟩ := h.symm.left_map k ht y
        refine .inr (.inr (h1 k (by rwa [abs_neg] at h2) ((g k).symm y) (Eq.trans ?_ h3.symm)))
        rw [h.sign_eq, neg_mul_neg]
      · exact .inr (.inl ⟨x, hx, rfl⟩)
  · obtain ⟨k, y, rfl⟩ := mem_iUnion.1 (h.compl_eq.le hp)
    exact .inr (.inr (h1 k (u := 0) (by simp) y (by rw [mul_zero])))

variable [IsManifold I ∞ M]

/-- Necks of every length on one manifold, with given places on them. -/
theorem exists_longNeck_of_neckPlace [Nonempty L] [Nonempty R] (hs : IsEndTime Φ s)
    (hs' : IsEndTime Φ' s') (hr : 0 < r) {b : ℝ → ℝ}
    (hb : ∀ t ∈ Ioo 0 (2 * r + 6), |b t| < 1 ∧ ContDiffAt ℝ ∞ b t ∧ 0 < deriv b t)
    (hb0 : ∀ t ∈ Ioc 0 2, b t = -(1 / (1 + t)))
    (hb1 : ∀ t ∈ Ioc 0 2, b (2 * r + 6 - t) = 1 / (1 + t)) :
    ∃ (j : OpenPartialHomeomorph L M) (j' : OpenPartialHomeomorph R M)
      (hj : T₁.IsUnion I T₂ j j'), IsStretched Φ Φ' g a a' c r j j' b ∧
        ∃ X : LongNeck T₁ s T₂ s' hj.union r, X.left = j ∧ X.right = j' := by
  obtain ⟨j, hj, hj1, hj2, hja, hjc⟩ := h.exists_half hs hr (b := b)
    (fun t ht => hb t ⟨ht.1, by linarith [ht.2]⟩) hb0
  obtain ⟨j', hj', hj1', hj2', hja', hjc'⟩ := h.symm.exists_half hs' hr
    (b := fun t => -b (2 * r + 6 - t)) (fun t ht => by
      obtain ⟨h1, h2, h3⟩ := hb (2 * r + 6 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨by rwa [abs_neg], (h2.comp t (contDiffAt_const.sub contDiffAt_id)).neg, ?_⟩
      have h4 := ((h2.differentiableAt (by simp)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_sub (2 * r + 6))).fun_neg
      rw [mul_neg, mul_one, neg_neg] at h4
      exact h4.deriv.ge.trans_lt' h3) fun t ht => by rw [hb1 t ht]
  have hm : StrictMonoOn b (Ioo 0 (2 * r + 6)) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (hb t ht).2.1.continuousAt.continuousWithinAt) fun t ht =>
      (hb t (interior_subset ht)).2.2
  have hs0 (k : K) {t : ℝ} (ht : 0 < t) (y : (Φ k).Slice) :
      (Φ k).map ((Φ k).sign * t, y) ∈ j.source ↔ t < 2 * r + 3 := by
    rw [hj]
    show s _ < _ ↔ _
    rw [hs.apply_map_sign_mul k ht, lateTime_lt_iff (by linarith)]
    constructor <;> intro h <;> linarith
  have hs0' (k : K) {t : ℝ} (ht : 0 < t) (y : (Φ' k).Slice) :
      (Φ' k).map ((Φ' k).sign * t, y) ∈ j'.source ↔ t < 2 * r + 3 := by
    rw [hj']
    show s' _ < _ ↔ _
    rw [hs'.apply_map_sign_mul k ht, lateTime_lt_iff (by linarith)]
    constructor <;> intro h <;> linarith
  have hce {x : L} (hx : x ∉ ⋃ k, (Φ k).map.target) : x ∈ j.source := by
    rw [hj]
    exact (hs.eq_neg_one x hx).trans_lt (by linarith)
  have hce' {x : R} (hx : x ∉ ⋃ k, (Φ' k).map.target) : x ∈ j'.source := by
    rw [hj']
    exact (hs'.eq_neg_one x hx).trans_lt (by linarith)
  have hjc'' (k : K) {t : ℝ} (ht : t < 2 * r + 6) (y : (Φ k).Slice) :
      j' ((Φ' k).map ((Φ' k).sign * (2 * r + 6 - t), g k y)) = c k ((Φ k).sign * b t, y) := by
    rw [hjc' k _ _ (by linarith), sub_sub_cancel, h.sign_eq, neg_mul_neg,
      Homeomorph.symm_apply_apply]
  have st : IsStretched Φ Φ' g a a' c r j j' b := by
    refine ⟨fun x hx => ⟨hce hx, hja x hx⟩, fun x hx => ⟨hce' hx, hja' x hx⟩, fun t ht =>
      (hb t ht).1, fun k t y ht => ⟨(hs0 k ht.1 y).2 ht.2, hjc k t y ht.1⟩, fun k t y ht => ?_,
        fun x hx => ?_⟩
    · have h1 : (Φ k).sign * (t - (2 * r + 6)) = (Φ' k).sign * (2 * r + 6 - t) := by
        rw [h.sign_eq]
        ring
      rw [h1]
      exact ⟨(hs0' k (by linarith [ht.2]) _).2 (by linarith [ht.1]), hjc'' k ht.2 y⟩
    · obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨x', hx', he⟩ : ∃ x' ∈ j'.source, j' x' = j x :=
        ⟨j'.symm (j x), j'.map_target hx2, j'.right_inv hx2⟩
      by_cases hxe' : x' ∈ ⋃ k, (Φ' k).map.target
      · obtain ⟨l, t', ht', y', rfl⟩ := exists_map_sign_mul_eq hxe'
        have ht1 := (hs0' l ht' y').1 hx'
        have h1 := hjc'' l (t := 2 * r + 6 - t') (by linarith) ((g l).symm y')
        rw [sub_sub_cancel, Homeomorph.apply_symm_apply, he] at h1
        have h2 := (hb (2 * r + 6 - t') ⟨by linarith, by linarith⟩).1
        by_cases hxe : x ∈ ⋃ k, (Φ k).map.target
        · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
          have ht2 := (hs0 k ht y).1 hx1
          rw [hjc k t y ht] at h1
          have h3 := hm.injOn ⟨ht, by linarith⟩ ⟨by linarith, by linarith⟩
            (h.neck_injective (hb t ⟨ht, by linarith⟩).1 h2 h1).2
          exact ⟨k, t, ⟨by linarith, ht2⟩, y, rfl⟩
        · rw [hja x hxe] at h1
          exact absurd h1.symm (h.neck_ne_left l h2 _ hxe)
      · rw [hja' x' hxe'] at he
        by_cases hxe : x ∈ ⋃ k, (Φ k).map.target
        · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
          have ht2 := (hs0 k ht y).1 hx1
          have h2 := (hb t ⟨ht, by linarith⟩).1
          have h3 := h.symm.neck_ne_left k (u := -b t) (by rwa [abs_neg]) (g k y) hxe'
          rw [h.sign_eq, neg_mul_neg, Homeomorph.symm_apply_apply, he, hjc k t y ht] at h3
          exact absurd rfl h3
        · rw [hja x hxe] at he
          exact absurd (mem_range_self x) (disjoint_right.1 h.disjoint ⟨x', he⟩)
  have hcov : j.target ∪ j'.target = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨k, t, ht, y, rfl⟩ := h.exists_eq (by linarith)
      (fun t ht => (hb t ht).2.1.continuousAt.continuousWithinAt) hb0 hb1 p
    · rw [← hja x hx]
      exact Or.inl (j.map_source (hce hx))
    · rw [← hja' x hx]
      exact Or.inr (j'.map_source (hce' hx))
    · rcases lt_or_ge t (2 * r + 3) with h1 | h1
      · rw [← hjc k t y ht.1]
        exact Or.inl (j.map_source ((hs0 k ht.1 y).2 h1))
      · rw [← hjc'' k ht.2 y]
        exact Or.inr (j'.map_source ((hs0' k (by linarith [ht.2]) _).2 (by linarith)))
  obtain ⟨hU, h1⟩ := st.exists_longNeck h.toAreOpposite hs hs' hr hj hj' hj1 hj2 hj1' hj2' hcov
  exact ⟨j, j', hU, st, h1⟩

/-- **Necks of every length on one manifold.** -/
theorem exists_longNeck [Nonempty L] [Nonempty R] (hs : IsEndTime Φ s) (hs' : IsEndTime Φ' s')
    (hr : 0 < r) : ∃ (j : OpenPartialHomeomorph L M) (j' : OpenPartialHomeomorph R M)
      (hj : T₁.IsUnion I T₂ j j') (b : ℝ → ℝ), IsStretched Φ Φ' g a a' c r j j' b ∧
        ∃ X : LongNeck T₁ s T₂ s' hj.union r, X.left = j ∧ X.right = j' := by
  obtain ⟨b, hb, hb0, hb1⟩ := exists_neckPlace (ℓ := 2 * r + 6) (T := 2) (by linarith)
  obtain ⟨j, j', hj, h1⟩ := h.exists_longNeck_of_neckPlace hs hs' hr hb hb0 hb1
  exact ⟨j, j', hj, b, h1⟩

variable {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M} {b : ℝ → ℝ}
  (st : IsStretched Φ Φ' g a a' c r j j' b) (hr : 0 < r)
include st hr

omit [IsManifold I ∞ M] in
/-- Near the points off the ends the first half is as it was. -/
theorem eventuallyEq_left (hs : IsEndTime Φ s) (hb : ∀ t ∈ Ioc 0 2, b t = -(1 / (1 + t))) {x : L}
    (hx : x ∉ ⋃ k, (Φ k).map.target) : j =ᶠ[𝓝 x] a := by
  have h1 : s x < lateTime 1 := (hs.eq_neg_one x hx).trans_lt neg_one_lt_lateTime_one
  filter_upwards [(isOpen_lt hs.contMDiff.continuous continuous_const).mem_nhds h1] with z hz
  by_cases hze : z ∈ ⋃ k, (Φ k).map.target
  · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hze
    have h2 := monotone_lateTime.reflect_lt ((hs.apply_map_sign_mul k ht y).symm.trans_lt hz)
    rw [(st.apply_map_left k t y ⟨ht, by linarith⟩).2, hb t ⟨ht, by linarith⟩,
      (h.left_map k ht y).2]
  · exact (st.apply_left z hze).2

omit [IsManifold I ∞ M] in
/-- Near the points off the ends the second half is as it was. -/
theorem eventuallyEq_right (hs' : IsEndTime Φ' s')
    (hb : ∀ t ∈ Ioc 0 2, b (2 * r + 6 - t) = 1 / (1 + t)) {x : R}
    (hx : x ∉ ⋃ k, (Φ' k).map.target) : j' =ᶠ[𝓝 x] a' := by
  have h1 : s' x < lateTime 1 := (hs'.eq_neg_one x hx).trans_lt neg_one_lt_lateTime_one
  filter_upwards [(isOpen_lt hs'.contMDiff.continuous continuous_const).mem_nhds h1] with z hz
  by_cases hze : z ∈ ⋃ k, (Φ' k).map.target
  · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hze
    have h2 := monotone_lateTime.reflect_lt ((hs'.apply_map_sign_mul k ht y).symm.trans_lt hz)
    have h3 := (st.apply_map_right k (2 * r + 6 - t) ((g k).symm y)
      ⟨by linarith, by linarith⟩).2
    rw [hb t ⟨ht, by linarith⟩, (g k).apply_symm_apply] at h3
    rw [(h.symm.left_map k ht y).2, h.sign_eq, neg_mul_neg, ← h3]
    congr 3
    ring
  · exact (st.apply_right z hze).2

end IsJoined

end FurtherProofs.InstantonKnot
