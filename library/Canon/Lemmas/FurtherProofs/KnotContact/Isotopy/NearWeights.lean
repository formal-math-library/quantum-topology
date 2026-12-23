/-
Weights of cobordisms near the trivial one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearLifts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearTrivial

/-!
# Weights of cobordisms near the trivial one

The energy of curves in a cobordism is measured with a weight: near the zero section it is that of
the lower end, far out that of the upper end, up to a factor. Cobordisms that tend to the trivial
one have weights with factors that tend to one, and these weights tend to that of the trivial
cobordism, at all scales.

Between the ends the weight is `(1 + ε * g r) / r`, with a function `g` that grows and a small
number `ε`; as a function of the length `r` of a covector, and, further out, of that of its image.
For each `ε` the energies are positive as soon as the cobordism is near enough to the trivial one,
so `ε` may tend to zero.

## Main results

* `KnotContact.IsNearTrivial.exists_weight`: the weights.
-/

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness

/-- A smooth function that is zero up to `1`, constant from `4` on, and grows between. -/
theorem exists_growth : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t ≤ 1, g t = 0) ∧
    (∀ t, 4 ≤ t → g t = 3) ∧ (∀ t, 0 ≤ g t ∧ 0 ≤ deriv g t) ∧
      ∀ t, 1 < t → t < 4 → 0 < deriv g t := by
  obtain ⟨F, hF, hF1, hF2, hF'⟩ := exists_profile (A := fun _ => 0) (B := fun t => t - 1)
    (show (1 : ℝ) < 2 by norm_num) contDiff_const (by fun_prop) fun t ht => sub_nonneg.2 ht.1
  obtain ⟨G, hG, hG1, hG2, hG'⟩ := exists_profile (A := F) (B := fun _ => 3)
    (show (3 : ℝ) < 4 by norm_num) hF contDiff_const fun t ht => by
      rw [hF2 t (by linarith [ht.1])]
      linarith [ht.2]
  have hd (t : ℝ) : deriv (fun t : ℝ => t - 1) t = 1 := by simp
  have hF'' (t : ℝ) : 0 ≤ deriv F t ∧ (1 < t → 0 < deriv F t) := by
    obtain ⟨h1, h2, -⟩ := (hF' t).2 (by simp) (by simp)
    exact ⟨h1, fun ht => h2 ht (by simp)⟩
  have hG'' (t : ℝ) : 0 ≤ deriv G t ∧ (t < 4 → 0 < deriv F t → 0 < deriv G t) := by
    obtain ⟨h1, -, h2⟩ := (hG' t).2 (hF'' t).1 (by simp)
    exact ⟨h1, h2⟩
  have h1 (t : ℝ) (ht : t ≤ 1) : G t = 0 := (hG1 t (by linarith)).trans (hF1 t ht)
  refine ⟨G, hG, h1, hG2, fun t => ⟨?_, (hG'' t).1⟩, fun t ht ht' => (hG'' t).2 ht' ((hF'' t).2 ht)⟩
  have h2 := monotone_of_deriv_nonneg (hG.differentiable (by simp)) fun t => (hG'' t).1
  exact (h1 _ (min_le_right t 1)).ge.trans (h2 (min_le_left t 1))

/-- The weight as a function of a number `ε` and the lengths `r` and `r'` of a covector and of its
image, seen at the scale `s`. -/
def nearWeight (g : ℝ → ℝ) (s : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition (s * y.2.1 - 2)) * ((1 + y.1 * g (s * y.2.1)) * y.2.1⁻¹) +
    Real.smoothTransition (s * y.2.1 - 2) * ((1 + y.1 * g (s * y.2.2)) * y.2.2⁻¹)

variable {g : ℝ → ℝ} {s ε r r' : ℝ}

/-- Near the lower end the weight is a function of the length of the covector. -/
theorem nearWeight_of_le (h : s * r ≤ 2) :
    nearWeight g s (ε, r, r') = (1 + ε * g (s * r)) * r⁻¹ := by
  simp [nearWeight, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- Near the upper end the weight is a function of the length of the image. -/
theorem nearWeight_of_ge (h : 3 ≤ s * r) :
    nearWeight g s (ε, r, r') = (1 + ε * g (s * r')) * r'⁻¹ := by
  simp [nearWeight, Real.smoothTransition.one_of_one_le (show 1 ≤ s * r - 2 by linarith)]

/-- The weight of a covector whose image has the same length. -/
theorem nearWeight_self : nearWeight g s (ε, r, r) = (1 + ε * g (s * r)) * r⁻¹ := by
  simp only [nearWeight]
  ring

/-- Multiplication of the lengths by a number changes the scale of the weight. -/
theorem nearWeight_scale (hs : s ≠ 0) :
    s * nearWeight g 1 (ε, s * r, s * r') = nearWeight g s (ε, r, r') := by
  simp only [nearWeight, one_mul, mul_inv]
  field_simp

/-- The weight is a smooth function of the scale, the number and the two lengths. -/
theorem contDiffOn_nearWeight (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => nearWeight g y.1 y.2)
      (univ ×ˢ {y | y.2.1 ≠ 0 ∧ y.2.2 ≠ 0}) := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => Real.smoothTransition (y.1 * y.2.2.1 - 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => 1 + y.2.1 * g (y.1 * y.2.2.1) := by fun_prop
  have h3 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => 1 + y.2.1 * g (y.1 * y.2.2.2) := by fun_prop
  exact ((contDiff_const.sub h1).contDiffOn.mul (h2.contDiffOn.mul
    (contDiff_snd.snd.fst.contDiffOn.inv fun y hy => hy.2.1))).add (h1.contDiffOn.mul
      (h3.contDiffOn.mul (contDiff_snd.snd.snd.contDiffOn.inv fun y hy => hy.2.2)))

/-- For arguments in an interval and a function that is constant up to `1` and from `4` on, all
scales may be replaced by those in an interval. -/
theorem apply_clamp {α : Type*} {h : ℝ → α} {c d : α} (h0 : ∀ t ≤ 1, h t = c)
    (h1 : ∀ t, 4 ≤ t → h t = d) {a b : ℝ} (ha : 0 < a) (hr : r ∈ Icc a b) :
    h (max b⁻¹ (min s (4 / a)) * r) = h (s * r) := by
  have hr0 : 0 < r := ha.trans_le hr.1
  have hb : 0 < b := hr0.trans_le hr.2
  have h2 : b⁻¹ * r ≤ 1 := (inv_mul_le_one₀ hb).2 hr.2
  have h3 : 4 ≤ 4 / a * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hr.1 (by norm_num)
  rcases le_total s (4 / a) with h4 | h4
  · rw [min_eq_left h4]
    rcases le_total b⁻¹ s with h5 | h5
    · rw [max_eq_right h5]
    · rw [max_eq_left h5, h0 _ h2, h0 _ ((mul_le_mul_of_nonneg_right h5 hr0.le).trans h2)]
  · rw [min_eq_right h4, h1 _ (h3.trans (mul_le_mul_of_nonneg_right h4 hr0.le)),
      h1 _ (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0.le))]

/-- For lengths in an interval all scales of the weight may be replaced by those in an interval. -/
theorem nearWeight_clamp (h0 : ∀ t ≤ 1, g t = 0) (h1 : ∀ t, 4 ≤ t → g t = 3) {a b : ℝ}
    (ha : 0 < a) (hr : r ∈ Icc a b) (hr' : r' ∈ Icc a b) :
    nearWeight g (max b⁻¹ (min s (4 / a))) (ε, r, r') = nearWeight g s (ε, r, r') := by
  have h2 := apply_clamp (s := s) (h := fun t => Real.smoothTransition (t - 2)) (c := 0) (d := 1)
    (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun t ht => Real.smoothTransition.one_of_one_le (by linarith)) ha hr
  simp only [nearWeight, apply_clamp h0 h1 ha hr, apply_clamp h0 h1 ha hr', h2]

variable {K K' : ℕ → SpaceKnot} {p p' : ℕ → Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} {R : ℝ}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)}

/-- The weights at scales in a compact set converge, if these do not matter in the limit. -/
theorem IsNearTrivial.isSmoothLimit_nearWeight (h : IsNearTrivial C R J₀) (hg : ContDiff ℝ ∞ g)
    {ε s : ℕ → ℝ} {ε₀ : ℝ} (hε : Tendsto ε atTop (𝓝 ε₀)) {Q : Set ℝ} (hQ : IsCompact Q)
    (hs : ∀ n, s n ∈ Q) {A : Set Phase} (hA : IsOpen A) (hA' : A ⊆ punctured) {w : Phase → ℝ}
    (hw : ∀ t ∈ Q, ∀ x ∈ A, nearWeight g t (ε₀, ‖x.2‖, ‖x.2‖) = w x) :
    IsSmoothLimit A (fun n x =>
      nearWeight g (s n) (ε n, ‖x.2‖, ‖(cotangentLift (C n).map x).2‖)) w := by
  have h1 : IsSmoothLimit A (fun n (_ : Phase) => ε n) fun _ => ε₀ :=
    ⟨hA, fun _ => contDiffOn_const, contDiffOn_const, tendstoSmoothlyOn_family
      (P := fun t _ => t) isOpen_univ hA contDiff_fst.contDiffOn (mem_univ ε₀) hε⟩
  have h2 : ContDiffOn ℝ ∞ (fun x : Phase => ‖x.2‖) punctured := fun x hx =>
    (contDiffAt_snd.norm ℝ hx).contDiffWithinAt
  have h3 : IsSmoothLimit A (fun n => cotangentLift (C n).map) id :=
    ⟨hA, fun n => (contDiff_cotangentLift _).contDiffOn, contDiff_id.contDiffOn,
      (tendstoSmoothlyOn_cotangentLift h.tendsto_map).mono (subset_univ _)⟩
  have h4 := h1.prodMk ((IsSmoothLimit.const hA (h2.mono hA')).prodMk
    ((IsSmoothLimit.const isOpen_punctured h2).comp h3
      (fun n x hx => cotangentLift_snd_ne_zero (C n).map (hA' hx)) fun x hx => hA' hx))
  exact h4.comp_param isOpen_univ ((isOpen_ne.preimage (by fun_prop)).inter
    (isOpen_ne.preimage (by fun_prop))) (contDiffOn_nearWeight hg) hQ (subset_univ _)
      (fun n x hx => ⟨norm_ne_zero_iff.2 (hA' hx),
        norm_ne_zero_iff.2 (cotangentLift_snd_ne_zero (C n).map (hA' hx))⟩)
      (fun x hx => ⟨norm_ne_zero_iff.2 (hA' hx), norm_ne_zero_iff.2 (hA' hx)⟩) hs hw

/-- The energies of vectors for targets that converge. -/
theorem tendsto_area {T : ℕ → Target} {T' : Target} (h : TendstoTarget T T')
    (hT : ContDiffOn ℝ ∞ T'.acs punctured) (hT' : ContDiffOn ℝ ∞ T'.weight punctured) {x : Phase}
    (hx : x ∈ punctured) (v : Phase) : Tendsto (fun y : ℕ × Phase × Phase =>
      (T y.1).area y.2.1 y.2.2 ((T y.1).acs y.2.1 y.2.2)) (atTop ×ˢ 𝓝 (x, v))
        (𝓝 (T'.area x v (T'.acs x v))) := by
  have h1 : Tendsto (fun y : ℕ × Phase × Phase => (y.1, y.2.1)) (atTop ×ˢ 𝓝 (x, v))
      (atTop ×ˢ 𝓝 x) := tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
  obtain ⟨h2, h3⟩ := h.tendsto_weight hT' hx
  have hx' : Tendsto (fun y : ℕ × Phase × Phase => y.2.1) (atTop ×ˢ 𝓝 (x, v)) (𝓝 x) :=
    (continuous_fst.tendsto _).comp tendsto_snd
  have hv : Tendsto (fun y : ℕ × Phase × Phase => y.2.2) (atTop ×ˢ 𝓝 (x, v)) (𝓝 v) :=
    (continuous_snd.tendsto _).comp tendsto_snd
  have h4 : Tendsto (fun y : ℕ × Phase × Phase => (T y.1).acs y.2.1 y.2.2) (atTop ×ˢ 𝓝 (x, v))
      (𝓝 (T'.acs x v)) := ((continuous_fst.clm_apply continuous_snd).tendsto (T'.acs x, v)).comp
    (((h.tendsto_acs hT hx).comp h1).prodMk_nhds hv)
  have h5 {w : ℕ × Phase × Phase → Phase} {w' : Phase} (hw : Tendsto w (atTop ×ˢ 𝓝 (x, v)) (𝓝 w')) :
      Tendsto (fun y => fderiv ℝ (T y.1).weight y.2.1 (w y)) (atTop ×ˢ 𝓝 (x, v))
        (𝓝 (fderiv ℝ T'.weight x w')) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto (fderiv ℝ T'.weight x, w')).comp
      ((h3.comp h1).prodMk_nhds hw)
  exact (((h5 hv).mul (hx'.snd_nhds.inner h4.fst_nhds)).sub
    ((h5 h4).mul (hx'.snd_nhds.inner hv.fst_nhds))).add ((h2.comp h1).mul
      ((hv.snd_nhds.inner h4.fst_nhds).sub (h4.snd_nhds.inner hv.fst_nhds)))

/-- The area form is homogeneous of degree two. -/
theorem Compactness.Target.area_smul (T : Target) (x v w : Phase) (c : ℝ) :
    T.area x (c • v) (c • w) = c ^ 2 * T.area x v w := by
  simp only [Target.area, liouvillePairing, map_smul, Prod.smul_fst, Prod.smul_snd,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

/-- Far away the structures are those of the lower ends. -/
theorem IsNearTrivial.acs_eq_of_le (h : IsNearTrivial C R J₀) {n : ℕ} (hJ : IsCylindrical (J n))
    {x : Phase} (hx : x.2 ≠ 0) (hxR : R ≤ ‖x.1‖) : (C n).acs x = J n x := by
  have hr : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine ContinuousLinearMap.ext fun v => ?_
  have hy : ‖‖x.2‖⁻¹ • x.2‖ = 1 := norm_smul_inv_norm hx
  have hy' : ‖x.2‖⁻¹ • x.2 ≠ 0 := norm_ne_zero_iff.1 (hy ▸ one_ne_zero)
  have h1 := hJ.apply_scale (x.1, ‖x.2‖⁻¹ • x.2) ‖x.2‖ hy' (norm_pos_iff.2 hx)
    (v.1, ‖x.2‖⁻¹ • v.2)
  rw [← h.lower n (x.1, ‖x.2‖⁻¹ • x.2) hy' (by simp only [hy]; norm_num),
    (h.far n (x.1, ‖x.2‖⁻¹ • x.2) hy' hxR).2] at h1
  simp only [smul_smul, mul_inv_cancel₀ hr, one_smul, hy, inv_one, one_mul, smul_neg] at h1
  exact ((h.far n x hx hxR).2 v).trans h1.symm

/-- For small changes the energies are positive between the ends. -/
theorem IsNearTrivial.eventually_area_pos (h : IsNearTrivial C R J₀) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ t, 0 ≤ g t ∧ 0 ≤ deriv g t) (hg1 : ∀ t, 1 < t → t < 4 → 0 < deriv g t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Phase, x.2 ≠ 0 → ∀ v,
      0 ≤ Target.area ⟨(C n).acs, fun x =>
        nearWeight g 1 (ε, ‖x.2‖, ‖(cotangentLift (C n).map x).2‖)⟩ x v ((C n).acs x v) ∧
          (1 < ‖x.2‖ → ‖(cotangentLift (C n).map x).2‖ < 4 → v ≠ 0 → 0 < Target.area ⟨(C n).acs,
            fun x => nearWeight g 1 (ε, ‖x.2‖, ‖(cotangentLift (C n).map x).2‖)⟩ x v
              ((C n).acs x v)) := by
  set F : ℝ → ℝ := fun t => 1 + ε * g t
  have hF : ContDiff ℝ ∞ F := by fun_prop
  have hF0 (t : ℝ) : 0 < F t := by
    have := mul_nonneg hε.le (hg0 t).1
    positivity
  have hF' (t : ℝ) : deriv F t = ε * deriv g t := by
    simp [F, deriv_const_mul _ (hg.differentiable (by simp) t)]
  have hF1 (t : ℝ) : 0 ≤ deriv F t ∧ (1 < t → t < 4 → 0 < deriv F t) := by
    rw [hF']
    exact ⟨mul_nonneg hε.le (hg0 t).2, fun h1 h2 => mul_pos hε (hg1 t h1 h2)⟩
  have hd := hF.differentiable (by simp)
  set T : ℕ → Target := fun n =>
    ⟨(C n).acs, fun x => nearWeight g 1 (ε, ‖x.2‖, ‖(cotangentLift (C n).map x).2‖)⟩
  have hT (n : ℕ) (x : Phase) : (T n).weight x =
    nearWeight g 1 (ε, ‖x.2‖, ‖(cotangentLift (C n).map x).2‖) := rfl
  set T' : Target := ⟨J₀, fun x => F ‖x.2‖ * ‖x.2‖⁻¹⟩
  have hw := h.isSmoothLimit_nearWeight hg (ε := fun _ => ε) tendsto_const_nhds (Q := {1})
    isCompact_singleton (fun _ => rfl) isOpen_punctured subset_rfl (w := T'.weight)
    fun t ht x _ => by rw [mem_singleton_iff.1 ht, nearWeight_self, one_mul]
  have hlim : TendstoTarget T T' := by
    have h1 := h.tendsto_acs (fun _ => 1) fun _ => one_pos
    have h2 : fibreScaling 1 = .id ℝ Phase := ContinuousLinearMap.ext fun v => by
      simp [fibreScaling]
    simp only [inv_one, h2, scaleFibre, one_smul] at h1
    exact ⟨h1, hw.tendsto⟩
  -- the part between the ends that moves is compact
  have hK : IsCompact ((closedBall (0 : Space) R ×ˢ (closedBall (0 : Space) 3 ∩ {q | 2 ≤ ‖q‖})) ×ˢ
      sphere (0 : Phase) 1) :=
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm))).prod (isCompact_sphere _ _)
  have hKpos := eventually_forall_of_isCompact hK
    (p := fun n y => 0 < (T n).area y.1 y.2 ((T n).acs y.1 y.2)) fun y hy => by
      have h1 : 2 ≤ ‖y.1.2‖ := hy.1.2.2
      have h2 : y.1.2 ≠ 0 := norm_pos_iff.1 (by linarith)
      have h3 : ‖y.1.2‖ ≤ 3 := mem_closedBall_zero_iff.1 hy.1.2.1
      exact ((tendsto_area hlim hJ₀.contDiffOn hw.contDiffOn_lim h2 y.2).mono_left
        (prod_mono le_rfl nhdsWithin_le_nhds)).eventually_const_lt (area_radial_pos hJ₀ h2 (hd _)
          (hF0 _) ((hF1 _).2 (by linarith) (by linarith)) (ne_zero_of_mem_unit_sphere ⟨y.2, hy.2⟩))
  obtain ⟨e, he⟩ := exists_ne (0 : Space)
  filter_upwards [hKpos, eventually_norm_cotangentLift (fun n q hq => (h.far n (q, e) he hq).1)
    h.tendsto_map (show (3 / 4 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 4 / 3 by norm_num)]
    with n hn hn' x hx v
  have hrad (h1 : (T n).weight =ᶠ[𝓝 x] fun y => F ‖y.2‖ * ‖y.2‖⁻¹) (h2 : (C n).acs x = J n x)
      (h3 : ‖x.2‖ < 4) : 0 ≤ (T n).area x v ((C n).acs x v) ∧ (1 < ‖x.2‖ →
        ‖(cotangentLift (C n).map x).2‖ < 4 → v ≠ 0 → 0 < (T n).area x v ((C n).acs x v)) := by
    rw [Target.area_congr (T := ⟨(C n).acs, fun y => F ‖y.2‖ * ‖y.2‖⁻¹⟩) h1, h2]
    exact ⟨area_radial_nonneg (hJ n) hx (hd _) (hF0 _) (hF1 _).1 v, fun h4 _ hv =>
      area_radial_pos (hJ n) hx (hd _) (hF0 _) ((hF1 _).2 h4 h3) hv⟩
  rcases lt_or_ge ‖x.2‖ 2 with h1 | h1
  · refine hrad ?_ (h.lower n x hx h1.le) (by linarith)
    filter_upwards [continuous_snd.norm.continuousAt.eventually (gt_mem_nhds h1)] with y hy
    rw [hT, nearWeight_of_le (show 1 * ‖y.2‖ ≤ 2 by linarith), one_mul]
  rcases lt_or_ge 3 ‖x.2‖ with h2 | h2
  · have h3 : (T n).weight =ᶠ[𝓝 x] fun y =>
        F ‖(cotangentLift (C n).map y).2‖ * ‖(cotangentLift (C n).map y).2‖⁻¹ := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds h2)] with y hy
      rw [hT, nearWeight_of_ge (show 3 ≤ 1 * ‖y.2‖ by linarith), one_mul]
    obtain ⟨h4, h5⟩ := area_radial_pullBack (J' := (C n).acs) (hJ' n) (C n).map hx h3 (hd _) (hF0 _)
      (hF1 _).1 v
    rw [h.upper n x h2.le]
    exact ⟨h4, fun _ h6 => h5 ((hF1 _).2 (by linarith [(hn' x hx).1]) h6)⟩
  rcases lt_or_ge R ‖x.1‖ with h3 | h3
  · refine hrad ?_ (h.acs_eq_of_le (hJ n) hx h3.le) (by linarith)
    have h4 : (C n).map =ᶠ[𝓝 x.1] id := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h3)] with q hq using
        (h.far n (q, e) he hq.le).1
    filter_upwards [cotangentLift_eventuallyEq h4] with y hy
    rw [hT, hy, id, nearWeight_self, one_mul]
  · have h4 (hv : v ≠ 0) : 0 < (T n).area x v ((C n).acs x v) := by
      have h5 := hn (x, ‖v‖⁻¹ • v) ⟨⟨mem_closedBall_zero_iff.2 h3, mem_closedBall_zero_iff.2 h2,
        h1⟩, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv)⟩
      rw [map_smul, Target.area_smul] at h5
      exact (pos_iff_pos_of_mul_pos h5).1 (by positivity)
    refine ⟨?_, fun _ _ => h4⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp [Target.area, liouvillePairing]
    · exact (h4 hv).le

/-- Smooth convergence near each point, to maps that are the given ones in the end. -/
theorem tendstoSmoothlyOn_of_locally {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → E → F} {f₀ : E → F} {D : Set E}
    (h : ∀ x ∈ D, ∃ (O : Set E) (f' : ℕ → E → F), x ∈ O ∧ IsSmoothLimit O f' f₀ ∧
      ∀ᶠ n in atTop, EqOn (f n) (f' n) O) : TendstoSmoothlyOn univ D f f₀ := by
  intro k U hU x hx
  obtain ⟨O, f', hxO, h1, h2⟩ := h x hx.1
  obtain ⟨t, ht, h3⟩ := h1.tendsto k U hU x ⟨hxO, mem_univ x⟩
  rw [inter_univ, h1.isOpen.nhdsWithin_eq hxO] at ht
  refine ⟨t ∩ O, mem_nhdsWithin_of_mem_nhds (inter_mem ht (h1.isOpen.mem_nhds hxO)), ?_⟩
  filter_upwards [h2, h3] with n h2 h3 y hy
  have h4 := ((h2.eventuallyEq_of_mem (h1.isOpen.mem_nhds hy.2)).iteratedFDeriv ℝ k).eq_of_nhds
  have h5 := h3 y hy.1
  simp only [iteratedFDerivWithin_univ] at h5 ⊢
  rwa [h4]

/-- A diagonal sequence. -/
theorem exists_tendsto_diagonal {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, P (k n) n := by
  choose M hM using fun k => eventually_atTop.1 (h k)
  refine ⟨fun n => Nat.findGreatest (fun k => M k ≤ n) n, tendsto_atTop.2 fun K => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (M K)] with n h1 h2 using
      Nat.le_findGreatest h1 h2
  · filter_upwards [eventually_ge_atTop (M 0)] with n hn using
      hM _ _ (Nat.findGreatest_spec (P := fun k => M k ≤ n) (Nat.zero_le n) hn)

/-- **Weights of cobordisms near the trivial one**, with factors that tend to one. -/
theorem IsNearTrivial.exists_weight (h : IsNearTrivial C R J₀) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀) :
    ∃ (f : ℕ → Phase → ℝ) (κ : ℕ → ℝ), Tendsto κ atTop (𝓝 1) ∧
      (∀ᶠ n in atTop, ∃ A₀ A₁, Target.IsTwoEnded ⟨(C n).acs, f n⟩ ⟨J n, fun x => ‖x.2‖⁻¹⟩
        (Target.pullBack ⟨J' n, fun x => ‖x.2‖⁻¹⟩ (C n).map (κ n)) A₀ A₁) ∧
      ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget
        (fun n => Target.scale ⟨(C n).acs, f n⟩ (s n)) ⟨J₀, fun x => ‖x.2‖⁻¹⟩ := by
  obtain ⟨g, hg, hg0, hg4, hgd, hg1⟩ := exists_growth
  obtain ⟨k, hk, hpos⟩ := exists_tendsto_diagonal fun k => h.eventually_area_pos hJ hJ' hJ₀ hg hgd
    hg1 (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  have hε := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  obtain ⟨e, he⟩ := exists_ne (0 : Space)
  have hlen := eventually_norm_cotangentLift (fun n q hq => (h.far n (q, e) he hq).1)
    h.tendsto_map (show (3 / 4 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 4 / 3 by norm_num)
  have hw := h.isSmoothLimit_nearWeight hg hε (Q := {1}) isCompact_singleton (fun _ => rfl)
    isOpen_punctured subset_rfl (w := fun x => ‖x.2‖⁻¹) fun t _ x _ => by simp [nearWeight_self]
  have hψ (n : ℕ) {x : Phase} (hx : 4 < ‖(cotangentLift (C n).map x).2‖) : x.2 ≠ 0 := fun h0 => by
    rw [cotangentLift, h0, map_zero, norm_zero] at hx
    linarith
  refine ⟨fun n x => nearWeight g 1 (1 / ((k n : ℝ) + 1), ‖x.2‖, ‖(cotangentLift (C n).map x).2‖),
    fun n => 1 + 1 / ((k n : ℝ) + 1) * 3, by simpa using (hε.mul_const 3).const_add 1, ?_,
    fun s hs => ⟨h.tendsto_acs s hs, tendstoSmoothlyOn_of_locally fun x₀ hx₀ => ?_⟩⟩
  · filter_upwards [hpos, hlen] with n hn hn'
    refine ⟨_, _, isTwoEnded_of_lengths (C n) one_pos (hw.contDiffOn n) (b := 4)
      (fun x hx => h.ratio_eq n ▸ (C n).lift_lt x hx) (fun x hx h1 => ⟨h.lower n x hx (by linarith),
        ?_⟩) (fun x hx => ⟨(C n).upper x (h.ratio_eq n ▸ hx.le), ?_⟩) hn⟩
    · rw [nearWeight_of_le (show 1 * ‖x.2‖ ≤ 2 by linarith), hg0 _ (by linarith), mul_zero,
        add_zero, one_mul]
    · have h1 := (hn' x (hψ n hx)).2
      rw [nearWeight_of_ge (show 3 ≤ 1 * ‖x.2‖ by linarith), hg4 _ (by linarith)]
  · have hr : 0 < ‖x₀.2‖ := norm_pos_iff.2 hx₀
    obtain ⟨a, ha⟩ : ∃ a, a = ‖x₀.2‖ / 4 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = 3 * ‖x₀.2‖ := ⟨_, rfl⟩
    refine ⟨(fun x => ‖x.2‖) ⁻¹' Ioo (‖x₀.2‖ / 2) (2 * ‖x₀.2‖), fun n x =>
      nearWeight g (max b⁻¹ (min (s n) (4 / a)))
        (1 / ((k n : ℝ) + 1), ‖x.2‖, ‖(cotangentLift (C n).map x).2‖), ⟨by linarith, by linarith⟩,
      h.isSmoothLimit_nearWeight hg hε (Q := Icc b⁻¹ (max b⁻¹ (4 / a))) isCompact_Icc
        (fun n => ⟨le_max_left _ _, max_le_max le_rfl (min_le_right _ _)⟩)
        (isOpen_Ioo.preimage continuous_snd.norm)
        (fun x hx => norm_pos_iff.1 ((half_pos hr).trans hx.1))
        fun t _ x _ => by simp [nearWeight_self], ?_⟩
    filter_upwards [hlen] with n hn x hx
    obtain ⟨h1, h2⟩ := hn x (norm_pos_iff.1 ((half_pos hr).trans hx.1))
    obtain ⟨h3 : ‖x₀.2‖ / 2 < ‖x.2‖, h4 : ‖x.2‖ < 2 * ‖x₀.2‖⟩ := hx
    change s n * nearWeight g 1 (_, ‖s n • x.2‖,
      ‖(cotangentLift (C n).map (scaleFibre (s n) x)).2‖) = _
    rw [cotangentLift_scaleFibre, scaleFibre, norm_smul, norm_smul, Real.norm_of_nonneg (hs n).le,
      nearWeight_scale (hs n).ne']
    exact (nearWeight_clamp hg0 hg4 (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).symm

end KnotContact

end
