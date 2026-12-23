/-
The maps of the saddles between resolutions are those of growing regions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.GrowthLaws
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.ShownResolutions
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Curve

/-!
# Saddles between resolutions as growing regions

In a chart of a 3-manifold a link lies over the zeros of a function on a plane, which grows or
shrinks.  The speed does not matter for the map of the surface which results.  So the map of a
saddle between two resolutions of a diagram is that of a growing region, up to sign.

## Main results

* `FurtherProofs.SingularCube.LinkGroups.IsMap.exists_isGrowth`: the speed of a growth does not
  matter.
* `FurtherProofs.SingularCube.SaddleCube.IsShownBy.exists_isGrowth`: the saddles.
-/

open Set Filter Function Manifold Metric Diagram SingularInstanton
open scoped ContDiff Manifold Topology
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- A function goes from `f` to `f'` with a speed that vanishes only at the ends.  Then its zeros
are simple. -/
private theorem fderiv_growth_ne_zero {f f' : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {t : ℝ} {z : ℂ} (hs : f z = 0 → fderiv ℝ f z ≠ 0)
    (hs' : f' z = 0 → fderiv ℝ f' z ≠ 0) (hff' : f z = f' z → fderiv ℝ f z = fderiv ℝ f' z)
    (hct : deriv c t = 0 → c t = 0 ∨ c t = 1) (hz : f z + c t * (f' z - f z) = 0) :
    fderiv ℝ (fun p : ℝ × ℂ => f p.2 + c p.1 * (f' p.2 - f p.2)) (t, z) ≠ 0 := by
  intro h0
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => f p.2 + c p.1 * (f' p.2 - f p.2))
      (0 : ℝ × ℂ →L[ℝ] ℝ) (t, z) := h0 ▸ (((hf.comp contDiff_snd).add ((hc.comp contDiff_fst).mul
        ((hf'.comp contDiff_snd).sub (hf.comp contDiff_snd)))).differentiable (by simp)
          (t, z)).hasFDerivAt
  have hd := (hf.differentiable (by simp) z).hasFDerivAt
  have hd' := (hf'.differentiable (by simp) z).hasFDerivAt
  have h2 : fderiv ℝ f z + c t • (fderiv ℝ f' z - fderiv ℝ f z) = 0 :=
    (hd.add ((hd'.sub hd).const_mul _)).unique (h1.comp z (hasFDerivAt_prodMk_right t z))
  have h3 : deriv c t * (f' z - f z) = 0 := by
    have h4 := h1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    exact (((hc.differentiable (by simp) t).hasDerivAt.mul_const (f' z - f z)).const_add
      (f z)).unique h4
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rcases hct h4 with h5 | h5
    · exact hs (by simpa [h5] using hz) (by simpa [h5] using h2)
    · exact hs' (by simpa [h5] using hz) (by simpa [h5] using h2)
  · refine hs (by simpa [h4] using hz) ?_
    rwa [hff' (sub_eq_zero.1 h4).symm, sub_self, smul_zero, add_zero,
      ← hff' (sub_eq_zero.1 h4).symm] at h2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {U L₀ : Set Y} {T : LinkGroups U L₀} {κ : ℂ × ℝ → Y} {L L' : Set Y}

/-- **The speed of a growth** does not matter: here the function goes from `f` to `f'` in the time
`c`. -/
theorem LinkGroups.IsMap.exists_isGrowth (hκ : IsChartOff U κ) {f f' : ℂ → ℝ}
    (h : IsChange κ f f' L L') (hff' : f ≤ f' ∨ f' ≤ f) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcm : Monotone c) (hc01 : ∀ t, deriv c t = 0 → c t = 0 ∨ c t = 1) {a b s s' : ℝ} (has : a < s)
    (hsb : s' < b) (hcs : ∀ t ≤ s, c t = 0) (hcs' : ∀ t, s' ≤ t → c t = 1) {D : Set (ℝ × Y)}
    (hD : ∀ t ∈ Icc a b, ∀ q, (t, κ q) ∈ D ↔ f q.1 + c t * (f' q.1 - f q.1) = 0 ∧ q.2 = 0)
    (hDL : ∀ t ∈ Icc a b, ∀ y ∉ range κ, (t, y) ∈ D ↔ y ∈ L) {m : T.Group L →+ T.Group L'}
    (hm : T.IsMap D a b L L' m) :
    ∃ n, T.IsGrowth κ L L' n ∧ ∃ s : ℤˣ, ∀ x, m x = s • n x := by
  have hab := (T.isSurface hm).lt
  have hS := Real.smoothTransition.contDiff (n := ⊤)
  have hSd (u : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u :=
    (hS.differentiable (by simp) u).hasDerivAt
  have hSm (u : ℝ) : 0 ≤ deriv Real.smoothTransition u :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hcf := h.contDiff
  have hcf' := h.contDiff'
  obtain ⟨n, hn⟩ := T.exists_isMap (h.isSurface hκ hff' (T.isSurface hm).isSubmanifoldAt_left
    fun y => (T.isSurface hm).mem_left_iff)
  refine ⟨n, ⟨f, f', h, hff', hn⟩, ?_⟩
  -- the surface of the change between the same times
  set k := 3 / (b - a)
  set l := -1 - k * a
  have hk : 0 < k := div_pos three_pos (sub_pos.2 hab)
  have hka : k * a + l = -1 := by simp [l]
  have hkb : k * b + l = 2 := by
    have h1 : k * (b - a) = 3 := div_mul_cancel₀ _ (sub_pos.2 hab).ne'
    simp only [l]
    linarith
  obtain ⟨n', hn'⟩ := T.exists_isMap (IsSurface.comp_time (a := a) (b := b) (d := l) hk
    (by rw [hka, hkb]; exact T.isSurface hn))
  obtain ⟨u, hu⟩ := T.exists_eq_of_time (τ := fun t => k * t + l) (by fun_prop)
    (fun t => by simpa using hk) hn' (by rw [hka, hkb]; exact hn) fun t _ y => Iff.rfl
  -- the path of the speeds
  set r := min s ((2 * a + b) / 3)
  set r' := max s' ((a + 2 * b) / 3)
  have har : a < r := lt_min has (by linarith)
  have hrb : r' < b := max_lt hsb (by linarith)
  have hrr : r < r' := (min_le_right _ _).trans_lt ((by linarith : (2 * a + b) / 3 <
    (a + 2 * b) / 3).trans_le (le_max_right _ _))
  let d (t : ℝ) : ℝ := Real.smoothTransition ((t - r) / (r' - r))
  let e (t : ℝ) : ℝ := Real.smoothTransition (k * t + l)
  let w (s t : ℝ) : ℝ := (1 - s) ^ 2 * c t + 2 * s * (1 - s) * d t + s ^ 2 * e t
  have hdr (t : ℝ) : HasDerivAt (fun t => (t - r) / (r' - r)) (1 / (r' - r)) t :=
    ((hasDerivAt_id t).sub_const r).div_const _
  have hrr' : 0 < r' - r := sub_pos.2 hrr
  have hw0 {s t : ℝ} (ht : t ≤ r) : w s t = 0 := by
    have h1 : c t = 0 := hcs t (ht.trans (min_le_left _ _))
    have h2 : d t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hrr'.le)
    have h3 : e t = 0 := Real.smoothTransition.zero_of_nonpos (by
      have h4 := mul_le_mul_of_nonneg_left (ht.trans (min_le_right _ _)) hk.le
      linarith)
    simp only [w, h1, h2, h3, mul_zero, add_zero]
  have hw1 {s t : ℝ} (ht : r' ≤ t) : w s t = 1 := by
    have h1 : c t = 1 := hcs' t ((le_max_left _ _).trans ht)
    have h2 : d t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hrr').2 (sub_le_sub_right ht r))
    have h3 : e t = 1 := Real.smoothTransition.one_of_one_le (by
      have h4 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht) hk.le
      linarith)
    simp only [w, h1, h2, h3]
    ring
  have hw {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h0 : deriv (w s) t = 0) : w s t = 0 ∨ w s t = 1 := by
    rcases le_or_gt t r with h1 | h1
    · exact .inl (hw0 h1)
    rcases le_or_gt r' t with h2 | h2
    · exact .inr (hw1 h2)
    have hd := (hSd ((t - r) / (r' - r))).comp t (hdr t)
    have he := (hSd (k * t + l)).comp t (((hasDerivAt_id t).const_mul k).add_const l)
    have h3 := ((((hc.differentiable (by simp) t).hasDerivAt.const_mul ((1 - s) ^ 2)).add
      (hd.const_mul (2 * s * (1 - s)))).add (he.const_mul (s ^ 2))).deriv.symm.trans h0
    have h4 : 0 < deriv Real.smoothTransition ((t - r) / (r' - r)) * (1 / (r' - r)) :=
      mul_pos (FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos
        (div_pos (sub_pos.2 h1) hrr') ((div_lt_one hrr').2 (by linarith))) (one_div_pos.2 hrr')
    have h5 := hcm.deriv_nonneg (x := t)
    have h6 := mul_nonneg (hSm (k * t + l)) hk.le
    obtain ⟨hs0, hs1⟩ := hs
    have h7 : s * (1 - s) = 0 := by
      have h8 := mul_nonneg (sq_nonneg (1 - s)) h5
      have h9 := mul_nonneg (sq_nonneg s) h6
      have h10 := mul_nonneg hs0 (sub_nonneg.2 hs1)
      by_contra h11
      have h12 := mul_pos (h10.lt_of_ne' h11) h4
      simp only [mul_one] at h3
      linarith
    rcases mul_eq_zero.1 h7 with rfl | h8
    · have h9 : w 0 = c := funext fun t => by simp [w]
      rw [h9] at h0 ⊢
      exact hc01 t h0
    · obtain rfl : s = 1 := (sub_eq_zero.1 h8).symm
      have h9 : w 1 = e := funext fun t => by simp [w]
      rw [h9]
      refine smoothTransition_eq_zero_or_one ?_
      have h10 : deriv Real.smoothTransition (k * t + l) * k = 0 := by simpa using h3
      exact (mul_eq_zero.1 h10).resolve_right hk.ne'
  have hcd : ContDiff ℝ ∞ d := hS.comp (by fun_prop)
  have hce : ContDiff ℝ ∞ e := hS.comp (by fun_prop)
  have hcw : ContDiff ℝ ∞ (uncurry w) := by
    have h1 : uncurry w = fun p : ℝ × ℝ => (1 - p.1) ^ 2 * c p.2 + 2 * p.1 * (1 - p.1) * d p.2 +
      p.1 ^ 2 * e p.2 := rfl
    rw [h1]
    fun_prop
  obtain ⟨K, hK, hfK⟩ := mem_cocompact.1 h.eventuallyEq
  have hv : ∃ v : ℤˣ, ∀ x, n' x = v • m x := by
    refine T.exists_eq_of_family hκ (F := fun s p => f p.2 + w s p.1 * (f' p.2 - f p.2)) ?_
      (fun s hs p _ hp => fderiv_growth_ne_zero hcf hcf' ?_ h.fderiv_ne_zero h.fderiv_ne_zero'
        (h.fderiv_eq hff') (hw hs) hp)
      (isCompact_Icc.prod hK) (prod_mono (Icc_subset_Ioo har hrb) (subset_univ _))
      (fun s hs p hp => ?_) (fun t ht q => ?_) (fun t ht q => ?_) (fun t ht y hy => ?_) hm hn'
    · exact (hcf.comp (contDiff_snd.comp contDiff_snd)).add ((hcw.comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul ((hcf'.comp
          (contDiff_snd.comp contDiff_snd)).sub (hcf.comp (contDiff_snd.comp contDiff_snd))))
    · exact hcw.comp (contDiff_prodMk_right s)
    · rcases lt_or_ge p.1 r with h1 | h1
      · rw [hw0 h1.le, hw0 h1.le]
      rcases lt_or_ge r' p.1 with h2 | h2
      · rw [hw1 h2.le, hw1 h2.le]
      · have h3 : f' p.2 = f p.2 := hfK fun h3 => hp ⟨⟨h1, h2⟩, h3⟩
        rw [h3, sub_self, mul_zero, mul_zero]
    · simpa [w] using hD t ht q
    · simpa [w] using mem_changeSurface_iff hκ.injective
    · exact (hDL t ht y hy).trans (mem_changeSurface_iff_of_notMem hy).symm
  obtain ⟨v, hv⟩ := hv
  refine ⟨u * v, fun x => ?_⟩
  rw [hu, hv, smul_smul u v, smul_smul, Int.units_mul_self, one_smul]

/-- The time of a saddle stands still only at its ends. -/
theorem saddleTime_eq_neg_one_or_one {t : ℝ} (h : deriv saddleTime t = 0) :
    saddleTime t = -1 ∨ saddleTime t = 1 := by
  have key {c : ℝ} (h1 : saddleTime =ᶠ[𝓝 t] fun t =>
      (1 - Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1)) * (2 * t - 1) +
        Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1) * c)
      (h2 : 0 ≤ (2 * t - 1) * (c - (2 * t - 1))) : saddleTime t = c := by
    have h3 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h4 := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (4 * (2 * t - 1) ^ 2 - 1)).hasDerivAt).comp t (((h3.pow 2).const_mul 4).sub_const 1)
    have h5 := (((h4.const_sub 1).mul h3).add (h4.mul_const c)).deriv.symm.trans
      (h1.deriv_eq.symm.trans h)
    have h6 := mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg
      (x := 4 * (2 * t - 1) ^ 2 - 1)) h2
    have h7 : Real.smoothTransition (4 * (2 * t - 1) ^ 2 - 1) = 1 := by
      refine (Real.smoothTransition.le_one _).antisymm ?_
      norm_num at h5
      linarith
    refine h1.self_of_nhds.trans ?_
    simp only [h7]
    ring
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · refine .inl ?_
    rcases le_or_gt t (1 / 8) with h1 | h1
    · exact saddleTime_of_le h1
    · refine key ?_ (by nlinarith)
      filter_upwards [Iio_mem_nhds ht] with r hr
      rw [saddleTime, if_pos (show r < 1 / 2 from hr)]
  · exact absurd (hasDerivAt_saddleTime_half.deriv.symm.trans h) two_ne_zero
  · refine .inr ?_
    rcases le_or_gt (7 / 8) t with h1 | h1
    · exact saddleTime_of_ge h1
    · refine key ?_ (by nlinarith)
      filter_upwards [Ioi_mem_nhds ht] with r hr
      rw [saddleTime, if_neg (not_lt.2 (le_of_lt (show 1 / 2 < r from hr)))]

/-- **The map of a saddle** between two resolutions is that of a growing region, up to sign. -/
theorem SaddleCube.IsShownBy.exists_isGrowth {N : ℕ} {X : SaddleCube N} {P : PD}
    {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {L₀ g b κ}
    (h : X.IsShownBy c w L₀ g b κ) {o : ℂ → ℝ} {V S W}
    (hP : IsPlaneResolution o P V S (fun v => saddlePicture g b (resolutionTime v)) W)
    {U L₁ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {T : LinkGroups U L₁}
    (hκ : IsChartOff U κ) {u : P.Crossing → Fin 2} {i : P.Crossing} (hu : u i = 0) {D} {a a' : ℝ}
    (ha : a < 1 / 8) (ha' : 7 / 8 < a')
    {m : T.Group (X.link (w (raise _ (update u i 1)))).link.carrier →+
      T.Group (X.link (w (raise _ u))).link.carrier}
    (hm : T.IsMap D a a' _ _ m)
    (hD : ∀ t ∈ Icc a a', ∀ y ∉ X.ball (c i) '' closedBall 0 1,
      (t, y) ∈ D ↔ y ∈ (X.link (w (raise _ u))).link.carrier)
    (hD' : ∀ t ∈ Icc a a', ∀ q, ‖q‖ ≤ 1 → ((t, X.ball (c i) q) ∈ D ↔ turnEquation 1 (t, q) = 0)) :
    ∃ n, T.IsGrowth κ _ _ n ∧ ∃ s : ℤˣ, ∀ x, m x = s • n x := by
  have hc := contDiff_saddleTime
  have hch : IsChange κ (saddlePicture g b (resolutionTime (update u i 1)))
      (saddlePicture g b (resolutionTime u)) (X.link (w (raise _ (update u i 1)))).link.carrier
      (X.link (w (raise _ u))).link.carrier :=
  { contDiff := (hP.isPicture _).contDiff
    contDiff' := (hP.isPicture _).contDiff
    fderiv_ne_zero := (hP.isPicture _).fderiv_ne_zero
    fderiv_ne_zero' := (hP.isPicture _).fderiv_ne_zero
    eventuallyEq := (hP.isPicture _).eventuallyEq.trans (hP.isPicture _).eventuallyEq.symm
    mem_iff := h.mem_iff _
    mem_iff' := h.mem_iff _
    mem_iff_mem := fun hy => (h.mem_iff_of_notMem _ hy).trans (h.mem_iff_of_notMem _ hy).symm }
  refine hm.exists_isGrowth hκ hch (hP.le_or_le u i hu) (c := fun t => (saddleTime t + 1) / 2)
    (by fun_prop) (fun s t hst => ?_) (fun t ht => ?_) ha ha' (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht q => ?_) fun t ht y hy => ?_
  · have h1 := monotone_saddleTime hst
    linarith
  · have h1 : deriv saddleTime t / 2 = 0 := by simpa using ht
    rcases saddleTime_eq_neg_one_or_one ((div_eq_zero_iff.1 h1).resolve_right two_ne_zero)
      with h2 | h2
    · exact .inl (by norm_num [h2])
    · exact .inr (by norm_num [h2])
  · simp [saddleTime_of_le ht]
  · simp [saddleTime_of_ge ht]
  · rw [← saddlePicture_update g b hu]
    exact h.mem_iff_of_saddle hκ.injective u i (S := {y | (t, y) ∈ D}) (hD t ht) (hD' t ht) q
  · have h1 {s} (hs : s ∈ Icc a a') (hyb : y ∈ X.ball (c i) '' closedBall 0 1) : (s, y) ∉ D := by
      obtain ⟨q, hq, rfl⟩ := hyb
      have hq := mem_closedBall_zero_iff.1 hq
      have h2 := h.turnEquation_iff (fun _ => s) i (hq.trans one_le_two)
      rw [hD' s hs q hq, h2]
      rintro ⟨z, -, hz⟩
      exact hy ⟨_, hz⟩
    by_cases hyb : y ∈ X.ball (c i) '' closedBall 0 1
    · have h2 := (T.isSurface hm).eventually_left.self_of_nhds y
      exact iff_of_false (h1 ht hyb) fun h3 => h1 (left_mem_Icc.2 (ht.1.trans ht.2)) hyb (h2.2 h3)
    · exact (hD t ht y hyb).trans (hch.mem_iff_mem hy).symm

end FurtherProofs.SingularCube
