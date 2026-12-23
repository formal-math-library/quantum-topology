/-
The trajectories of the Liouville field of the disc with bands near the boundary.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Levels

/-!
# How trajectories leave the disc with bands

Along a trajectory of the Liouville field the height changes its sign at most once, so that the
trajectory leaves the compact part at one point and does not come back.  All but finitely many
points of the boundary are ends of trajectories that come from the centre of the disc.

## Main results

* `FurtherProofs.ContactClass.HasDirection.height_pos`: before the end of a trajectory the height
  is positive.
* `FurtherProofs.ContactClass.HasDirection.exists_lt`: the points just before a point of a
  trajectory.
* `FurtherProofs.ContactClass.HasDirection.notMem_skeleton`: trajectories off the skeleton.
* `FurtherProofs.ContactClass.finite_setOf_height_eq_zero`: the exceptions on the boundary.
-/

open Set Function Filter Complex Topology FarFloer.Contact.BandedDisc ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {B : BandedPlane e Y} {q q' : Y} {y y' v v' : ℝ}

/-- Along a ray the profile changes its sign once. -/
theorem profile_endMap_pos {k : ℕ} {w : ℂ} {t : ℝ} (hwt : w.im < t) (ht : t < 5) (hw0 : 0 < w.im)
    (h0 : 0 ≤ profile d (endMap d k w)) : 0 < profile d (endMap d k ⟨w.re, t⟩) := by
  have hw5 : w.im < 5 := hwt.trans ht
  set s : ℝ := Real.exp (Real.log (5 - t) / 2 - Real.log (5 - w.im) / 2) with hs
  have he : endMap d k ⟨w.re, t⟩ = s • endMap d k w := by
    rw [endMap, endMap, hs, real_smul, ofReal_exp, ← exp_add]
    congr 1
    push_cast
    ring
  have hs1 : s < 1 := by
    rw [hs, Real.exp_lt_one_iff, sub_neg]
    have := Real.log_lt_log (by linarith) (show 5 - t < 5 - w.im by linarith)
    linarith
  have hne : endMap d k w ≠ 0 := exp_ne_zero _
  have h1 := rayProfile_lt (d := d) hne (Real.exp_pos _).le hs1 (by
    rw [normSq_endMap hw5]
    linarith)
  rw [one_smul, ← hs, ← he] at h1
  exact ((nonneg_rayProfile_iff.2 h0).trans_lt h1).trans_le (rayProfile_le _ _)

/-- In an end the profile falls with the distance from the middle. -/
theorem profile_endMap_le (hd : 0 < d) {k : ℕ} {x x' t : ℝ} (ht : t < 5) (hx : |x| ≤ |x'|)
    (hx' : |x'| < π / (2 * d)) :
    profile d (endMap d k ⟨x', t⟩) ≤ profile d (endMap d k ⟨x, t⟩) := by
  have hd' : (0 : ℝ) < 2 * d := by positivity
  have hc : Real.cos (2 * d * x') ≤ Real.cos (2 * d * x) := by
    rw [← Real.cos_abs, ← Real.cos_abs (2 * d * x), abs_mul _ x', abs_mul _ x, abs_of_pos hd']
    rw [lt_div_iff₀ hd'] at hx'
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
      (mul_le_mul_of_nonneg_left hx hd'.le)
  rw [profile, profile, denom, denom, normSq_endMap ht, normSq_endMap ht, lobes_endMap hd ht,
    lobes_endMap hd ht]
  have h5 : 0 < 5 - t := by linarith
  have := expNegInvGlue.nonneg (4 - (5 - t))
  gcongr

/-- **Trajectories leave once**: before a point of the compact part the height is positive. -/
theorem HasDirection.height_pos (h : HasDirection B q y v) (h' : HasDirection B q' y' v')
    (hy : (y : Real.Angle) = y') (hv : v < v') (h0 : 0 ≤ B.height q') : 0 < B.height q := by
  obtain ⟨j, z, hz, hzr, rfl, rfl, rfl⟩ := h
  obtain ⟨k, w, hw, hwr, rfl, rfl, rfl⟩ := h'
  have hwz : w.im < z.im := (exitSize_strictAntiOn.lt_iff_gt hz hw).1 hv
  have h5 : ∀ {z : ℂ} {j}, z.im ∈ Ioo 0 5 → normSq (endMap d j z) < 5 := fun hz => by
    rw [normSq_endMap hz.2]
    linarith [hz.1]
  rw [B.height_disc _ (h5 hw)] at h0
  rw [B.height_disc _ (h5 hz)]
  have h1 := profile_endMap_pos hwz hz.2 hw.1 h0
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hy
  obtain ⟨x, hx, he⟩ : ∃ x, (x = w.re ∨ 0 < d ∧ |x| ≤ |w.re| ∧ |w.re| < π / (2 * d)) ∧
      ∃ m : ℤ, π * j / d + z.re = π * k / d + x + m * (2 * π) := by
    rcases lt_or_ge w.im (1 / 2) with h | h
    · have hd : 0 < d := by
        by_contra! hd
        have := hwr h
        rw [show d = 0 by omega, Nat.cast_zero, mul_zero, div_zero] at this
        exact this.not_ge (abs_nonneg _)
      have hle : ∀ {z : ℂ}, z.im ∈ Ioo 0 5 → |contraction z.im * z.re| ≤ |z.re| := fun hz => by
        rw [abs_mul, abs_of_pos (contraction_pos hz.1 hz.2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (contraction_le_one hz.1 hz.2)
      rcases lt_or_ge z.im (1 / 2) with h' | h'
      · have heq := eq_of_angle_eq (j := j) (k := k) (m := m) ((hle hz).trans_lt (hzr h'))
          ((hle hw).trans_lt (hwr h)) (by linarith)
        refine ⟨z.re, Or.inr ⟨hd, ?_, hwr h⟩, m, by linarith⟩
        have hcz := contraction_pos hz.1 hz.2
        have := congrArg abs heq
        rw [abs_mul, abs_mul, abs_of_pos (contraction_pos hw.1 hw.2), abs_of_pos hcz] at this
        refine le_of_mul_le_mul_left (this.trans_le ?_) hcz
        exact mul_le_mul_of_nonneg_right (monotoneOn_contraction hw hz hwz.le) (abs_nonneg _)
      · rw [contraction_of_le h' hz.2] at hm
        exact ⟨_, Or.inr ⟨hd, hle hw, hwr h⟩, m, by linarith⟩
    · rw [contraction_of_le h hw.2, contraction_of_le (h.trans hwz.le) hz.2] at hm
      exact ⟨w.re, Or.inl rfl, m, by linarith⟩
  rw [(endMap_eq_endMap_iff (w := ⟨x, z.im⟩) hz.2 hz.2).2 ⟨rfl, he⟩]
  rcases hx with rfl | ⟨hd, hx, hx'⟩
  exacts [h1, h1.trans_le (profile_endMap_le hd hz.2 hx hx')]

/-- A complex number that is not zero in the coordinates of an end. -/
theorem endMap_of_eq {k : ℕ} {x : ℝ} {ζ : ℂ} (h0 : ζ ≠ 0)
    (h : ζ = ‖ζ‖ * exp ((π * k / d + x : ℝ) * I)) : endMap d k ⟨x, 5 - normSq ζ⟩ = ζ := by
  rw [endMap, exp_add, sub_sub_cancel, ← ofReal_exp, normSq_eq_norm_sq, Real.log_pow, Nat.cast_two,
    mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (norm_pos_iff.2 h0)]
  exact h.symm

/-- The side of a band to which a point belongs. -/
theorem exists_sideSign_mul_eq (t : ℝ) : ∃ b : Bool, sideSign b * t = |t| := by
  rcases le_total 0 t with h | h
  · exact ⟨true, by simp [sideSign, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sideSign, abs_of_nonpos h]⟩

/-- The direction of a point of a band off its middle. -/
theorem hasDirection_strip {i : Fin d} {z : ℂ} (hz : z ∈ band d) (h0 : z.im ≠ 0) {b : Bool}
    (hb : sideSign b * z.im = |z.im|) : HasDirection B (B.strip i z)
      (π * (e (i, b) : ℕ) / d + contraction |z.im| * (sideSign b * z.re)) (exitSize |z.im|) := by
  have hre : ((sideSign b : ℂ) * z).re = sideSign b * z.re := by simp
  have him : ((sideSign b : ℂ) * z).im = |z.im| := by simpa using hb
  have hm : (sideSign b : ℂ) * z ∈ band d := ⟨by
    rw [hre, abs_mul, abs_sideSign, one_mul]
    exact hz.1, by rw [him, abs_abs]; exact hz.2⟩
  have h1 : 0 < |z.im| := abs_pos.2 h0
  refine ⟨e (i, b), (sideSign b : ℂ) * z, ?_, fun _ => hm.1, ?_, by rw [hre, him], by rw [him]⟩
  · rw [him]
    exact ⟨h1, by linarith [hz.2]⟩
  · rw [B.disc_endMap (i, b) hm (by rwa [him]), ← mul_assoc, ← ofReal_mul, sideSign_mul_self,
      ofReal_one, one_mul]

/-- A point of a trajectory between the bands lies neither on the skeleton nor in the middle of a
band. -/
theorem HasDirection.notMem_skeleton (h : HasDirection B q y v)
    (hy : ∀ k : ℕ, (y : Real.Angle) ≠ (π * k / d : ℝ)) : q ∉ B.skeleton ∪ B.cocores := by
  have hm : ∀ {i : Fin d} {z : ℂ}, z ∈ band d → B.strip i z = q → z.im ≠ 0 := fun hz hq => by
    obtain ⟨j, w, hw, -, hwq, -⟩ := h
    exact ((B.disc_eq_strip_iff _ (by rw [normSq_endMap hw.2]; linarith [hw.1]) _ _ hz).1
      (hwq.trans hq.symm)).1
  rintro ((⟨ζ, ⟨hζ, h0⟩, rfl⟩ | hs) | hs)
  · obtain ⟨j, z, hz, -, hq, -⟩ := id h
    have hζ0 : ζ ≠ 0 := by
      rw [← B.injOn_disc (by rw [mem_ofPred_eq, normSq_endMap hz.2]; linarith [hz.1]) hζ hq]
      exact exp_ne_zero _
    obtain ⟨k, hk⟩ := h0.resolve_left hζ0
    have hd : 0 < d := by have := k.2; omega
    have := normSq_pos.2 hζ0
    refine hy k (h.unique (v' := exitSize (5 - normSq ζ)) ⟨k, ⟨0, 5 - normSq ζ⟩,
      ⟨by simpa using hζ, by simpa using hζ0⟩, fun _ => ?_,
      congrArg B.disc (endMap_of_eq hζ0 (by rwa [add_zero])), by simp, rfl⟩).1
    rw [abs_zero]
    positivity
  · obtain ⟨i, z, ⟨hz, h0⟩, hq⟩ := mem_iUnion.1 hs
    obtain ⟨b, hb⟩ := exists_sideSign_mul_eq z.im
    replace hb := hasDirection_strip (B := B) (i := i) hz (hm hz hq) hb
    rw [h0, mul_zero, mul_zero, add_zero, hq] at hb
    exact hy _ (h.unique hb).1
  · obtain ⟨i, z, ⟨hz, h0⟩, hq⟩ := mem_iUnion.1 hs
    exact hm hz hq h0

/-- A point of the compact part that is not the centre of the disc and lies in the middle of no band
has a direction. -/
theorem exists_hasDirection (h0 : 0 ≤ B.height q) (hq : q ∉ B.cocores) (hq0 : q ≠ B.disc 0) :
    ∃ y v, HasDirection B q y v := by
  rcases B.exists_eq_of_nonneg h0 with ⟨ζ, hζ, rfl⟩ | ⟨i, z, hz, -, rfl⟩
  · have hζ0 : ζ ≠ 0 := fun h => hq0 (h ▸ rfl)
    have := normSq_pos.2 hζ0
    exact ⟨_, _, 0, ⟨ζ.arg, 5 - normSq ζ⟩, ⟨by simp only; linarith, by simpa using hζ0⟩,
      fun h => by simp only at h; linarith, congrArg B.disc (endMap_of_eq hζ0 (by simp)), rfl, rfl⟩
  · obtain ⟨b, hb⟩ := exists_sideSign_mul_eq z.im
    exact ⟨_, _, hasDirection_strip (B := B) (i := i) hz
      (fun h => hq (mem_iUnion.2 ⟨i, z, ⟨hz, h⟩, rfl⟩)) hb⟩

/-- **Almost every trajectory ends between the bands**: the exceptions at the height zero are
finitely many. -/
theorem finite_setOf_height_eq_zero (B : BandedPlane e Y) : {q | B.height q = 0 ∧
    ¬∃ y v, HasDirection B q y v ∧ ∀ k : ℕ, (y : Real.Angle) ≠ (π * k / d : ℝ)}.Finite := by
  have h1 : ∀ k : ℕ, {q | B.height q = 0 ∧ ∃ y v, HasDirection B q y v ∧
      (y : Real.Angle) = (π * k / d : ℝ)}.Subsingleton := by
    rintro k q ⟨hq, y, v, h, hy⟩ q' ⟨hq', y', v', h', hy'⟩
    have hyy := hy.trans hy'.symm
    rcases lt_trichotomy v v' with hv | rfl | hv
    · exact absurd hq (h.height_pos h' hyy hv hq'.ge).ne'
    · exact h.eq h' hyy
    · exact absurd hq' (h'.height_pos h hyy.symm hv hq.ge).ne'
  refine ((finite_iUnion fun i => ((finite_singleton (⟨π / (4 * d), 0⟩ : ℂ)).insert
    ⟨-(π / (4 * d)), 0⟩).image (B.strip i)).union
      ((finite_Iic (2 * d)).biUnion fun k _ => (h1 k).finite)).subset ?_
  rintro q ⟨hq, hex⟩
  by_cases hc : q ∈ B.cocores
  · obtain ⟨i, z, ⟨hz, h0⟩, rfl⟩ := mem_iUnion.1 hc
    rw [B.height_strip i z hz, bandProfile_eq_zero_iff (Fin.pos i) hz.1.le hz.2, h0,
      halfWidth_zero] at hq
    refine Or.inl (mem_iUnion.2 ⟨i, z, ?_, rfl⟩)
    have hpos : 0 ≤ π / (4 * d) := by positivity
    rcases eq_or_eq_neg_of_abs_eq hq with h | h
    · exact Or.inr (Complex.ext h h0)
    · exact Or.inl (Complex.ext h h0)
  · obtain ⟨y, v, h⟩ := exists_hasDirection hq.ge hc fun h => by
      rw [h, B.height_disc 0 (by simp)] at hq
      exact ((rayProfile_zero_pos d).trans_le (rayProfile_le d 0)).ne' hq
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (y : Real.Angle) = (π * k / d : ℝ) := by
      by_contra! hk
      exact hex ⟨y, v, h, hk⟩
    obtain ⟨k', hk', hkk⟩ := exists_le_coe_eq d k
    exact Or.inr (mem_biUnion hk' ⟨hq, y, v, h, hk.trans hkk⟩)

/-- **The end of a trajectory**: the points before a point of a trajectory are close to it. -/
theorem HasDirection.exists_lt (h : HasDirection B q y v) {U : Set Y} (hU : U ∈ 𝓝 q) :
    ∃ v₀ < v, ∀ v' ∈ Icc v₀ v, ∃ q' ∈ U, HasDirection B q' y v' := by
  obtain ⟨j, z, hz, hzr, rfl, rfl, rfl⟩ := h
  set a := contraction z.im * z.re with ha
  let c : ℝ → ℂ := fun t => ⟨a / contraction t, t⟩
  have hc0 := contraction_pos hz.1 hz.2
  have hc1 : ContinuousAt (fun t => a / contraction t) z.im :=
    continuousAt_const.div (hasDerivAt_contraction hz.1 hz.2).continuousAt hc0.ne'
  have hc : ContinuousAt c z.im :=
    equivRealProdCLM.symm.continuous.continuousAt.comp (hc1.prodMk continuousAt_id)
  have hcz' : a / contraction z.im = z.re := mul_div_cancel_left₀ _ hc0.ne'
  have hcz : c z.im = z := Complex.ext hcz' rfl
  have hd := B.isLocalDiffeomorphAt_disc (endMap d j z) (by
    rw [normSq_endMap hz.2]
    linarith [hz.1])
  have h1 : ∀ᶠ t in 𝓝 z.im, B.disc (endMap d j (c t)) ∈ U := by
    refine hc.eventually (p := fun w => B.disc (endMap d j w) ∈ U) ?_
    rw [hcz]
    exact (contDiffAt_endMap hz.2).continuousAt.eventually (hd.contMDiffAt.continuousAt hU)
  have h2 : ∀ᶠ t in 𝓝[≥] z.im, t < 1 / 2 → |a / contraction t| < π / (2 * d) := by
    rcases lt_or_ge z.im (1 / 2) with h | h
    · have h2 : |a / contraction z.im| < π / (2 * d) := by
        rw [hcz']
        exact hzr h
      exact ((hc1.abs.eventually (gt_mem_nhds h2)).filter_mono nhdsWithin_le_nhds).mono
        fun t ht _ => ht
    · filter_upwards [self_mem_nhdsWithin] with t ht h'
      exact absurd (h.trans ht) h'.not_ge
  obtain ⟨t₁, ht₁, h3⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (((h1.filter_mono
    nhdsWithin_le_nhds).and h2).and ((isOpen_Ioo.eventually_mem hz).filter_mono nhdsWithin_le_nhds))
  have h4 : ∀ t ∈ Icc z.im t₁, t ∈ Ioo 0 5 := fun t ht => (h3 ht).2
  refine ⟨exitSize t₁, exitSize_strictAntiOn hz (h4 _ ⟨le_of_lt ht₁, le_rfl⟩) ht₁, fun v' hv' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' (le_of_lt ht₁) (fun t ht =>
    (hasDerivAt_exitSize (h4 t ht).1 (h4 t ht).2).continuousAt.continuousWithinAt) hv'
  refine ⟨_, (h3 ht).1.1, j, c t, h4 t ht, (h3 ht).1.2, rfl, ?_, rfl⟩
  exact congrArg _ (mul_div_cancel₀ _ (contraction_pos (h4 t ht).1 (h4 t ht).2).ne').symm

end FurtherProofs.ContactClass
