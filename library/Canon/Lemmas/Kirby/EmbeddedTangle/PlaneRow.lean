/-
A disk and points in a strip of the plane are moved to its middle line.
-/
import Canon.Lemmas.Hyperbolic.NearBijection
import Canon.Lemmas.FurtherNotions.KirbyFullness.SupportedBalls
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A disk and points on a line

A disk and finitely many points off its boundary, in a connected open subset of the plane that meets
the real axis in an interval, are moved by an isotopy with compact support in this set to a disk
around a real point and to real points.

## Main results

* `Kirby.exists_isSupportedFamily_row`: the isotopy.
-/

open Set Function Filter Metric Topology Manifold
open scoped ContDiff

noncomputable section

namespace Kirby

/-- Disjoint round disks, parametrised by homotheties. -/
theorem isBallFamily_disks {ι : Type*} {x : ι → ℂ} {r : ι → ℝ} {U : Set ℂ} (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (x i) (r i)))
    (hU : ∀ i, closedBall (x i) (r i) ⊆ U) :
    FurtherNotions.IsBallFamily 1 U fun i v => x i + r i • v := by
  have hmem : ∀ i, ∀ v ∈ closedBall (0 : ℂ) 1, x i + r i • v ∈ closedBall (x i) (r i) :=
    fun i v hv => by
      rw [mem_closedBall_zero_iff] at hv
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr i).le]
      exact mul_le_of_le_one_right (hr i).le hv
  refine ⟨fun i => contDiff_const.add (contDiff_id.const_smul _), fun i v _ => ?_,
    fun {i j} v hv w hw h => ?_, fun i v hv => hU i (hmem i v hv)⟩
  · have h : fderiv ℝ (fun v : ℂ => x i + r i • v) v = r i • ContinuousLinearMap.id ℝ ℂ :=
      (((hasFDerivAt_id v).const_smul (r i)).const_add (x i)).fderiv
    rw [h]
    exact ⟨smul_right_injective _ (hr i).ne', fun y => ⟨(r i)⁻¹ • y, smul_inv_smul₀ (hr i).ne' y⟩⟩
  · have hij : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (hmem i v hv) (h ▸ hmem j w hw)
    subst hij
    exact ⟨rfl, smul_right_injective _ (hr i).ne' (add_left_cancel h)⟩

/-- Finitely many points of an open set have disjoint disks of one radius in this set. -/
theorem exists_disjoint_disks {ι : Type*} [Finite ι] {x : ι → ℂ} (hx : Injective x) {U : Set ℂ}
    (hU : IsOpen U) (hxU : ∀ i, x i ∈ U) :
    ∃ r > 0, Pairwise (Disjoint on fun i => closedBall (x i) r) ∧ ∀ i, closedBall (x i) r ⊆ U := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, closedBall (x i) r ⊆ U := eventually_all.2 fun i =>
    (eventually_closedBall_subset (hU.mem_nhds (hxU i))).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → r + r < dist (x i) (x j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun r h => absurd hij h
      · have hc : Tendsto (fun r : ℝ => r + r) (𝓝[>] 0) (𝓝 (0 + 0)) :=
          (tendsto_id.add tendsto_id).mono_left nhdsWithin_le_nhds
        rw [add_zero] at hc
        exact (hc.eventually_lt_const (dist_pos.2 fun h => hij (hx h))).mono fun r h _ => h
  obtain ⟨r, hr, hrU, hrd⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  exact ⟨r, hr, fun i j hij => closedBall_disjoint_closedBall (hrd i j hij), hrU⟩

/-- **A disk and points on a line.**  A disk and finitely many points off its boundary, in a
connected open set that contains an interval of the real axis, are carried to a disk around a real
point and to real points off its boundary. -/
theorem exists_isSupportedFamily_row {U P : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {a b : ℝ} (hab : a < b) (habU : ∀ x ∈ Ioo a b, (x : ℂ) ∈ U) (hP : P.Finite) (hPU : P ⊆ U)
    {c : ℂ} {ε : ℝ} (hε : 0 < ε) (hcU : closedBall c ε ⊆ U) (hPc : ∀ p ∈ P, dist p c ≠ ε) :
    ∃ (Φ : ℝ → ℂ → ℂ) (x r : ℝ), IsSupportedFamily U Φ ∧ 0 < r ∧
      Φ 1 '' closedBall c ε = closedBall (x : ℂ) r ∧
      ∀ p ∈ P, (Φ 1 p).im = 0 ∧ dist (Φ 1 p) x ≠ r := by
  have hfin : Finite P := hP
  have hIoo : ∀ {u v : ℝ}, u < v → ∀ ι : Type, Finite ι →
      ∃ f : ι → ℝ, Injective f ∧ ∀ i, f i ∈ Ioo u v := fun h ι _ =>
    Cardinal.exists_injective_forall_mem _ fun _ => Cardinal.lift_le.2
      ((Cardinal.lt_aleph0_of_finite ι).le.trans
        (Cardinal.infinite_iff.1 (Ioo_infinite h).to_subtype))
  -- the points inside the disk
  obtain ⟨t, ht, htI⟩ := hIoo (neg_one_lt_zero.trans one_pos) {p : P // dist (p : ℂ) c < ε}
    inferInstance
  have h2 : 1 < Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; norm_num
  obtain ⟨Ψ, hΨ, hΨt⟩ := exists_isSupportedFamily_forall_apply_eq h2 isOpen_ball
    (convex_ball c ε).isPreconnected (x := fun p : {p : P // dist (p : ℂ) c < ε} => (p : ℂ))
    (y := fun p => c + ε • (t p : ℂ)) (fun p q h => Subtype.ext (Subtype.ext h))
    (fun p q h => ht (by simpa [hε.ne'] using h)) (fun p => p.2) (fun p => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_lt_of_lt_one_right hε (abs_lt.2 (htI p)))
  have hΨc : Ψ 1 '' closedBall c ε = closedBall c ε := by
    have h : ∀ z, Ψ 1 z ∈ closedBall c ε ↔ z ∈ closedBall c ε := fun z => by
      by_cases hz : z ∈ ball c ε
      · exact iff_of_true (ball_subset_closedBall (hΨ.mapsTo 1 hz)) (ball_subset_closedBall hz)
      · rw [hΨ.eq_of_notMem 1 hz]
    refine Subset.antisymm (image_subset_iff.2 fun z hz => (h z).2 hz) fun z hz => ?_
    obtain ⟨z', rfl⟩ := (hΨ.bijective 1).2 z
    exact ⟨z', (h z').1 hz, rfl⟩
  -- the disk and the points outside it
  let ι : Type := Option {p : P // ε < dist (p : ℂ) c}
  obtain ⟨x, hx, hxI⟩ := hIoo hab ι inferInstance
  obtain ⟨r, hr, hrd, hrU⟩ := exists_disjoint_disks (x := fun i => (x i : ℂ))
    (Complex.ofReal_injective.comp hx) hU fun i => habU _ (hxI i)
  obtain ⟨δ, hδ, hδd, hδU⟩ := exists_disjoint_disks
    (x := fun p : {p : P // ε < dist (p : ℂ) c} => (p : ℂ))
    (fun p q h => Subtype.ext (Subtype.ext h)) (hU.sdiff (isClosed_closedBall (x := c) (ε := ε)))
    fun p => ⟨hPU p.1.2, fun h => p.2.not_ge (mem_closedBall.1 h)⟩
  let y : ι → ℂ := fun i => i.elim c fun p => (p : ℂ)
  let ρ : ι → ℝ := fun i => i.elim ε fun _ => δ
  have hρ : ∀ i, 0 < ρ i := by rintro (_ | p); exacts [hε, hδ]
  have hcδ : ∀ p : {p : P // ε < dist (p : ℂ) c}, Disjoint (closedBall c ε) (closedBall p δ) :=
    fun p => disjoint_sdiff_self_right.mono_right (hδU p)
  have hf := isBallFamily_disks (x := y) hρ (by
    rintro (_ | p) (_ | q) hpq
    exacts [absurd rfl hpq, hcδ q, (hcδ p).symm, hδd fun h => hpq (congrArg some h)]) (U := U) (by
    rintro (_ | p)
    exacts [hcU, (hδU p).trans sdiff_subset])
  have hg := isBallFamily_disks (fun _ => hr) hrd hrU
  have hdet : ∀ (z : ℂ) {s : ℝ}, 0 < s → 0 < (fderiv ℝ (fun v : ℂ => z + s • v) 0).det :=
    fun z s hs => by
      have h : fderiv ℝ (fun v : ℂ => z + s • v) 0 = s • ContinuousLinearMap.id ℝ ℂ :=
        (((hasFDerivAt_id 0).const_smul s).const_add z).fderiv
      rw [h]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hs _
  obtain ⟨Φ, hΦ, hΦf⟩ := hf.exists_isSupportedFamily one_pos h2 hU hUc hg fun i =>
    mul_pos (hdet _ (hρ i)) (hdet _ hr)
  refine ⟨fun t z => Φ t (Ψ t z), x none, r, hΦ.comp (hΨ.mono (ball_subset_closedBall.trans hcU)),
    hr, ?_, fun p hp => ?_⟩
  · have h : ∀ (z : ℂ) {s : ℝ}, 0 < s →
        (fun v : ℂ => z + s • v) '' closedBall 0 1 = closedBall z s := fun z s hs => by
      rw [← affinity_unitClosedBall hs.le z, ← image_smul, ← image_vadd, image_image]
      rfl
    rw [← image_image (Φ 1) (Ψ 1), hΨc, ← h c hε, ← h _ hr, image_image]
    exact image_congr fun v hv => hΦf none v hv
  · rcases lt_or_gt_of_ne (hPc p hp) with h | h
    · have ht1 := abs_lt.2 (htI ⟨⟨p, hp⟩, h⟩)
      have e : Φ 1 (Ψ 1 p) = x none + r • (t ⟨⟨p, hp⟩, h⟩ : ℂ) := by
        rw [hΨt ⟨⟨p, hp⟩, h⟩]
        exact hΦf none _ (by rw [mem_closedBall_zero_iff, Complex.norm_real]; exact ht1.le)
      simp only [e]
      refine ⟨by simp, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        Complex.norm_real]
      exact (mul_lt_of_lt_one_right hr ht1).ne
    · have e : Φ 1 (Ψ 1 p) = x (some ⟨⟨p, hp⟩, h⟩) := by
        rw [hΨ.eq_of_notMem 1 fun hb => lt_asymm h (mem_ball.1 hb)]
        have h' := hΦf (some ⟨⟨p, hp⟩, h⟩) 0 (mem_closedBall_self zero_le_one)
        rwa [smul_zero, add_zero, smul_zero, add_zero] at h'
      simp only [e]
      exact ⟨Complex.ofReal_im _, fun hd => disjoint_left.1 (hrd (Option.some_ne_none _))
        (mem_closedBall_self hr.le) (mem_closedBall.2 hd.le)⟩

end Kirby

end
