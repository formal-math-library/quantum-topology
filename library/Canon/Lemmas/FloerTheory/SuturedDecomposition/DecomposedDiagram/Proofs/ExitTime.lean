/-
The first exit from the complement of a decomposing surface.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.ModelCopy
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightPoint
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.SegmentStretch

/-!
# First exits

A trajectory leaves the complement of an adapted surface in the interior, in either direction, at
the surface or at the extreme height of that direction, and the time at which it does so depends
continuously on the starting point.  In a cut model a trajectory has an exit if the function on the
pieces is less than one on it, or if it starts beyond the middle in that direction; before the exit
the level takes all the values up to the edge of the steep region.

## Main definitions and results

* `FarFloer.Sutured.IsExit`: the first exit in a direction.
* `FarFloer.Sutured.tendsto_exit`: continuity.
* `FarFloer.Sutured.CutData.exists_exit`: existence.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- The times between zero and one in a direction. -/
theorem mem_uIcc_zero_iff {σ r t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ σ * t) :
    r ∈ uIcc 0 t ↔ 0 ≤ σ * r ∧ σ * r ≤ σ * t := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at ht ⊢
    rw [uIcc_of_le ht, mem_Icc]
  · simp only [neg_one_mul, neg_nonneg, neg_le_neg_iff] at ht ⊢
    rw [uIcc_of_ge ht, mem_Icc, and_comm]

/-- The point `y` at time `t` is the first one beyond `x` in the direction `σ` that is not in the
interior off the surface: it is on the surface or at the height `σ`. -/
structure IsExit (D : BalancedDiagram γ) (S : DecomposingSurface γ) (σ : ℝ) (x : M) (t : ℝ)
    (y : M) : Prop where
  /-- The time is in the direction. -/
  mul_pos : 0 < σ * t
  /-- The point is reached then. -/
  reaches : CurveReaches D.field x t y
  /-- It is outside. -/
  out : y ∈ S.carrier ∨ D.height y = σ
  /-- The points reached before are inside. -/
  inside : ∀ r ∈ uIcc 0 t, r ≠ t → ∀ p, CurveReaches D.field x r p →
    p ∈ (𝓡∂ 3).interior M \ S.carrier

/-- The outside of the complement in a direction is closed. -/
theorem isClosed_out (D : BalancedDiagram γ) (S : DecomposingSurface γ) (σ : ℝ) :
    IsClosed {y : M | y ∈ S.carrier ∨ D.height y = σ} :=
  S.isClosed_carrier.union (isClosed_eq D.isGradientLike.2.1.continuous continuous_const)

namespace IsExit

variable {σ t : ℝ} {x y : M}

theorem time_ne_zero (h : IsExit D S σ x t y) : t ≠ 0 := fun h0 => by
  have := h.mul_pos
  simp [h0] at this

theorem start_mem (h : IsExit D S σ x t y) : x ∈ (𝓡∂ 3).interior M \ S.carrier := by
  obtain ⟨c, hc, hc0, -⟩ := h.reaches
  exact h.inside 0 left_mem_uIcc h.time_ne_zero.symm x
    ⟨c, hc.mono (uIcc_subset_uIcc_left left_mem_uIcc), hc0, hc0⟩

theorem notMem (h : IsExit D S σ x t y) (hσ : σ = 1 ∨ σ = -1) :
    y ∉ (𝓡∂ 3).interior M \ S.carrier := fun hy => by
  rcases h.out with hS | hh
  · exact hy.2 hS
  · have := D.abs_height_lt_one_of_interior hy.1
    rcases hσ with rfl | rfl <;> norm_num [hh] at this

/-- A trajectory with an exit is not constant. -/
theorem field_ne_zero (h : IsExit D S σ x t y) (hσ : σ = 1 ∨ σ = -1) : D.field x ≠ 0 := by
  intro h0
  obtain ⟨c, hc, rfl, rfl⟩ := h.reaches
  exact h.notMem hσ (apply_eq_of_field_eq_zero D.isGradientLike.1 ordConnected_uIcc hc
    left_mem_uIcc right_mem_uIcc h0 ▸ h.start_mem)

theorem height_lt (h : IsExit D S σ x t y) (hσ : σ = 1 ∨ σ = -1) :
    σ * D.height x < σ * D.height y := by
  have ht := h.mul_pos
  rcases hσ with rfl | rfl
  · simpa using height_lt_of_reaches (D := D) (by linarith) (h.field_ne_zero (Or.inl rfl)) h.reaches
  · have := height_lt_of_reaches (D := D) (show 0 < -t by linarith)
      (field_ne_zero_of_reaches (h.field_ne_zero (Or.inr rfl)) h.reaches) h.reaches.symm
    linarith

/-- The first exit is unique. -/
theorem unique (h : IsExit D S σ x t y) (hσ : σ = 1 ∨ σ = -1) {t' : ℝ} {y' : M}
    (h' : IsExit D S σ x t' y') : t = t' ∧ y = y' := by
  have key : ∀ {t t' : ℝ} {y y' : M}, IsExit D S σ x t y → IsExit D S σ x t' y' →
      σ * t ≤ σ * t' → t = t' := fun {t t' y y'} h h' hle => by
    by_contra hne
    exact h.notMem hσ (h'.inside t ((mem_uIcc_zero_iff hσ h'.mul_pos.le).2 ⟨h.mul_pos.le, hle⟩)
      hne y h.reaches)
  obtain rfl : t = t' := (le_total (σ * t) (σ * t')).elim (key h h') fun hle => (key h' h hle).symm
  exact ⟨rfl, h.reaches.eq D.isGradientLike.1 h'.reaches⟩

/-- A point before the exit has the same exit. -/
theorem shift (h : IsExit D S σ x t y) (hσ : σ = 1 ∨ σ = -1) {r : ℝ} {p : M}
    (hr : r ∈ uIcc 0 t) (hne : r ≠ t) (hp : CurveReaches D.field x r p) :
    IsExit D S σ p (t - r) y := by
  have hw := D.isGradientLike.1
  obtain ⟨h0, h1⟩ := (mem_uIcc_zero_iff hσ h.mul_pos.le).1 hr
  have hlt : σ * r < σ * t := lt_of_le_of_ne h1 fun he =>
    hne (mul_left_cancel₀ (by rcases hσ with rfl | rfl <;> norm_num) he)
  refine ⟨by rw [mul_sub]; linarith,
    by simpa [sub_eq_neg_add] using hp.symm.trans hw h.reaches, h.out,
    fun u hu hu' q hq => ?_⟩
  obtain ⟨h2, h3⟩ := (mem_uIcc_zero_iff hσ (by rw [mul_sub]; linarith)).1 hu
  refine h.inside (r + u) ((mem_uIcc_zero_iff hσ h.mul_pos.le).2 ?_) (fun he => hu' (by linarith))
    q (hp.trans hw hq)
  rw [mul_add]
  rw [mul_sub] at h3
  constructor <;> linarith

end IsExit

/-- **The first exit depends continuously on the starting point.** -/
theorem tendsto_exit (ha : D.IsAdaptedTo C S) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ι : Type*}
    {l : Filter ι} {xs ys : ι → M} {ts : ι → ℝ} {x y : M} {t : ℝ}
    (hs : ∀ᶠ i in l, IsExit D S σ (xs i) (ts i) (ys i)) (hx : Tendsto xs l (𝓝 x))
    (h : IsExit D S σ x t y) : Tendsto ts l (𝓝 t) ∧ Tendsto ys l (𝓝 y) := by
  classical
  have hw := D.isGradientLike.1
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hne := h.field_ne_zero hσ
  set T := σ * t + 1 with hT
  have key : ∀ g : Ultrafilter ι, (g : Filter ι) ≤ l →
      Tendsto ts g (𝓝 t) ∧ Tendsto ys g (𝓝 y) := fun g hg => by
    set ms : ι → ℝ := fun i => σ * min (σ * ts i) T with hms
    have hex : ∀ᶠ i in (g : Filter ι), ms i ∈ uIcc 0 (ts i) ∧ |ms i| ≤ T ∧
        ∃ z, CurveReaches D.field (xs i) (ms i) z := by
      filter_upwards [hg hs] with i hi
      have h1 := hi.mul_pos
      have h2 : 0 ≤ min (σ * ts i) T := le_min h1.le (by linarith [h.mul_pos])
      have hmem : ms i ∈ uIcc 0 (ts i) := by
        refine (mem_uIcc_zero_iff hσ h1.le).2 ?_
        rw [hms]
        simp only [← mul_assoc, hσ2, one_mul]
        exact ⟨h2, min_le_left _ _⟩
      refine ⟨hmem, ?_, exists_reaches_of_mem_uIcc hi.reaches hmem⟩
      rw [hms]
      simp only [abs_mul, abs_of_nonneg h2]
      rw [show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
      exact min_le_right _ _
    let zs : ι → M := fun i =>
      if hi : ∃ z, CurveReaches D.field (xs i) (ms i) z then hi.choose else xs i
    have hzs : ∀ᶠ i in (g : Filter ι), CurveReaches D.field (xs i) (ms i) (zs i) :=
      hex.mono fun i hi => by simp only [zs, dif_pos hi.2.2]; exact hi.2.2.choose_spec
    obtain ⟨m, -, hml'⟩ := (isCompact_Icc (a := -T) (b := T)).ultrafilter_le_nhds
      (g.map ms) (le_principal_iff.2 (hex.mono fun i hi => abs_le.1 hi.2.1))
    have hml : Tendsto ms g (𝓝 m) := hml'
    obtain ⟨z, hz, hzl⟩ := exists_curveReaches_of_tendsto hw hzs (hx.mono_left hg) hml
    have hm0 : 0 ≤ σ * m := ge_of_tendsto (hml.const_mul σ) (by
      filter_upwards [hex, hg hs] with i hi hsi
      exact ((mem_uIcc_zero_iff hσ hsi.mul_pos.le).1 hi.1).1)
    -- short of the bound the exit has been reached
    have hshort : σ * m < T → ∀ᶠ i in (g : Filter ι), ms i = ts i ∧ zs i = ys i := fun hlt => by
      filter_upwards [(hml.const_mul σ).eventually (eventually_lt_nhds hlt), hzs, hg hs]
        with i hi hzi hsi
      have hv : ms i = ts i := by
        rw [hms] at hi ⊢
        simp only [← mul_assoc, hσ2, one_mul] at hi
        rcases le_total (σ * ts i) T with h' | h'
        · simp only [min_eq_left h', ← mul_assoc, hσ2, one_mul]
        · rw [min_eq_right h'] at hi
          exact absurd hi (lt_irrefl _)
      exact ⟨hv, (hv ▸ hzi).eq hw hsi.reaches⟩
    rcases lt_trichotomy (σ * m) (σ * t) with hlt | heq | hgt
    · exfalso
      have hmem := h.inside m ((mem_uIcc_zero_iff hσ h.mul_pos.le).2 ⟨hm0, hlt.le⟩)
        (fun he => by rw [he] at hlt; exact lt_irrefl _ hlt) z hz
      have hout : z ∈ S.carrier ∨ D.height z = σ := (isClosed_out D S σ).mem_of_tendsto hzl (by
        filter_upwards [hshort (by rw [hT]; linarith), hg hs] with i hi hsi
        rw [hi.2]
        exact hsi.out)
      rcases hout with h' | h'
      · exact hmem.2 h'
      · have := D.abs_height_lt_one_of_interior hmem.1
        rcases hσ with rfl | rfl <;> norm_num [h'] at this
    · obtain rfl : m = t := mul_left_cancel₀ hσ0 heq
      obtain rfl : z = y := hz.eq hw h.reaches
      have he := hshort (by rw [hT]; linarith)
      exact ⟨Tendsto.congr' (he.mono fun i hi => hi.1) hml,
        hzl.congr' (he.mono fun i hi => hi.2)⟩
    -- beyond the exit there is no height left, and the surface would be crossed
    exfalso
    have hzb : σ * D.height z ≤ 1 := by
      have hb := D.isGradientLike.2.2.2.2.2.2.1.1 z
      rcases hσ with rfl | rfl <;> linarith [hb.1, hb.2]
    have hyz : σ * D.height y < σ * D.height z := by
      rcases hσ with rfl | rfl
      · linarith [height_lt_of_reaches_of_lt hne (show t < m by linarith) h.reaches hz]
      · linarith [height_lt_of_reaches_of_lt hne (show m < t by linarith) hz h.reaches]
    have hy1 : D.height y ≠ σ := fun he => by rw [he, hσ2] at hyz; linarith
    have hyS : y ∈ S.carrier := h.out.resolve_right hy1
    have hxi := h.start_mem.1
    have hyh : |D.height y| < 1 := by
      have h1 := h.height_lt hσ
      have h2 := abs_lt.1 (D.abs_height_lt_one_of_interior hxi)
      rw [abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> linarith [h2.1, h2.2]
    have hyi : y ∈ (𝓡∂ 3).interior M :=
      (mem_interior_iff_of_reaches h.reaches (D.abs_height_lt_one_of_interior hxi) hyh).1 hxi
    obtain ⟨O, u, hO, -, hSO, hu, huO⟩ := ha.exists_tubeHeight
    have hyO := hSO ⟨hyS, hyi⟩
    obtain ⟨c, hc, hc0, hct⟩ : ∃ c : ℝ → M, IsMIntegralCurveOn c D.field (uIcc 0 m) ∧ c 0 = x ∧
        c t = y := by
      obtain ⟨c, hc, hc0, -⟩ := hz
      refine ⟨c, hc, hc0, CurveReaches.eq hw ⟨c, hc.mono (uIcc_subset_uIcc_left ?_), hc0, rfl⟩
        h.reaches⟩
      exact (mem_uIcc_zero_iff hσ hm0).2 ⟨h.mul_pos.le, hgt.le⟩
    have htm : t ∈ uIcc 0 m := (mem_uIcc_zero_iff hσ hm0).2 ⟨h.mul_pos.le, hgt.le⟩
    -- a short interval about the exit
    obtain ⟨η, hη, hηI⟩ : ∃ η > 0, ∀ r ∈ Icc (t - η) (t + η),
        (r ∈ uIcc 0 m ∧ r ≠ m) ∧ c r ∈ O := by
      have hI : uIcc 0 m ∈ 𝓝 t := by
        rcases hσ with rfl | rfl
        · rw [uIcc_of_le (by linarith)]
          exact Icc_mem_nhds (by linarith [h.mul_pos]) (by linarith)
        · rw [uIcc_of_ge (by linarith)]
          exact Icc_mem_nhds (by linarith) (by linarith [h.mul_pos])
      have hev : ∀ᶠ r in 𝓝 t, (r ∈ uIcc 0 m ∧ r ≠ m) ∧ c r ∈ O := Filter.Eventually.and
        (Filter.Eventually.and hI (eventually_ne_nhds fun he => by
          rw [he] at hgt
          exact lt_irrefl _ hgt))
        (((hc.continuousOn t htm).continuousAt hI).eventually (hO.mem_nhds (hct.symm ▸ hyO)))
      obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
      exact ⟨η, hη, fun r hr => hball (by rwa [Real.closedBall_eq_Icc])⟩
    have hmono : StrictMonoOn (fun r => u (c r)) (Icc (t - η) (t + η)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hu.continuousOn.comp
        (hc.continuousOn.mono fun r hr => (hηI r hr).1.1) fun r hr => (hηI r hr).2) fun r hr => ?_
      rw [interior_Icc] at hr
      have hr' := hηI r (Ioo_subset_Icc_self hr)
      have hd := Manifold.hasDerivAt_comp_of_hasMFDerivAt
        ((hu.contMDiffAt (hO.mem_nhds hr'.2)).mdifferentiableAt (by simp))
        (hc.isMIntegralCurveAt (Filter.mem_of_superset (Icc_mem_nhds hr.1 hr.2)
          fun s hs => (hηI s hs).1.1)).hasMFDerivAt
      show 0 < deriv (u ∘ c) r
      exact lt_of_lt_of_eq (huO _ hr'.2).2 hd.deriv.symm
    have ht0 : u (c t) = 0 := (huO _ (hct.symm ▸ hyO)).1.2 (hct.symm ▸ hyS)
    have hlo : u (c (t - η)) < 0 := ht0 ▸ hmono (left_mem_Icc.2 (by linarith))
      ⟨by linarith, by linarith⟩ (by linarith)
    have hhi : 0 < u (c (t + η)) := ht0 ▸ hmono ⟨by linarith, by linarith⟩
      (right_mem_Icc.2 (by linarith)) (by linarith)
    -- nearby trajectories at the ends of the interval
    have hnear : ∀ r ∈ Icc (t - η) (t + η), ∃ ps : ι → M,
        (∀ᶠ i in (g : Filter ι), CurveReaches D.field (xs i) r (ps i) ∧ σ * r < σ * ts i) ∧
          Tendsto ps g (𝓝 (c r)) := by
      intro r hr
      have hrm : r ∈ uIcc 0 m := (hηI r hr).1.1
      have hrev : ∀ᶠ i in (g : Filter ι), σ * r < σ * ts i ∧
          ∃ p, CurveReaches D.field (xs i) r p := by
        have hrne : r ≠ m := (hηI r hr).1.2
        obtain ⟨hr0, hr1⟩ := (mem_uIcc_zero_iff hσ hm0).1 hrm
        have hlt : σ * r < σ * m := lt_of_le_of_ne hr1 fun he => hrne (mul_left_cancel₀ hσ0 he)
        filter_upwards [(hml.const_mul σ).eventually (eventually_gt_nhds hlt), hex, hg hs]
          with i hi hxi hsi
        have hi' := ((mem_uIcc_zero_iff hσ hsi.mul_pos.le).1 hxi.1).2
        exact ⟨hi.trans_le hi', exists_reaches_of_mem_uIcc hsi.reaches
          ((mem_uIcc_zero_iff hσ hsi.mul_pos.le).2 ⟨hr0, hi.le.trans hi'⟩)⟩
      let ps : ι → M := fun i =>
        if hi : ∃ p, CurveReaches D.field (xs i) r p then hi.choose else xs i
      have hps : ∀ᶠ i in (g : Filter ι), CurveReaches D.field (xs i) r (ps i) :=
        hrev.mono fun i hi => by simp only [ps, dif_pos hi.2]; exact hi.2.choose_spec
      obtain ⟨p, hp, hpl⟩ := exists_curveReaches_of_tendsto hw hps (hx.mono_left hg)
        (tendsto_const_nhds (x := r))
      rw [hp.eq hw ⟨c, hc.mono (uIcc_subset_uIcc_left hrm), hc0, rfl⟩] at hpl
      exact ⟨ps, hps.and (hrev.mono fun i hi => hi.1), hpl⟩
    obtain ⟨ps, hps, hpsl⟩ := hnear _ (left_mem_Icc.2 (by linarith))
    obtain ⟨qs, hqs, hqsl⟩ := hnear _ (right_mem_Icc.2 (by linarith))
    have hseg := Manifold.eventually_forall_mem_of_tendsto hw (c := fun r => c (r + (t - η)))
      (t := 2 * η) ((hc.comp_add (t - η)).mono fun r hr => (hηI _ (by
        rw [uIcc_of_le (by linarith)] at hr
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)).1.1) (by simp) hO
      (fun r hr => (hηI _ (by
        rw [uIcc_of_le (by linarith)] at hr
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)).2) hpsl (tendsto_const_nhds (x := 2 * η))
    have hucont : ∀ {p : M}, p ∈ O → ContinuousAt u p := fun hp =>
      hu.continuousOn.continuousAt (hO.mem_nhds hp)
    obtain ⟨i, ⟨hpi, hpt⟩, ⟨hqi, hqt⟩, hO', hneg, hpos, hsi⟩ :=
      (hps.and (hqs.and (hseg.and ((((hucont (hηI _ (left_mem_Icc.2 (by linarith))).2).tendsto.comp
        hpsl).eventually (eventually_lt_nhds hlo)).and
        ((((hucont (hηI _ (right_mem_Icc.2 (by linarith))).2).tendsto.comp hqsl).eventually
          (eventually_gt_nhds hhi)).and (hg hs)))))).exists
    obtain ⟨d, hd, hd0, hd1⟩ := (hpi.symm.trans hw hqi)
    rw [show -(t - η) + (t + η) = 2 * η by ring] at hd hd1
    have hdO := hO' d hd hd0
    have hI : Icc 0 (2 * η) = uIcc 0 (2 * η) := (uIcc_of_le (by linarith)).symm
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * η by linarith)
      (hu.continuousOn.comp (hd.continuousOn.mono hI.subset) fun r hr => hdO r (hI ▸ hr))
      (show (0 : ℝ) ∈ Icc (u (d 0)) (u (d (2 * η))) by
        rw [hd0, hd1]; exact ⟨hneg.le, hpos.le⟩)
    have hr' : r ∈ uIcc 0 (2 * η) := hI ▸ hr
    have hreach : CurveReaches D.field (xs i) ((t - η) + r) (d r) :=
      hpi.trans hw ⟨d, hd.mono (uIcc_subset_uIcc_left hr'), hd0, rfl⟩
    have hrs : t - η + r ∈ uIcc 0 (ts i) ∧ t - η + r ≠ ts i := by
      rw [mem_uIcc_zero_iff hσ hsi.mul_pos.le]
      have hm1 := (mem_uIcc_zero_iff hσ hm0).1 (hηI (t - η) (left_mem_Icc.2 (by linarith))).1.1
      have hm2 := (mem_uIcc_zero_iff hσ hm0).1 (hηI (t + η) (right_mem_Icc.2 (by linarith))).1.1
      rcases hσ with rfl | rfl
      · exact ⟨⟨by linarith [hr.1, hm1.1], by linarith [hr.2]⟩,
          fun he => by linarith [hr.2]⟩
      · exact ⟨⟨by linarith [hr.2, hm2.1], by linarith [hr.1]⟩,
          fun he => by linarith [hr.1]⟩
    exact (hsi.inside _ hrs.1 hrs.2 _ hreach).2 ((huO _ (hdO r hr')).1.1 hr0)
  exact ⟨(tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).1,
    (tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).2⟩

/-- A zero is in the complement. -/
theorem mem_complement_of_field_eq_zero (ha : D.IsAdaptedTo C S) {p : M} (hp : D.field p = 0) :
    p ∈ (𝓡∂ 3).interior M \ S.carrier := by
  refine ⟨D.mem_interior_of_field_eq_zero hp, fun hS => ?_⟩
  obtain ⟨q, -, t, hqt⟩ := ha.exists_trajectory p ⟨hS, D.mem_interior_of_field_eq_zero hp⟩
  exact field_ne_zero_of_reaches (field_ne_zero_of_height_eq_zero (D.inclusion_mem_level q).2)
    (show CurveReaches D.field (D.inclusion q) t p from hqt) hp

namespace CutData

variable (K : CutData D C S)

/-- Along a trajectory in the complement the level moves in the direction of time. -/
theorem level_le {c : ℝ → M} {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : 0 ≤ σ * r)
    (hc : IsMIntegralCurveOn c D.field (uIcc 0 r))
    (hU : ∀ s ∈ uIcc 0 r, c s ∈ (𝓡∂ 3).interior M \ S.carrier)
    (hR : K.width / 2 < K.radius (c 0)) (hne : D.field (c 0) ≠ 0) :
    σ * K.level (c 0) ≤ σ * K.level (c r) ∧ K.radius (c r) = K.radius (c 0) := by
  have hne' : ∀ s ∈ uIcc 0 r, D.field (c s) ≠ 0 := fun s hs h0 =>
    hne (apply_eq_of_field_eq_zero D.isGradientLike.1 ordConnected_uIcc hc hs left_mem_uIcc h0 ▸ h0)
  have hrad : ∀ s ∈ uIcc 0 r, K.radius (c s) = K.radius (c 0) := by
    intro s hs
    rcases le_total 0 s with h | h
    · exact (K.isCutModel.apply_eq c 0 s h (hc.mono (by
        rw [← uIcc_of_le h]; exact uIcc_subset_uIcc_left hs))
        fun u hu => hU u (uIcc_subset_uIcc_left hs (by rwa [uIcc_of_le h]))).symm
    · exact K.isCutModel.apply_eq c s 0 h (hc.mono (by
        rw [← uIcc_of_ge h]; exact uIcc_subset_uIcc_left hs))
        fun u hu => hU u (uIcc_subset_uIcc_left hs (by rwa [uIcc_of_ge h]))
  refine ⟨?_, hrad r right_mem_uIcc⟩
  rcases eq_or_ne r 0 with rfl | h0
  · exact le_rfl
  have hstrict := K.isCutModel.height_lt c
  rcases hσ with rfl | rfl
  · have h : (0 : ℝ) < r := lt_of_le_of_ne (by linarith) h0.symm
    rw [uIcc_of_le h.le] at hc hU hrad
    linarith [hstrict 0 r h hc (fun s hs => ⟨hU s hs, by rw [hrad s hs]; exact hR⟩)
      (hne' 0 left_mem_uIcc)]
  · have h : r < 0 := lt_of_le_of_ne (by linarith) h0
    have := hne' r right_mem_uIcc
    rw [uIcc_of_ge h.le] at hc hU hrad
    linarith [hstrict r 0 h hc (fun s hs => ⟨hU s hs, by rw [hrad s hs]; exact hR⟩) this]

/-- **A trajectory below radius one, or beyond the middle, has an exit.** -/
theorem exists_exit {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : M}
    (hx : x ∈ (𝓡∂ 3).interior M \ S.carrier)
    (h : K.radius x < 1 ∨ 1 / 4 ≤ σ * K.level x) : ∃ t y, IsExit D S σ x t y := by
  have hw := D.isGradientLike.1
  have key : ∀ {s : Set ℝ} {l : Filter ℝ} [l.NeBot] (c : ℝ → M) (p : M),
      IsMIntegralCurveOn c D.field s → c 0 = x → 0 ∈ s → s.OrdConnected →
      (∀ᶠ r in l, r ∈ s ∧ 0 ≤ σ * r) →
      (∀ r ∈ s, c r ∈ (𝓡∂ 3).interior M \ S.carrier) → D.field p = 0 →
      Tendsto c l (𝓝 p) → False := by
    intro s l _ c p hc hc0 h0 hs hev hcU hp hlim
    have hpU := mem_complement_of_field_eq_zero K.adapted hp
    obtain ⟨hpH, hpR⟩ := K.isCutModel.apply_zero p hp
    have hU : ∀ᶠ r in l, c r ∈ (𝓡∂ 3).interior M \ S.carrier := hev.mono fun r hr => hcU r hr.1
    have hrad : ∀ᶠ r in l, K.radius (c r) = K.radius x := by
      filter_upwards [hev] with r ⟨hr, _⟩
      rcases le_total 0 r with h' | h'
      · rw [← hc0]
        exact (K.isCutModel.apply_eq c 0 r h' (hc.mono (hs.out h0 hr))
          fun u hu => hcU u (hs.out h0 hr hu)).symm
      · rw [← hc0]
        exact K.isCutModel.apply_eq c r 0 h' (hc.mono (hs.out hr h0))
          fun u hu => hcU u (hs.out hr h0 hu)
    have hRl : K.radius p = K.radius x := tendsto_nhds_unique
      (((K.isCutModel.continuousOn_piece.continuousAt
        (S.isOpen_interior_diff_carrier.mem_nhds hpU)).tendsto.comp hlim))
      (tendsto_const_nhds.congr' (hrad.mono fun r hr => hr.symm))
    have hx1 : 1 / 4 ≤ σ * K.level x := h.resolve_left (by rw [← hRl, hpR]; exact lt_irrefl _)
    have hne : D.field x ≠ 0 := fun h0' => by
      have := abs_lt.1 (K.isCutModel.apply_zero x h0').1
      rcases hσ with rfl | rfl <;> linarith [this.1, this.2]
    have hd := K.isCutModel.delta_mem
    have hpd : p ∈ K.domain := ⟨hpU, by rw [hpR]; linarith [hd.2]⟩
    have hHl : Tendsto (fun r => σ * K.level (c r)) l (𝓝 (σ * K.level p)) :=
      (((K.isCutModel.continuousOn_height.continuousAt
        (K.isOpen_domain.mem_nhds hpd)).tendsto.comp hlim).const_mul σ)
    have := ge_of_tendsto hHl (show ∀ᶠ r in l, 1 / 4 ≤ σ * K.level (c r) by
      filter_upwards [hev] with r ⟨hr, hσr⟩
      refine hx1.trans (hc0 ▸ (K.level_le hσ hσr (hc.mono (hs.uIcc_subset h0 hr))
        (fun u hu => hcU u (hs.uIcc_subset h0 hr hu)) ?_ (hc0.symm ▸ hne)).1)
      rw [hc0, ← hRl, hpR]
      linarith [hd.2])
    have h4 := abs_lt.1 hpH
    rcases hσ with rfl | rfl <;> linarith [h4.1, h4.2]
  have hmk : ∀ (c : ℝ → M) (τ : ℝ), 0 < σ * τ → IsMIntegralCurveOn c D.field (uIcc 0 τ) → c 0 = x →
      (∀ r ∈ uIcc 0 τ, r ≠ τ → c r ∈ (𝓡∂ 3).interior M \ S.carrier) →
      (c τ ∈ S.carrier ∨ D.height (c τ) = σ) → ∃ t y, IsExit D S σ x t y :=
    fun c τ hτ hc hc0 hcU hout => ⟨τ, c τ, hτ, ⟨c, hc, hc0, rfl⟩, hout, fun r hr hne q hq =>
      CurveReaches.eq hw ⟨c, hc.mono (uIcc_subset_uIcc_left hr), hc0, rfl⟩ hq ▸ hcU r hr hne⟩
  rcases hσ with rfl | rfl
  · obtain ⟨c, p, hc, hc0, hcU, hp, hlim⟩ | ⟨c, τ, hτ, hc, hc0, hcU, hout⟩ := D.exists_forward S hx
    · exact (key c p hc hc0 self_mem_Ici ordConnected_Ici
        ((eventually_ge_atTop 0).mono fun r hr => ⟨hr, by linarith⟩) hcU hp hlim).elim
    · refine hmk c τ (by linarith) (by rwa [uIcc_of_le hτ.le]) hc0 (fun r hr hne => ?_) hout
      rw [uIcc_of_le hτ.le] at hr
      exact hcU r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
  · obtain ⟨c, p, hc, hc0, hcU, hp, hlim⟩ | ⟨c, τ, hτ, hc, hc0, hcU, hout⟩ :=
      D.exists_backward S hx
    · exact (key c p hc hc0 self_mem_Iic ordConnected_Iic
        ((eventually_le_atBot 0).mono fun r hr => ⟨hr, by linarith⟩) hcU hp hlim).elim
    · refine hmk c τ (by linarith) (by rwa [uIcc_of_ge hτ.le]) hc0 (fun r hr hne => ?_) hout
      rw [uIcc_of_ge hτ.le] at hr
      exact hcU r ⟨lt_of_le_of_ne hr.1 (Ne.symm hne), hr.2⟩

/-- **Before the exit the level takes every value up to the edge of the region.** -/
theorem exists_level_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x y : M} {t : ℝ} (hx : x ∈ K.region)
    (h : IsExit D S σ x t y) {v : ℝ} (hv : σ * K.level x ≤ v)
    (hv' : v ≤ profileHeight K.width K.profile (K.radius x)) :
    ∃ r ∈ uIcc 0 t, r ≠ t ∧ ∃ p, CurveReaches D.field x r p ∧ σ * K.level p = v := by
  classical
  have hw := D.isGradientLike.1
  obtain ⟨c, hc, hc0, hct⟩ := h.reaches
  have hσa : ∀ u : ℝ, |σ * u| = |u| := fun u => by rcases hσ with rfl | rfl <;> simp
  have hRm := K.radius_mem hx
  have hreach : ∀ r ∈ uIcc 0 t, CurveReaches D.field x r (c r) := fun r hr =>
    ⟨c, hc.mono (uIcc_subset_uIcc_left hr), hc0, rfl⟩
  have hcU : ∀ r ∈ uIcc 0 t, r ≠ t → c r ∈ (𝓡∂ 3).interior M \ S.carrier := fun r hr hne =>
    h.inside r hr hne _ (hreach r hr)
  have hsub : ∀ {r}, r ∈ uIcc 0 t → r ≠ t → ∀ u ∈ uIcc 0 r, u ∈ uIcc 0 t ∧ u ≠ t :=
    fun {r} hr hne u hu => ⟨uIcc_subset_uIcc_left hr hu, fun he => hne (by
      subst he
      obtain ⟨h1, h2⟩ := (mem_uIcc_zero_iff hσ h.mul_pos.le).1 hr
      obtain ⟨h3, h4⟩ := (mem_uIcc_zero_iff hσ h1).1 hu
      exact mul_left_cancel₀ (by rcases hσ with rfl | rfl <;> norm_num) (le_antisymm h2 h4))⟩
  have hdel := K.isCutModel.delta_mem
  have hlev : ∀ r ∈ uIcc 0 t, r ≠ t → σ * K.level x ≤ σ * K.level (c r) ∧
      K.radius (c r) = K.radius x := fun r hr hne => by
    have := K.level_le hσ ((mem_uIcc_zero_iff hσ h.mul_pos.le).1 hr).1
      (hc.mono (uIcc_subset_uIcc_left hr)) (fun u hu => hcU u (hsub hr hne u hu).1
        (hsub hr hne u hu).2) (by rw [hc0]; linarith [hRm.1, hdel.1])
      (hc0.symm ▸ h.field_ne_zero hσ)
    rwa [hc0] at this
  by_cases hex : ∃ r ∈ uIcc 0 t, r ≠ t ∧ v < σ * K.level (c r)
  · obtain ⟨r, hr, hne, hlt⟩ := hex
    have hdom : ∀ u ∈ uIcc 0 r, c u ∈ K.domain := fun u hu =>
      ⟨hcU u (hsub hr hne u hu).1 (hsub hr hne u hu).2, by
        rw [(hlev u (hsub hr hne u hu).1 (hsub hr hne u hu).2).2]
        linarith [hRm.1, hdel.1]⟩
    obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc (a := 0) (b := r)
      (continuousOn_const.mul (K.isCutModel.continuousOn_height.comp
        (hc.continuousOn.mono (uIcc_subset_uIcc_left hr)) hdom) :
        ContinuousOn (fun u => σ * K.level (c u)) (uIcc 0 r))
      (mem_uIcc.2 (Or.inl ⟨by show σ * K.level (c 0) ≤ v; rw [hc0]; exact hv, hlt.le⟩))
    exact ⟨u, (hsub hr hne u hu).1, (hsub hr hne u hu).2, c u, hreach u (hsub hr hne u hu).1, hu'⟩
  · exfalso
    push Not at hex
    have hb := K.isBandProfile
    have hreg : ∀ r ∈ uIcc 0 t, r ≠ t → c r ∈ K.region := fun r hr hne => by
      refine ⟨hcU r hr hne, ?_⟩
      rw [(hlev r hr hne).2, hb.steepProfile_le_iff hRm, ← hσa]
      have h0 := (hb.steepProfile_le_iff hRm _).1 hx.2
      rw [← hσa] at h0
      exact abs_le.2 ⟨(abs_le.1 h0).1.trans (hlev r hr hne).1, (hex r hr hne).trans hv'⟩
    have hmem : y ∈ K.region := by
      have hcl : t ∈ closure (uIcc 0 t \ {t}) := by
        rcases hσ with rfl | rfl
        · have ht : 0 < t := by linarith [h.mul_pos]
          rw [uIcc_of_le ht.le, Icc_sdiff_right, closure_Ico ht.ne]
          exact right_mem_Icc.2 ht.le
        · have ht : t < 0 := by linarith [h.mul_pos]
          rw [uIcc_of_ge ht.le, Icc_sdiff_left, closure_Ioc ht.ne]
          exact left_mem_Icc.2 ht.le
      rw [← hct]
      refine K.isCompact_region.isClosed.closure_subset_iff.2 ?_
        (((hc.continuousOn t right_mem_uIcc).mono sdiff_subset).mem_closure_image hcl)
      rintro _ ⟨r, hr, rfl⟩
      exact hreg r hr.1 hr.2
    exact h.notMem hσ hmem.1

end CutData

end FarFloer.Sutured

end
