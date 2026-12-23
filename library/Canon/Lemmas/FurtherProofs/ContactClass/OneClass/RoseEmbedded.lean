/-
Roses are embedded off the parameters at which they rest.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Rose
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ChordCurve

/-!
# Roses are embedded off the rest

Between two junctions a rose is a loop with another time.  The time grows where it does not rest, so
the rose of embedded loops that meet in one point only is embedded off the parameters at which it
rests.

## Main results

* `FurtherProofs.ContactClass.exists_time_rose`: a rose between two junctions.
* `FurtherProofs.ContactClass.isEmbeddedOff_rose`: roses of embedded loops are embedded off the
  rest.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) {m : ℕ}

include hr hr'

/-- The time grows at a parameter at which it does not rest. -/
theorem restTime_lt {u v : ℝ} (huv : u < v) (h : restTime r u ∈ Ioo 0 1 ∨ restTime r v ∈ Ioo 0 1) :
    restTime r u < restTime r v := by
  have hmem : ∀ {x}, restTime r x ∈ Ioo 0 1 → x ∈ Ioo (r / 2) (1 - r / 2) := fun {x} hx => by
    have h1 := (restTime_eq_zero_or_one_iff hr hr' (u := x)).not.1 (not_or.2 ⟨hx.1.ne', hx.2.ne⟩)
    push Not at h1
    exact h1
  have hm := strictMonoOn_restTime hr hr'
  rcases h with h | h
  · have hu := hmem h
    rcases le_total v (1 - r / 2) with hv | hv
    · exact hm ⟨hu.1.le, hu.2.le⟩ ⟨(hu.1.trans huv).le, hv⟩ huv
    · rw [restTime_eq_one hr hr' hv]
      exact h.2
  · have hv := hmem h
    rcases le_total (r / 2) u with hu | hu
    · exact hm ⟨hu, (huv.trans hv.2).le⟩ ⟨hv.1.le, hv.2.le⟩ huv
    · rw [restTime_eq_zero hr hr' hu]
      exact h.1

/-- The time is monotone. -/
theorem monotone_restTime : Monotone (restTime r) := by
  intro u v huv
  rcases le_total u (r / 2) with hu | hu
  · rw [restTime_eq_zero hr hr' hu]
    exact (restTime_mem hr hr' v).1
  rcases le_total (1 - r / 2) v with hv | hv
  · rw [restTime_eq_one hr hr' hv]
    exact (restTime_mem hr hr' u).2
  · exact (strictMonoOn_restTime hr hr').monotoneOn ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ huv

/-- The time takes all values. -/
theorem exists_restTime_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, restTime r u = t := by
  refine intermediate_value_Icc zero_le_one contDiff_restTime.continuous.continuousOn ?_
  rwa [restTime_eq_zero hr hr' (half_pos hr).le, restTime_eq_one hr hr' (by linarith)]

/-- Where it rests a rose is at the common point of the loops. -/
theorem rose_eq_of_mem_restSet {X : Type*} {F : ZMod m → ℝ → X} {w : X} (h0 : ∀ i, F i 0 = w)
    (h1 : ∀ i, F i 1 = w) {x : ℝ} (hx : x ∈ restSet r m) : rose r F x = w := by
  rw [rose]
  rcases hx with hx | hx
  · rw [restTime_eq_zero hr hr' hx, h0]
  · rw [restTime_eq_one hr hr' hx, h1]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : ZMod m → ℝ → M} {w : M} (h0 : ∀ i, F i 0 = w) (h1 : ∀ i, F i 1 = w)
  (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (F i))

include h0 h1 hF

/-- **The velocity of a rose** is that of the loop, times the speed of the time. -/
theorem mfderiv_rose {k : ℤ} {x : ℝ} (hx : m * x / (2 * π) - k ∈ Ico (0 : ℝ) 1) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (rose r F) x (1 : ℝ)) =
      (deriv (restTime r) (m * x / (2 * π) - k) * (m / (2 * π))) •
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F k)
          (restTime r (m * x / (2 * π) - k)) (1 : ℝ)) := by
  obtain ⟨l, hl, h⟩ := exists_eventually_rose_eq (m := m) hr hr' x
  obtain rfl : l = k := by
    have h2 : (l : ℝ) < k + 1 := by linarith [hl.1, hx.2]
    have h3 : (k : ℝ) < l + 1 := by linarith [hl.2, hx.1]
    norm_cast at h2 h3
    omega
  have h2 : HasDerivAt (fun y : ℝ => m * y / (2 * π) - l) (m / (2 * π)) x := by
    simpa using (((hasDerivAt_id x).const_mul (m : ℝ)).div_const (2 * π)).sub_const (l : ℝ)
  have h3 : HasDerivAt (fun y : ℝ => restTime r (m * y / (2 * π) - l))
      (deriv (restTime r) (m * x / (2 * π) - l) * (m / (2 * π))) x :=
    ((contDiff_restTime.differentiable (by simp) _).hasDerivAt).comp x h2
  rw [EventuallyEq.mfderiv_eq (h h0 h1)]
  have h4 := mfderiv_comp_apply (f := fun y : ℝ => restTime r (m * y / (2 * π) - l)) x
    ((hF l).mdifferentiableAt (by simp)) h3.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h4
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F l) (restTime r (m * x / (2 * π) - l))
  have h5 : fderiv ℝ (fun y : ℝ => restTime r (m * y / (2 * π) - l)) x (1 : ℝ) = _ :=
    fderiv_apply_one_eq_deriv.trans h3.deriv
  have h6 : ∀ c : ℝ, D c = c • D 1 := fun c => by rw [← map_smul, smul_eq_mul, mul_one]
  exact h4.trans ((congrArg D h5).trans (h6 _))

/-- **A rose between two junctions** is a loop with another time, which grows where the rose is not
at the common point of the loops. -/
theorem exists_time_rose [NeZero m] (k : ℤ) : ∃ t : ℝ → ℝ, Monotone t ∧ t (2 * π * k / m) = 0 ∧
    t (2 * π * (k + 1) / m) = 1 ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (2 * π * k / m) (2 * π * (k + 1) / m), t x = u) ∧
    ∀ x ∈ Icc (2 * π * k / m) (2 * π * (k + 1) / m), t x ∈ Icc (0 : ℝ) 1 ∧
      rose r F x = F k (t x) ∧ (rose r F x ≠ w → (∀ y > x, t x < t y) ∧ (∀ y < x, t y < t x) ∧
        ∃ c : ℝ, c ≠ 0 ∧ (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (rose r F) x (1 : ℝ)) =
            c • (show EuclideanSpace ℝ (Fin 3) from
              mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F k) (t x) (1 : ℝ))) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hpi := Real.pi_pos
  have hs : ∀ u : ℝ, m * (2 * π * (k + u) / m) / (2 * π) - k = u := fun u => by
    field_simp
    ring
  have hmono : StrictMono fun x : ℝ => m * x / (2 * π) - k := fun x y hxy =>
    sub_lt_sub_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hm) (by positivity)) _
  have hs0 := hs 0
  rw [add_zero] at hs0
  refine ⟨fun x => restTime r (m * x / (2 * π) - k), (monotone_restTime hr hr').comp
    hmono.monotone, ?_, ?_, fun u hu => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [hs0, restTime_eq_zero hr hr' (half_pos hr).le]
  · dsimp only
    rw [hs, restTime_eq_one hr hr' (by linarith)]
  · obtain ⟨s, hs', rfl⟩ := exists_restTime_eq hr hr' hu
    refine ⟨2 * π * (k + s) / m, ⟨?_, ?_⟩, by dsimp only; rw [hs]⟩
    · rw [← hmono.le_iff_le, hs, hs0]
      exact hs'.1
    · rw [← hmono.le_iff_le, hs, hs]
      exact hs'.2
  · have hx' : m * x / (2 * π) - k ∈ Icc (0 : ℝ) 1 :=
      ⟨hs0.ge.trans (hmono.monotone hx.1), (hmono.monotone hx.2).trans (hs 1).le⟩
    have h : rose r F x = F k (restTime r (m * x / (2 * π) - k)) := by
      have h := rose_apply hr hr' h0 h1 k hx'
      rwa [add_sub_cancel, show 2 * π * (m * x / (2 * π)) / m = x by field_simp] at h
    refine ⟨restTime_mem hr hr' _, h, fun hxw => ?_⟩
    have ht : restTime r (m * x / (2 * π) - k) ∈ Ioo (0 : ℝ) 1 := by
      have h2 := restTime_mem hr hr' (m * x / (2 * π) - k)
      exact ⟨lt_of_le_of_ne h2.1 fun h3 => hxw (by rw [h, ← h3, h0]),
        lt_of_le_of_ne h2.2 fun h3 => hxw (by rw [h, h3, h1])⟩
    have ht' := (restTime_eq_zero_or_one_iff hr hr').not.1 (not_or.2 ⟨ht.1.ne', ht.2.ne⟩)
    push Not at ht'
    exact ⟨fun y hy => restTime_lt hr hr' (hmono hy) (Or.inl ht),
      fun y hy => restTime_lt hr hr' (hmono hy) (Or.inr ht), _,
      (mul_pos (deriv_restTime_pos hr hr' ht') (by positivity)).ne',
      mfderiv_rose hr hr' h0 h1 hF ⟨hx'.1, by linarith [ht'.2]⟩⟩

/-- **Roses of embedded loops** that meet in one point only are embedded off the rest. -/
theorem isEmbeddedOff_rose [NeZero m]
    (hF' : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F i) u ≠ 0)
    (hinj : ∀ i j, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, F i u = F j u' → i = j ∧ u = u') :
    IsEmbeddedOff (rose r F) (restSet r m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hoff : ∀ {x}, x ∉ restSet r m → restTime r (Int.fract (m * x / (2 * π))) ∈ Ioo 0 1 :=
    fun {x} hx => by
      have h := (restTime_eq_zero_or_one_iff hr hr').not.2 hx
      have h2 := restTime_mem hr hr' (Int.fract (m * x / (2 * π)))
      exact ⟨lt_of_le_of_ne h2.1 fun h3 => h (Or.inl h3.symm),
        lt_of_le_of_ne h2.2 fun h3 => h (Or.inr h3)⟩
  have key : ∀ {u v}, u ∉ restSet r m → rose r F u = rose r F v →
      ∃ k : ℤ, v = u + k * (2 * π) := fun {u v} hu h => by
    obtain ⟨h2, h3⟩ := hinj _ _ _ (hoff hu) _ (restTime_mem hr hr' _) h
    have h4 : Int.fract (m * u / (2 * π)) = Int.fract (m * v / (2 * π)) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h5 | h5
      · exact (restTime_lt hr hr' h5 (Or.inl (hoff hu))).ne h3
      · exact (restTime_lt hr hr' h5 (Or.inr (hoff hu))).ne' h3
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    obtain ⟨k, hk⟩ := h2
    refine ⟨k, ?_⟩
    have h5 : m * v / (2 * π) - m * u / (2 * π) = m * k := by
      have h6 := Int.floor_add_fract (m * u / (2 * π))
      have h7 := Int.floor_add_fract (m * v / (2 * π))
      have h8 : ((⌊m * v / (2 * π)⌋ - ⌊m * u / (2 * π)⌋ : ℤ) : ℝ) = m * k := by
        rw [hk]
        push_cast
        ring
      push_cast at h8
      linarith
    field_simp at h5
    linarith
  refine ⟨contMDiff_rose hr hr' h0 h1 fun i _ _ => (hF i).contMDiffAt, rose_add,
    fun x hx h => ?_, fun u v h => ?_⟩
  · have h2 := mfderiv_rose hr hr' h0 h1 hF (x := x) (k := ⌊m * x / (2 * π)⌋)
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have h3 : x ∉ restSet r m := hx
    rw [restSet, mem_ofPred_eq, not_or, not_le, not_le] at h3
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F ⌊m * x / (2 * π)⌋)
      (restTime r (m * x / (2 * π) - ⌊m * x / (2 * π)⌋))
    have h4 : (deriv (restTime r) (Int.fract (m * x / (2 * π))) * (m / (2 * π))) • D 1 = 0 :=
      h2.symm.trans (DFunLike.congr_fun h (1 : ℝ))
    have h5 : D = 0 := ContinuousLinearMap.ext_ring ((smul_eq_zero.1 h4).resolve_left
      (mul_pos (deriv_restTime_pos hr hr' h3) (by positivity)).ne')
    exact hF' _ _ (restTime_mem hr hr' _) h5
  · by_cases hu : u ∈ restSet r m
    · by_cases hv : v ∈ restSet r m
      · exact Or.inr ⟨hu, hv⟩
      · obtain ⟨k, hk⟩ := key hv h.symm
        exact Or.inl ⟨-k, by push_cast; linarith⟩
    · exact Or.inl (key hu h)

end FurtherProofs.ContactClass
