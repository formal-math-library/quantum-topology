import Canon.Lemmas.FloerAnalysis.SpinClass.LiftTransport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.GaugeClutch
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.SlabCutoffs

/-!
# The angle on a window

In the slab the normal of one adjusted lift is that of the other turned by a local angle whose
wedge with the differential of the time step is that of the window
(`FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_angle`,
`FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.wedge_angle_eq`).
-/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Manifold Matrix Module PoleDegree EulerVect ComplexConjugate SeibergWitten
  HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

open _root_.FloerAnalysis.SpinPairing

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) R3 ∞ e univ} {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {B : F.Bands (frameMap he)} {i : Fin g}

omit [T2Space M] in
/-- The boxes lie in the strip. -/
theorem mem_slabStrip_of_box {z : R3} (hz : z 0 ∈ Icc (B.ε i / 8) (7 * B.ε i / 8)) :
    z ∈ slabStrip B i :=
  show |z 0| < B.ε i from
    abs_lt.2 ⟨by linarith [hz.1, B.ε_pos i], by linarith [hz.2, B.ε_pos i]⟩

/-- What holds at the points of the coordinates near `z` holds near the point. -/
theorem eventually_slabPoint {z : R3} (hz : z ∈ slabStrip B i) {p : M → Prop}
    (h : ∀ᶠ x in 𝓝 z, p (slabPoint B i x)) : ∀ᶠ y in 𝓝 (slabPoint B i z), p y := by
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 h
  refine eventually_of_mem ((isOpen_image_slabPoint (hUo.inter (isOpen_slabStrip B i))
    inter_subset_right).mem_nhds ⟨z, ⟨hzU, hz⟩, rfl⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hU x hx.1

/-- A function which in the coordinates is near `z` a constant has no derivatives there. -/
theorem frameDeriv_eq_zero_of_slab {z : R3} (hz : z ∈ slabStrip B i) {f : M → ℝ} {c : ℝ}
    (h : ∀ᶠ x in 𝓝 z, f (slabPoint B i x) = c) (k : Fin 3) :
    frameDeriv e k f (slabPoint B i z) = 0 :=
  frameDeriv_eq_zero_of_eventually_const e (eventually_slabPoint hz h) k

omit [T2Space M] in
/-- Off the middle half of a turn the staircase is locally constant. -/
theorem eventually_staircase_const {x : ℝ} (hx : x ∈ Ico 0 (2 * π))
    (h : x ∉ Icc (π / 2) (3 * π / 2)) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, staircase y = c := by
  have hπ := Real.pi_pos
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · refine ⟨0, eventually_of_mem (Ioo_mem_nhds (show -(π / 2) < x by linarith [hx.1]) h)
      fun y hy => ?_⟩
    rw [staircase_eq (n := 0) (by simp; linarith [hy.1]) (by simp; linarith [hy.2]),
      turnStep_eq_zero (by simp; linarith [hy.2])]
    simp
  · refine ⟨1, eventually_of_mem (Ioo_mem_nhds h (show x < 5 * π / 2 by linarith [hx.2]))
      fun y hy => ?_⟩
    rw [staircase_eq (n := 0) (by simp; linarith [hy.1]) (by simp; linarith [hy.2]),
      turnStep_eq_one (by simp; linarith [hy.1])]
    simp

/-- **The differential of the angle on a window.**  A function which is in the coordinates the
angle of the staircase has, in the wedge with any differential, that of the bump times the
step. -/
theorem wedge_angle_eq {a m : ℤ} {φ Fi Q : M → ℝ} (hw : IsWindow B i a φ Fi Q) (P : M → ℝ)
    {z : R3} (hz0 : z 0 ∈ Ioo (B.ε i / 5) (3 * B.ε i / 5))
    (hz1 : z 1 ∈ Ioo (2 / 3 : ℝ) (11 / 4)) (hz2 : z 2 ∈ Ico 0 (2 * π)) {t : M → ℝ}
    (ht : ∀ᶠ x in 𝓝 z, t (slabPoint B i x) = -(4 * π * m * staircase (x 2))) (l : Fin 3) :
    -(4 * π * m) * (φ (slabPoint B i z) *
        (frameDeriv e (l + 1) P (slabPoint B i z) * frameDeriv e (l + 2) Q (slabPoint B i z) -
          frameDeriv e (l + 2) P (slabPoint B i z) * frameDeriv e (l + 1) Q (slabPoint B i z))) =
      frameDeriv e (l + 1) P (slabPoint B i z) * frameDeriv e (l + 2) t (slabPoint B i z) -
        frameDeriv e (l + 2) P (slabPoint B i z) * frameDeriv e (l + 1) t (slabPoint B i z) := by
  have hπ := Real.pi_pos
  have hzs : z ∈ slabStrip B i :=
    mem_slabStrip_of_box ⟨by linarith [hz0.1, B.ε_pos i], by linarith [hz0.2, B.ε_pos i]⟩
  have hz2c : Continuous fun z : R3 => z 2 := by fun_prop
  have hflat : z 2 ∉ Icc (π / 2) (3 * π / 2) → ∀ j, frameDeriv e j t (slabPoint B i z) = 0 := by
    intro h j
    obtain ⟨c, hc⟩ := eventually_staircase_const hz2 h
    refine frameDeriv_eq_zero_of_slab hzs (c := -(4 * π * m * c)) ?_ j
    filter_upwards [ht, hz2c.continuousAt.eventually hc] with x hx hx'
    rw [hx, hx']
  by_cases hmid : z 2 ∈ Icc (π / 4) (7 * π / 4)
  · have htQ : t =ᶠ[𝓝 (slabPoint B i z)] fun y => -(4 * π * m) * Q y := by
      refine eventually_slabPoint hzs ?_
      filter_upwards [ht, hw.step_eq z
          ⟨by linarith [hz0.1, B.ε_pos i], by linarith [hz0.2, B.ε_pos i]⟩
          ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
          ⟨by linarith [hmid.1], by linarith [hmid.2]⟩,
        hz2c.continuousAt.eventually (Ioo_mem_nhds (show 0 < z 2 by linarith [hmid.1]) hz2.2)]
        with x hx hxQ hx2
      rw [Function.comp_apply] at hxQ
      rw [hx, hxQ, staircase_eq (n := 0) (by simp; linarith [hx2.1]) (by simp; linarith [hx2.2])]
      push_cast
      ring_nf
    have hdt : ∀ j, frameDeriv e j t (slabPoint B i z) =
        -(4 * π * m) * frameDeriv e j Q (slabPoint B i z) := fun j => by
      rw [frameDeriv, htQ.mfderiv_eq]
      have := frameDeriv_mul_real (e := e) j (p := fun _ => -(4 * π * (m : ℝ))) (q := Q)
        mdifferentiableAt_const ((hw.smooth_step (slabPoint B i z)).mdifferentiableAt (by simp))
      rw [frameDeriv_eq_zero_of_eventually_const e (f := fun _ : M => -(4 * π * (m : ℝ)))
        EventuallyEq.rfl j, zero_mul, add_zero] at this
      exact this
    by_cases hin : z 2 ∈ Icc (π / 2) (3 * π / 2)
    · rw [hw.eq_one z ⟨hz0.1.le, hz0.2.le⟩ ⟨hz1.1.le, hz1.2.le⟩ hin, hdt, hdt]
      ring
    · rw [hflat hin, hflat hin]
      linear_combination
        φ (slabPoint B i z) * frameDeriv e (l + 1) P (slabPoint B i z) *
            ((hdt (l + 2)).symm.trans (hflat hin _)) -
          φ (slabPoint B i z) * frameDeriv e (l + 2) P (slabPoint B i z) *
            ((hdt (l + 1)).symm.trans (hflat hin _))
  · have hin : z 2 ∉ Icc (π / 2) (3 * π / 2) := fun h =>
      hmid ⟨by linarith [h.1], by linarith [h.2]⟩
    have hφ0 : φ (slabPoint B i z) = 0 := by_contra fun h => by
      obtain ⟨z', hz', e'⟩ := hw.mem_box _ h
      have h0' : z' 0 ∈ Icc (B.ε i / 8) (7 * B.ε i / 8) := hz' 0
      have h2' : z' 2 ∈ Icc (π / 4) (7 * π / 4) := hz' 2
      obtain ⟨-, -, j, e2⟩ := eq_of_slabPoint hzs (mem_slabStrip_of_box h0') e'.symm
      have hj : |(j : ℝ)| * (2 * π) < 1 * (2 * π) := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, one_mul, abs_of_pos Real.two_pi_pos, abs_lt]
        exact ⟨by linarith [hz2.2, h2'.1], by linarith [hz2.1, h2'.2]⟩
      have hj0 : j = 0 := Int.abs_lt_one_iff.1
        (by exact_mod_cast lt_of_mul_lt_mul_right hj Real.two_pi_pos.le)
      rw [hj0, Int.cast_zero, zero_mul, add_zero] at e2
      exact hmid (e2 ▸ h2')
    rw [hφ0, hflat hin, hflat hin]
    ring

/-- **The local angle.**  Near a point of the slab the normal of the first adjusted lift is that
of the second turned by a smooth function which is the angle of the staircase in the
coordinates. -/
theorem exists_angle {u : (x : M) → TangentSpace (𝓡 3) x} (h0 : ∀ x, frameMap he x (u x) ≠ 0)
    {t₁ t₂ : M → ℂ × ℂ} {m : ℤ}
    (hU : ∀ z : R3, z 0 ∈ Icc (B.ε i / 8) (7 * B.ε i / 8) → z 1 ∈ Icc (7 / 12) (17 / 6) →
      (IsSpinor (frameMap he (slabPoint B i z) (u (slabPoint B i z))) (t₁ (slabPoint B i z)) ∧
        t₁ (slabPoint B i z) ≠ 0) ∧
      IsSpinor (frameMap he (slabPoint B i z) (u (slabPoint B i z))) (t₂ (slabPoint B i z)) ∧
        t₂ (slabPoint B i z) ≠ 0)
    (hang : ∀ z : R3, z 0 ∈ Icc (B.ε i / 8) (7 * B.ε i / 8) → z 1 ∈ Icc (7 / 12) (17 / 6) →
      conj (spinorFactor (t₂ (slabPoint B i z)) (t₁ (slabPoint B i z))) /
          spinorFactor (t₂ (slabPoint B i z)) (t₁ (slabPoint B i z)) =
        Complex.exp ((-(4 * π * m * staircase (z 2)) : ℝ) * Complex.I))
    {z : R3} (hz0 : z 0 ∈ Ioo (B.ε i / 5) (3 * B.ε i / 5))
    (hz1 : z 1 ∈ Ioo (2 / 3 : ℝ) (11 / 4)) :
    ∃ t : M → ℝ, (∀ᶠ y in 𝓝 (slabPoint B i z), ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ t y) ∧
      (∀ᶠ x in 𝓝 z, t (slabPoint B i x) = -(4 * π * m * staircase (x 2))) ∧
      ∀ᶠ y in 𝓝 (slabPoint B i z), spinorNormal (t₁ y) = Real.cos (t y) • spinorNormal (t₂ y) +
        Real.sin (t y) • (direction he u y ⨯₃ spinorNormal (t₂ y)) := by
  have hε := B.ε_pos i
  have hzs : z ∈ slabStrip B i := mem_slabStrip_of_box ⟨by linarith [hz0.1], by linarith [hz0.2]⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := isLocalDiffeomorphAt_slabPoint hzs
  set t : M → ℝ := fun y => -(4 * π * m * staircase ((Φ.symm y) 2))
  have hst : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x : R3 => -(4 * π * m * staircase (x 2)) :=
    (contDiff_const.mul (contDiff_staircase.comp (contDiff_piLp_apply (p := 2)))).neg.contMDiff
  have hts : ∀ y ∈ Φ.target, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ t y := fun y hy =>
    hst.contMDiffAt.comp (g := fun x : R3 => -(4 * π * (m : ℝ) * staircase (x 2))) (f := Φ.symm) y
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hy))
  have htz : ∀ᶠ x in 𝓝 z, t (slabPoint B i x) = -(4 * π * m * staircase (x 2)) := by
    filter_upwards [Φ.open_source.mem_nhds hzΦ] with x hx
    have hl : Φ.symm (slabPoint B i x) = x := by rw [hΦ hx]; exact Φ.left_inv hx
    simp only [t, hl]
  have hnh : Φ.target ∈ 𝓝 (slabPoint B i z) := by
    rw [hΦ hzΦ]
    exact Φ.open_target.mem_nhds (Φ.map_source hzΦ)
  refine ⟨t, eventually_of_mem hnh hts, htz, ?_⟩
  refine eventually_slabPoint (p := fun y => spinorNormal (t₁ y) =
    Real.cos (t y) • spinorNormal (t₂ y) +
      Real.sin (t y) • (direction he u y ⨯₃ spinorNormal (t₂ y))) hzs ?_
  filter_upwards [htz,
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 0)).mem_nhds hz0,
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 1)).mem_nhds hz1] with x hx h0' h1'
  rw [mem_preimage] at h0' h1'
  set y := slabPoint B i x
  have h := hang x ⟨by linarith [h0'.1], by linarith [h0'.2]⟩
    ⟨by linarith [h1'.1], by linarith [h1'.2]⟩
  obtain ⟨⟨hs₁, hn₁⟩, hs₂, hn₂⟩ := hU x ⟨by linarith [h0'.1], by linarith [h0'.2]⟩
    ⟨by linarith [h1'.1], by linarith [h1'.2]⟩
  rw [← hx] at h
  set c := spinorFactor (t₂ y) (t₁ y)
  have hc0 : c ≠ 0 := spinorFactor_ne_zero (h0 y) hs₂ hn₂ hs₁ hn₁
  have hrot := spinorNormal_mul (h0 y) hs₂ hn₂ hc0
  rw [← eq_spinorFactor (h0 y) hs₂ hn₂ hs₁] at hrot
  have hq : conj c ^ 2 / (Complex.normSq c : ℂ) = Complex.exp ((t y : ℝ) * Complex.I) := by
    rw [← h, ← Complex.mul_conj, sq, mul_comm c]
    exact mul_div_mul_left _ _ ((map_ne_zero (starRingEnd ℂ)).2 hc0)
  have hre : (conj c ^ 2).re / Complex.normSq c = Real.cos (t y) := by
    have := congrArg Complex.re hq
    rwa [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re] at this
  have him : (conj c ^ 2).im / Complex.normSq c = Real.sin (t y) := by
    have := congrArg Complex.im hq
    rwa [Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im] at this
  rw [direction_eq_coordVec he u, hrot, hre, him]

end FurtherProofs.DInvariant.FloerAnalysis.SpinPairing
