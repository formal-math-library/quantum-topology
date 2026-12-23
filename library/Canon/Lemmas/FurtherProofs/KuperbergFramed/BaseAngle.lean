/-
The angle between the phases of a change of a framing at the base point of a circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedZeros
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PlaneAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SaddleTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceParam
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TurnPhase

/-!
# The angle between the phases at a base point

Two framings have fans for the same circles on one side of a surface, up to homotopy. Around the
base point of a circle their combings turn in the same way, so the two phases of the change from the
first framing to the second one differ by a continuous angle, which is small along the circle.

## Main results

* `FurtherProofs.KuperbergFramed.isAngle_phase_mul_conj`: the angle between the phases at a point.
* `FurtherProofs.KuperbergFramed.exists_baseAngle`: the angle around a base point.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion ComplexConjugate

namespace FurtherProofs.KuperbergFramed

/-- **Two continuous angles on half discs** with small values on the axis form one angle. -/
theorem exists_isAngle_disc {r : ℝ} {f : ℂ → ℂ} {a b : ℂ → ℝ}
    (ha : ContinuousOn a {z | z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ z.im})
    (hb : ContinuousOn b {z | z ≠ 0 ∧ ‖z‖ < r ∧ z.im ≤ 0})
    (haf : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → 0 ≤ z.im → IsAngle (f z).re (f z).im (a z))
    (hbf : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → z.im ≤ 0 → IsAngle (f z).re (f z).im (b z))
    (ha0 : ∀ x : ℝ, x ≠ 0 → |x| < r → |a x| < 1 / 2)
    (hb0 : ∀ x : ℝ, x ≠ 0 → |x| < r → |b x| < 1 / 2) :
    ∃ d : ℂ → ℝ, ContinuousOn d {z | z ≠ 0 ∧ ‖z‖ < r} ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < r → IsAngle (f z).re (f z).im (d z)) ∧
      ∀ x : ℝ, x ≠ 0 → |x| < r → |d x| < 1 / 2 := by
  classical
  refine ⟨fun z => if 0 ≤ z.im then a z else b z, ContinuousOn.if ?_ ?_ ?_, fun z h0 hz => ?_,
    fun x h0 hx => ?_⟩
  · rintro z ⟨⟨h0, hz⟩, h1⟩
    rw [Complex.frontier_setOfPred_le_im] at h1
    have hx : (z.re : ℂ) = z := Complex.ext rfl h1.symm
    have h2 : z.re ≠ 0 := fun h => h0 (by rw [← hx, h, Complex.ofReal_zero])
    have h3 : |z.re| < r := (Complex.abs_re_le_norm z).trans_lt hz
    have h4 := abs_lt.1 (ha0 _ h2 h3)
    have h5 := abs_lt.1 (hb0 _ h2 h3)
    rw [hx] at h4 h5
    obtain ⟨n, hn⟩ := exists_int_of_isAngle (haf z h0 hz h1.ge) (hbf z h0 hz h1.le)
    have h6 : (n : ℝ) < 1 := by linarith
    have h7 : (-1 : ℝ) < n := by linarith
    have h8 : n < 1 := by exact_mod_cast h6
    have h9 : -1 < n := by exact_mod_cast h7
    rw [hn, show n = 0 by omega, Int.cast_zero, add_zero]
  · refine ha.mono ?_
    rintro z ⟨⟨h0, hz⟩, h1⟩
    exact ⟨h0, hz, (isClosed_le continuous_const Complex.continuous_im).closure_subset h1⟩
  · refine hb.mono ?_
    rintro z ⟨⟨h0, hz⟩, h1⟩
    simp only [not_le] at h1
    rw [Complex.closure_setOfPred_im_lt] at h1
    exact ⟨h0, hz, h1⟩
  · dsimp only
    split_ifs with h
    exacts [haf z h0 hz h, hbf z h0 hz (not_le.1 h).le]
  · dsimp only
    rw [if_pos (Complex.ofReal_im x).ge]
    exact ha0 x h0 hx

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The angle between the phases at a point** of the surface is the difference of the angles of a
tangent vector, seen from the two combings. -/
theorem isAngle_phase_mul_conj {p : M} {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1)
    (hG : ∀ v, G p v = F p (rotor q v)) (hN : gradVec F h p ≠ 0) {v : TangentSpace (𝓡 3) p}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p v = 0) {a a' : ℝ}
    (ha : IsAngle (turnVector F h p v).re (turnVector F h p v).im a)
    (ha' : IsAngle (turnVector G h p v).re (turnVector G h p v).im a') :
    IsAngle (phase q (unitNormal F h p) * conj (phase q (-unitNormal F h p))).re
      (phase q (unitNormal F h p) * conj (phase q (-unitNormal F h p))).im (a - a') := by
  have key := turnVector_of_rotor hq hG hN hv
  set P := phase q (unitNormal F h p) * conj (phase q (-unitNormal F h p)) with hP
  have hne : turnVector F h p v ≠ 0 := ne_zero_of_isAngle ha
  have hr : 0 < 1 - unitNormal F h p 0 ^ 2 := by
    have h1 := norm_sq_three (unitNormal F h p)
    rw [norm_unitNormal hN, one_pow] at h1
    have hg (i) : frameGradient F h p i = ‖gradVec F h p‖ * unitNormal F h p i :=
      (congrArg (· i) (norm_smul_unitNormal hN)).symm
    have h5 := sq_nonneg (unitNormal F h p 1)
    have h6 := sq_nonneg (unitNormal F h p 2)
    refine lt_of_le_of_ne (by linarith) fun h0 => hne ?_
    have hN1 : unitNormal F h p 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hN2 : unitNormal F h p 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h2 := (mfderiv_eq_sum_frameGradient F h p v).symm.trans hv
    rw [Fin.sum_univ_three, hg 1, hg 2, hN1, hN2, hg 0, mul_zero, mul_zero, mul_zero, add_zero,
      add_zero] at h2
    have h4 : (F p).symm v 0 = 0 := (mul_eq_zero.1 h2).resolve_right
      (mul_ne_zero (norm_ne_zero_iff.2 hN) fun h3 => by norm_num [h3] at h0)
    simp [turnVector, h4, hg, hN1, hN2, Complex.ext_iff]
  have h2 : IsAngle (conj P * turnVector F h p v).re (conj P * turnVector F h p v).im a' := by
    have e : conj P * turnVector F h p v =
        ((1 - unitNormal F h p 0 ^ 2 : ℝ) : ℂ) * turnVector G h p v := by
      rw [← key, hP, map_mul, Complex.conj_conj]
    rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact isAngle_pos_mul ha' hr
  have h4 : P = ((‖turnVector F h p v‖ ^ 2)⁻¹ : ℝ) *
      (turnVector F h p v * conj (conj P * turnVector F h p v)) := by
    have h5 : (‖turnVector F h p v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
    rw [map_mul, Complex.conj_conj]
    push_cast
    field_simp
    linear_combination (-P) * Complex.mul_conj' (turnVector F h p v)
  rw [h4, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact isAngle_pos_mul (isAngle_sub h2 ha) (by positivity)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The directions of a surface chart at a zero of the combing**, in the plane of the last two
vectors of the frame. -/
theorem frameGradient_mul_det_pos (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {X : VecThree → M} (hX : IsSurfaceChart o h X) {v : VecThree} (hv : v 2 = 0)
    (hz : IsCombingZero F h (X v)) (h0 : frameGradient F h (X v) 0 ≠ 0) :
    0 < frameGradient F h (X v) 0 * (frameColumn F X 0 v 1 * frameColumn F X 1 v 2 -
      frameColumn F X 0 v 2 * frameColumn F X 1 v 1) := by
  have hk (k : Fin 3) (hk : k ≠ 2) : frameColumn F X k v 0 = 0 := by
    have e := sum_frameColumn_mul_frameGradient (F := F) hh hX hv hk
    rw [Fin.sum_univ_three, hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero] at e
    exact (mul_eq_zero.1 e).resolve_right h0
  have hd := det_frameColumn_pos hF hX v
  rw [hk 0 (by decide), hk 1 (by decide), zero_mul, zero_mul, sub_zero, zero_add] at hd
  have h2 := sum_frameColumn_two_nonneg (F := F) hh hX hv
  rw [Fin.sum_univ_three, hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero] at h2
  have h3 := left_ne_zero_of_mul hd.ne'
  have h4 := mul_pos (h2.lt_of_ne (mul_ne_zero h3 h0).symm) hd
  have h5 : 0 < frameColumn F X 2 v 0 ^ 2 := by positivity
  refine pos_of_mul_pos_right (a := frameColumn F X 2 v 0 ^ 2) ?_ h5.le
  linarith

/-- **The angle between the phases around a base point.** Two framings with fans for the same
circles differ by unit quaternions. Near the base point of a circle the two phases of these
quaternions at the normal of the surface differ by a continuous angle, which is small along the
circle. -/
theorem exists_baseAngle [T2Space M] {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
    {f : M → ℍ[ℝ]} (hF : HasLooseFan o h σ γ χ F) (hG : HasLooseFan o h σ γ χ G)
    (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : Continuous χ) {j : Fin g}
    (hoff : ∀ v, ‖v‖ ≤ 1 → χ v ≠ γ j 1) (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (γ j))
    (hγ0 : ∀ z, h (γ j z) = 0) (hf1 : ∀ p, Quaternion.normSq (f p) = 1)
    (hGF : ∀ p v, G p v = F p (rotor (f p) v)) :
    ∃ U ∈ 𝓝 (γ j 1), ∃ D : M → ℝ, ContinuousOn D (({p | h p = 0} ∩ U) \ {γ j 1}) ∧
      (∀ p ∈ U, h p = 0 → p ≠ γ j 1 → IsAngle
        (phase (f p) (unitNormal F h p) * conj (phase (f p) (-unitNormal F h p))).re
        (phase (f p) (unitNormal F h p) * conj (phase (f p) (-unitNormal F h p))).im (D p)) ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℝ), |D (γ j (Circle.exp τ))| < 1 / 2 := by
  obtain ⟨X, Ψ, w, hX, hX0, hw, hΨ, hΨ0, hΨ', hΨγ⟩ :=
    exists_surfaceParam o hh hγ hγ0 (hreg _ (hγ0 1))
  obtain ⟨ι, hι, hι'⟩ := exists_surfaceInverse hX hw hΨ hΨ0 hΨ'
  set κ : ℂ → M := fun z => X (planePoint (Ψ z)) with hκdef
  have hκ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ 0 :=
    hX.1.contMDiffAt.comp 0 (planePoint.contDiff.contDiffAt.comp 0 hΨ).contMDiffAt
  have hκh (z : ℂ) : h (κ z) = 0 := by
    rw [← sign_eq_zero_iff, hX.2.2.2, planePoint_apply_two, sign_zero]
  have hκ0 : κ 0 = γ j 1 := by
    rw [← hX0, hκdef]
    simp [hΨ0]
  have hκ' : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) κ 0 ((mfderiv (𝓡 3) (𝓡 3) X (planePoint (Ψ 0))).comp
      (planePoint.comp (w • (1 : ℂ →L[ℝ] ℂ)))) :=
    HasMFDerivAt.comp 0 (hX.1.mdifferentiableAt (by simp)).hasMFDerivAt
      (hasMFDerivAt_iff_hasFDerivAt.2 (planePoint.hasFDerivAt.comp 0 hΨ'))
  -- the angles of the real direction, seen from the combing of a framing
  have turn {K : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hK : HasLooseFan o h σ γ χ K) :
      ∃ r > 0, ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ a : ℂ → ℝ,
        ContinuousOn a {z | z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ ε * z.im} ∧
        (∀ z : ℂ, z ≠ 0 → ‖z‖ < r → 0 ≤ ε * z.im →
          IsAngle (turnVector K h (κ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ z (1 : ℂ))).re
            (turnVector K h (κ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ z (1 : ℂ))).im (a z)) ∧
        ∀ x : ℝ, x ∈ Ioo 0 r → |a x| < 1 / 4 ∧ |a (-x) - ε / 2| < 1 / 4 := by
    obtain ⟨hKo, δ, hδ, hKp⟩ := hK.exists_isSidePinned
    refine hK.exists_turn hσ hh hχ hoff hκ (.of_forall hκh) hΨγ contDiffAt_id rfl (by simp)
      ((K (κ 0)).apply_symm_apply _) ((K (κ 0)).apply_symm_apply _) ?_
    have hz := hKp.zero j
    rw [← hκ0] at hz
    have h1 := frameGradient_mul_det_pos hKo hh hX (planePoint_apply_two (Ψ 0)) hz.1
      (right_ne_zero_of_mul hz.2.ne')
    have h2 (u : ℂ) (i : Fin 3) : (K (κ 0)).symm (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ 0 u) i =
        (w * u).re * frameColumn K X 0 (planePoint (Ψ 0)) i +
          (w * u).im * frameColumn K X 1 (planePoint (Ψ 0)) i := by
      have h3 : planePoint (w * u) = (w * u).re • EuclideanSpace.single 0 1 +
          (w * u).im • EuclideanSpace.single 1 1 := by
        ext k
        fin_cases k <;> simp [planePoint_apply]
      let L : VecThree →ₗ[ℝ] VecThree := (K (κ 0)).symm.toLinearMap ∘ₗ
        (mfderiv (𝓡 3) (𝓡 3) X (planePoint (Ψ 0))).toLinearMap
      have h4 : (K (κ 0)).symm (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ 0 u) = L (planePoint (w * u)) := by
        rw [hκ'.mfderiv]
        rfl
      rw [h4, h3, map_add, map_smul, map_smul]
      rfl
    rw [h2, h2, h2, h2]
    have h5 : 0 < w.re * w.re + w.im * w.im := Complex.normSq_apply w ▸ Complex.normSq_pos.2 hw
    refine (mul_pos h5 h1).trans_eq ?_
    simp only [mul_one, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_sub, add_zero, hκdef]
    ring
  obtain ⟨r₁, hr₁, hF1⟩ := turn hF
  obtain ⟨r₂, hr₂, hG1⟩ := turn hG
  obtain ⟨r₃, hr₃, hd⟩ := Metric.eventually_nhds_iff.1
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hκ.of_le (m := 1) (by simp)))
  set r := min (min r₁ r₂) r₃ with hr
  have hN (p : M) (hp : h p = 0) : gradVec F h p ≠ 0 := fun h0 => hreg p hp <| by
    ext v
    refine (mfderiv_eq_sum_frameGradient F h p v).trans ?_
    simp only [← gradVec_apply, h0, PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
    rfl
  -- the angles between the phases on the half discs
  let P : M → ℂ := fun p => phase (f p) (unitNormal F h p) * conj (phase (f p) (-unitNormal F h p))
  have half (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ∃ d : ℂ → ℝ,
      ContinuousOn d {z | z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ ε * z.im} ∧
      (∀ z, z ≠ 0 → ‖z‖ < r → 0 ≤ ε * z.im → IsAngle (P (κ z)).re (P (κ z)).im (d z)) ∧
      ∀ x : ℝ, x ≠ 0 → |x| < r → |d x| < 1 / 2 := by
    obtain ⟨a, ha, ha', ha0⟩ := hF1 ε hε
    obtain ⟨b, hb, hb', hb0⟩ := hG1 ε hε
    have h1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨fun z => a z - b z, (ha.mono fun z hz => ⟨hz.1, hz.2.1.trans_le h1, hz.2.2⟩).sub
      (hb.mono fun z hz => ⟨hz.1, hz.2.1.trans_le h2, hz.2.2⟩), fun z h0 hz h3 => ?_,
      fun x h0 hx => ?_⟩
    · refine isAngle_phase_mul_conj (hf1 _) (hGF _) (hN _ (hκh z)) ?_
        (ha' z h0 (hz.trans_le h1) h3) (hb' z h0 (hz.trans_le h2) h3)
      have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) κ z := (hd (by
        rw [dist_zero_right]
        exact hz.trans_le (min_le_right _ _))).mdifferentiableAt (by simp)
      have h5 := mfderiv_comp z (g := h) (f := κ) (hh.mdifferentiableAt (by simp)) h4
      have h6 : h ∘ κ = fun _ => 0 := funext hκh
      rw [h6, mfderiv_const] at h5
      exact (DFunLike.congr_fun h5 (1 : ℂ)).symm
    · have h3 := hx.trans_le h1
      have h4 := hx.trans_le h2
      rcases h0.lt_or_gt with h5 | h5
      · rw [abs_of_neg h5] at h3 h4
        have h6 := abs_lt.1 (ha0 (-x) ⟨neg_pos.2 h5, h3⟩).2
        have h7 := abs_lt.1 (hb0 (-x) ⟨neg_pos.2 h5, h4⟩).2
        push_cast [neg_neg] at h6 h7
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      · rw [abs_of_pos h5] at h3 h4
        have h6 := abs_lt.1 (ha0 x ⟨h5, h3⟩).1
        have h7 := abs_lt.1 (hb0 x ⟨h5, h4⟩).1
        exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, ha', ha0⟩ := half 1 (.inl rfl)
  obtain ⟨b, hb, hb', hb0⟩ := half (-1) (.inr rfl)
  simp only [one_mul, neg_mul, Left.nonneg_neg_iff] at ha ha' hb hb'
  obtain ⟨d, hdc, hda, hd0⟩ := exists_isAngle_disc ha hb ha' hb' ha0 hb0
  -- the angle on the surface
  have hrpos : 0 < r := lt_min (lt_min hr₁ hr₂) hr₃
  have hι0 : ι (γ j 1) = 0 := by
    rw [← hκ0]
    exact hι'.self_of_nhds
  rw [hX0] at hι
  have hU : ∀ᶠ p in 𝓝 (γ j 1), ‖ι p‖ < r :=
    hι.self_of_nhds.1.norm.eventually_lt_const (by simpa [hι0] using hrpos)
  have hne {p : M} (hp : h p = 0 → κ (ι p) = p) (hp0 : h p = 0) (hp1 : p ≠ γ j 1) : ι p ≠ 0 :=
    fun h0 => hp1 (by rw [← hp hp0, h0, hκ0])
  refine ⟨_, hι.and hU, fun p => d (ι p), fun p hp => ?_, fun p hp hp0 hp1 => ?_, ?_⟩
  · refine (ContinuousAt.comp (f := ι) (hdc.continuousAt ?_) hp.1.2.1.1).continuousWithinAt
    exact (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨hne hp.1.2.1.2 hp.1.1 hp.2, hp.1.2.2⟩
  · have h1 := hda (ι p) (hne hp.1.2 hp0 hp1) hp.2
    have h2 : κ (ι p) = p := hp.1.2 hp0
    rwa [h2] at h1
  · have h1 : ∀ᶠ τ : ℝ in 𝓝 0, ι (κ τ) = τ :=
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).eventually hι'
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds hΨγ, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hrpos)] with τ h1 h2 h3 h4
    rw [← h2, h1]
    exact hd0 τ h3 (by simpa using h4)

end FurtherProofs.KuperbergFramed
