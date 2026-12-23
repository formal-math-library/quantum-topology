/-
A motion of the plane which raises a function at unit speed near its zeros.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CapHeight

/-!
# A motion which raises `capHeight`

The flow of the gradient of `capHeight`, divided by the square of its norm, raises `capHeight` at
unit speed near its zeros.

## Main definitions and results

* `FurtherProofs.PropertyP.capField`: the field.
* `FurtherProofs.PropertyP.IsCapFlow`, `FurtherProofs.PropertyP.exists_isCapFlow`: the motion.
* `FurtherProofs.PropertyP.IsCapFlow.fderiv_one_zero`,
  `FurtherProofs.PropertyP.IsCapFlow.det_ne_zero`: its derivative.
-/

open scoped ContDiff Topology NNReal
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The gradient of `capHeight`, divided by the square of its norm. -/
def capField (a : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ capHeight a (1, 0) ^ 2 + fderiv ℝ capHeight a (0, 1) ^ 2)⁻¹ •
    (fderiv ℝ capHeight a (1, 0), fderiv ℝ capHeight a (0, 1))

theorem fderiv_capHeight_apply (a v : ℝ × ℝ) : fderiv ℝ capHeight a v =
    v.1 * fderiv ℝ capHeight a (1, 0) + v.2 * fderiv ℝ capHeight a (0, 1) := by
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
  simp

theorem sq_add_sq_capHeight_pos {a : ℝ × ℝ} (h : capHeight a ≤ 1) :
    0 < fderiv ℝ capHeight a (1, 0) ^ 2 + fderiv ℝ capHeight a (0, 1) ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h1 => fderiv_capHeight_ne_zero_of_le h ?_
  obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h1.symm
  refine ContinuousLinearMap.ext fun v => ?_
  rw [fderiv_capHeight_apply, pow_eq_zero_iff two_ne_zero |>.1 h2,
    pow_eq_zero_iff two_ne_zero |>.1 h3]
  simp

theorem fderiv_capField {a : ℝ × ℝ} (h : capHeight a ≤ 1) :
    fderiv ℝ capHeight a (capField a) = 1 := by
  have h1 := sq_add_sq_capHeight_pos h
  rw [fderiv_capHeight_apply, capField]
  simp only [Prod.smul_mk, smul_eq_mul]
  field_simp

theorem fderiv_capHeight_eq {a : ℝ × ℝ} (h1 : a.1 < 1) (h2 : |a.2| < 2) :
    fderiv ℝ capHeight a = ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have h3 : capHeight =ᶠ[𝓝 a] Prod.fst := by
    have h4 : IsOpen {a : ℝ × ℝ | a.1 < 1 ∧ |a.2| < 2} :=
      (isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    filter_upwards [h4.mem_nhds ⟨h1, h2⟩] with b hb
    exact capHeight_eq hb.1.le hb.2.le
  rw [h3.fderiv_eq, fderiv_fst]

theorem capField_eq {a : ℝ × ℝ} (h1 : a.1 < 1) (h2 : |a.2| < 2) : capField a = (1, 0) := by
  simp [capField, fderiv_capHeight_eq h1 h2]

theorem contDiffOn_capField : ContDiffOn ℝ ∞ capField {a | capHeight a < 1} := by
  have h1 : ∀ v, ContDiff ℝ ∞ fun a => fderiv ℝ capHeight a v := fun v =>
    (contDiff_capHeight.fderiv_right (by simp)).clm_apply contDiff_const
  intro a ha
  exact (((((h1 _).pow 2).add ((h1 _).pow 2)).contDiffAt.inv
    (sq_add_sq_capHeight_pos (le_of_lt ha)).ne').smul
      ((h1 _).prodMk (h1 _)).contDiffAt).contDiffWithinAt

/-- **A motion of the plane which raises `capHeight` at unit speed** near its zeros. -/
structure IsCapFlow (Θ : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Θ p.1 p.2
  zero (a : ℝ × ℝ) : Θ 0 a = a
  add (s t : ℝ) (a : ℝ × ℝ) : Θ (s + t) a = Θ s (Θ t a)
  hasDerivAt {a : ℝ × ℝ} : |capHeight a| < 1 / 16 → HasDerivAt (fun s => Θ s a) (capField a) 0
  capHeight_apply {a : ℝ × ℝ} {s : ℝ} : |capHeight a| < 1 / 16 → |capHeight a + s| < 1 / 16 →
    capHeight (Θ s a) = capHeight a + s
  eq {a : ℝ × ℝ} {s : ℝ} : |a.1| < 1 / 16 → |a.2| < 2 → |a.1 + s| < 1 / 16 →
    Θ s a = (a.1 + s, a.2)

theorem exists_isCapFlow : ∃ Θ, IsCapFlow Θ := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hχ1 : ∀ y, |y| ≤ 1 / 16 → χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (by simpa [χ] using hy)
  have hχ0 : ∀ y, 1 / 8 ≤ |y| → χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (by simpa [χ] using hy)
  let v : ℝ × ℝ → ℝ × ℝ := fun a => χ (capHeight a) • capField a
  have hc := contDiff_capHeight.continuous
  have hv : ContDiff ℝ ∞ v := by
    refine contDiff_iff_contDiffAt.2 fun a => ?_
    rcases lt_or_ge (capHeight a) 1 with ha | ha
    · exact (χ.contDiff.comp contDiff_capHeight).contDiffAt.smul
        (contDiffOn_capField.contDiffAt ((isOpen_lt hc continuous_const).mem_nhds ha))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
        (show 1 / 8 < capHeight a by linarith)] with b hb
      simp only [v, hχ0 _ (hb.le.trans (le_abs_self _)), zero_smul]
  have hv1 : HasCompactSupport v := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := (-(1 / 8) : ℝ)) (b := 3)).prod
      (isCompact_Icc (a := (-(7 / 2) : ℝ)) (b := 7 / 2))) fun a ha => ?_
    have h1 : 1 / 8 ≤ |capHeight a| := by
      by_contra! h1
      obtain ⟨h2, h3, h4⟩ := lt_of_le_capHeight (abs_lt.1 h1).1.le
      exact ha ⟨⟨h2, h3.le⟩, abs_le.1 h4.le⟩
    simp only [v, hχ0 _ h1, zero_smul]
  obtain ⟨Θ, h1, h2, h3, h4, -⟩ := SmoothFlow.exists_contDiff_flow hv hv1
  refine ⟨Θ, h1, h2, h4, fun {a} ha => ?_, fun {a s} ha hs => ?_, fun {a s} ha1 ha2 hs => ?_⟩
  · have h5 := h3 0 a
    rwa [h2, show v a = capField a by simp only [v, hχ1 _ ha.le, one_smul]] at h5
  · have h5 : ∀ t, HasDerivAt (fun t => capHeight (Θ t a)) (χ (capHeight (Θ t a))) t := fun t => by
      refine ((contDiff_capHeight.differentiable (by simp) (Θ t a)).hasFDerivAt.comp_hasDerivAt t
        (h3 t a)).congr_deriv ?_
      rcases le_or_gt (capHeight (Θ t a)) 1 with h6 | h6
      · rw [map_smul, fderiv_capField h6, smul_eq_mul, mul_one]
      · have h7 := hχ0 (capHeight (Θ t a)) ((le_abs_self _).trans' (by linarith))
        rw [show v (Θ t a) = 0 by simp only [v, h7, zero_smul], map_zero, h7]
    have h6 := Manifold.eq_add_of_hasDerivAt_comp h5 (fun _ => χ.nonneg) (fun _ => χ.le_one)
      (c := -(1 / 16)) (d := 1 / 16) (fun y hy => hχ1 y (abs_le.2 hy)) (r := s)
    rw [h2] at h6
    exact h6 (abs_le.1 ha.le) (abs_le.1 hs.le)
  · obtain ⟨K, C, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hv.of_le (by simp)) hv1
    rw [abs_lt] at ha1 hs
    have h5 := ODE_solution_unique_of_mem_Ioo (v := fun _ => v) (s := fun _ => univ) (K := K)
      (f := fun t => Θ t a) (g := fun t => (a.1 + t, a.2)) (t₀ := 0) (a := -(1 / 16) - a.1)
      (b := 1 / 16 - a.1) (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t _ => ⟨h3 t a, mem_univ _⟩) (fun t ht => ⟨?_, mem_univ _⟩) (by simp [h2])
    · exact h5 ⟨by linarith, by linarith⟩
    · have h6 : capHeight (a.1 + t, a.2) = a.1 + t :=
        capHeight_eq (by linarith [ht.2]) ha2.le
      have h7 : v (a.1 + t, a.2) = (1, 0) := by
        simp only [v]
        rw [h6, hχ1 _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩), one_smul]
        exact capField_eq (show a.1 + t < 1 by linarith [ht.2]) ha2
      rw [h7]
      exact ((hasDerivAt_id t).const_add a.1).prodMk (hasDerivAt_const t a.2)

variable {Θ : ℝ → ℝ × ℝ → ℝ × ℝ}

theorem IsCapFlow.hasDerivAt_comp (h : IsCapFlow Θ) (r : ℝ) {f : ℝ → ℝ × ℝ} {u b : ℝ × ℝ}
    (hf : HasDerivAt f u 0) (hb : f 0 = b) : HasDerivAt (fun s => Θ r (f s))
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, b) (0, u)) 0 :=
  (h.contDiff.differentiable (by simp) (r, b)).hasFDerivAt.comp_hasDerivAt_of_eq
    (f := fun s => (r, f s)) 0 ((hasDerivAt_const 0 r).prodMk hf) (by rw [hb])

theorem hasDerivAt_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a v : V) :
    HasDerivAt (fun s : ℝ => a + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a

/-- Where the motion is a translation its derivative is one. -/
theorem IsCapFlow.fderiv_eq (h : IsCapFlow Θ) {r : ℝ} {a : ℝ × ℝ}
    (hr : ∀ᶠ b in 𝓝 a, Θ r b = (b.1 + r, b.2)) (v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a) (0, v) = v := by
  have h1 := hasDerivAt_add_smul a v
  refine (h.hasDerivAt_comp r h1 (by simp)).unique ?_
  have h2 : HasDerivAt (fun s : ℝ => a + s • v + (r, 0)) v 0 := h1.add_const (r, 0)
  refine h2.congr_of_eventuallyEq ?_
  have h3 : Filter.Tendsto (fun s : ℝ => a + s • v) (𝓝 0) (𝓝 a) := by
    simpa using h1.continuousAt.tendsto
  filter_upwards [h3.eventually hr] with s hs
  rw [hs]
  ext <;> simp

/-- The velocity of the motion is the image of the field. -/
theorem IsCapFlow.fderiv_one_zero (h : IsCapFlow Θ) (r : ℝ) {a : ℝ × ℝ}
    (ha : |capHeight a| < 1 / 16) : fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a) (1, 0) =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a) (0, capField a) := by
  have h1 := (h.contDiff.differentiable (by simp) (r, a)).hasFDerivAt
  have h2 : HasDerivAt (fun s => Θ (r + s) a) (fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a)
      (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ => (r + s, a)) 0 h1
      (((hasDerivAt_id 0).const_add r).prodMk (hasDerivAt_const 0 a)) (by simp)
  simp only [h.add] at h2
  exact h2.unique (h.hasDerivAt_comp r (h.hasDerivAt ha) (h.zero a))

/-- The motion is invertible, and so is its derivative. -/
theorem IsCapFlow.det_ne_zero (h : IsCapFlow Θ) (r : ℝ) (a : ℝ × ℝ) :
    !![(fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a) (0, 1, 0)).1,
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a) (0, 1, 0)).2;
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a) (0, 0, 1)).1,
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a) (0, 0, 1)).2].det ≠ 0 := by
  have h1 : ∀ v : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (-r, Θ r a)
      (0, fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a) (0, v)) = v := fun v => by
    have h2 := h.hasDerivAt_comp (-r) (h.hasDerivAt_comp r (hasDerivAt_add_smul a v) (b := a)
      (by simp)) (b := Θ r a) (by simp)
    simp only [← h.add, neg_add_cancel, h.zero] at h2
    exact h2.unique (hasDerivAt_add_smul a v)
  generalize fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (r, a) = L at h1 ⊢
  have h2 : ∀ x y : ℝ, x • L (0, 1, 0) + y • L (0, 0, 1) = 0 → x = 0 ∧ y = 0 := fun x y hxy => by
    have h3 := h1 (x, y)
    have h4 : ((0 : ℝ), x, y) = x • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      y • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
    rw [h4, map_add, map_smul, map_smul, hxy] at h3
    exact Prod.ext_iff.1 ((map_zero _).symm.trans h3).symm
  rw [Matrix.det_fin_two_of]
  intro h3
  obtain ⟨h4, h5⟩ := h2 (L (0, 0, 1)).2 (-(L (0, 1, 0)).2) (Prod.ext (by simp; linarith)
    (by simp; ring))
  obtain ⟨h6, h7⟩ := h2 (L (0, 0, 1)).1 (-(L (0, 1, 0)).1) (Prod.ext (by simp; ring)
    (by simp; linarith))
  exact one_ne_zero (h2 1 0 (Prod.ext (by simp; linarith) (by simp; linarith))).1

end FurtherProofs.PropertyP
