/-
The angle of an open book as a smooth complex function.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.DoubleSurface
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalRightInverse

/-!
# The book function

The angle of an open book, multiplied by a function of the radius in tubes about the binding, is a
smooth complex function on the manifold whose zeros make the binding.

## Main definitions

* `ContactClass.radialMap`: the map of the plane that keeps directions, is the identity near the
  origin and has norm one off the unit disc.
* `ContactClass.bookFunction π T`: the function, equal to the angle `π` off the tubes.

## Main results

* `ContactClass.contMDiff_bookFunction`: the function is smooth.
* `ContactClass.mfderiv_bookFunction_apply`: its differential in a tube.
-/

open Set Filter FarFloer.Contact
open scoped Manifold ContDiff Topology

noncomputable section
namespace ContactClass

/-- The weight does not decrease. -/
theorem radialWeight_mono {r r' : ℝ} (h : r ≤ r') : radialWeight r ≤ radialWeight r' := by
  have hm := Real.smoothTransition.monotone (show 2 * r - 1 ≤ 2 * r' - 1 by linarith)
  have h0 := Real.smoothTransition.nonneg (2 * r - 1)
  have h1 := Real.smoothTransition.le_one (2 * r - 1)
  have h1' := Real.smoothTransition.le_one (2 * r' - 1)
  rcases le_or_gt 1 r' with h' | h'
  · rw [radialWeight_of_one_le h']
    rcases le_or_gt 1 r with h2 | h2
    · exact (radialWeight_of_one_le h2).le
    · rw [radialWeight]
      nlinarith
  · rw [radialWeight, radialWeight]
    nlinarith [mul_nonneg (sub_nonneg.2 h'.le) (sub_nonneg.2 hm),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]

/-- Below one the weight grows with positive speed. -/
theorem deriv_radialWeight_pos {r : ℝ} (h : r < 1) : 0 < deriv radialWeight r := by
  have h0 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (2 * r - 1)
  have h1 : HasDerivAt (fun r : ℝ => Real.smoothTransition (2 * r - 1))
      (deriv Real.smoothTransition (2 * r - 1) * 2) r := by
    have h := ((hasDerivAt_id r).const_mul (2 : ℝ)).sub_const 1
    rw [mul_one] at h
    exact HasDerivAt.comp (h := fun r : ℝ => 2 * r - 1) r h0.hasDerivAt h
  have h2 : HasDerivAt radialWeight (1 * (1 - Real.smoothTransition (2 * r - 1)) +
      (r - 1) * -(deriv Real.smoothTransition (2 * r - 1) * 2)) r :=
    (((hasDerivAt_id r).sub_const 1).mul (h1.const_sub 1)).const_add 1
  have h3 : Real.smoothTransition (2 * r - 1) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by linarith)
  have h4 : 0 ≤ deriv Real.smoothTransition (2 * r - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  rw [h2.deriv]
  nlinarith [mul_nonneg (sub_nonneg.2 h.le) h4]

/-- The map of the plane that keeps the direction and applies the weight to the radius. -/
def radialMap (w : ℂ) : ℂ := (radialWeight ‖w‖ / ‖w‖) • w

/-- Up to the radius a half the map is the identity. -/
theorem radialMap_of_le {w : ℂ} (h : ‖w‖ ≤ 1 / 2) : radialMap w = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [radialMap]
  · rw [radialMap, radialWeight_of_le h, div_self (norm_ne_zero_iff.2 hw), one_smul]

/-- The map is smooth. -/
theorem contDiff_radialMap : ContDiff ℝ ∞ radialMap := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_half_pos] with w hw
    exact radialMap_of_le (mem_closedBall_zero_iff.1 hw)
  · have hn := contDiffAt_norm (n := ∞) ℝ hw
    exact ((contDiff_radialWeight.contDiffAt.comp w hn).div hn (norm_ne_zero_iff.2 hw)).smul
      contDiffAt_id

/-- The map commutes with rotations. -/
theorem radialMap_exp_mul (s : ℝ) (w : ℂ) :
    radialMap (Complex.exp (s * Complex.I) * w) = Complex.exp (s * Complex.I) * radialMap w := by
  rw [radialMap, radialMap, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_smul_comm]

/-- At the centre the differential is the identity. -/
theorem fderiv_radialMap_zero : fderiv ℝ radialMap 0 = ContinuousLinearMap.id ℝ ℂ := by
  have h : radialMap =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_half_pos] with w hw
    exact radialMap_of_le (mem_closedBall_zero_iff.1 hw)
  rw [h.fderiv_eq, fderiv_id]

/-- The differential on the direction in which the plane rotates. -/
theorem fderiv_radialMap_rotate (w : ℂ) :
    fderiv ℝ radialMap w (Complex.I * w) = Complex.I * radialMap w := by
  have he : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I)) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
  have h1 := ((contDiff_radialMap.differentiable (by simp)
    (Complex.exp ((0 : ℝ) * Complex.I) * w)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) (he.mul_const w)
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * radialMap w)
      (Complex.I * radialMap w) 0 := he.mul_const _
  rw [show radialMap ∘ (fun s : ℝ => Complex.exp (s * Complex.I) * w) =
    fun s : ℝ => Complex.exp (s * Complex.I) * radialMap w from
      funext fun s => radialMap_exp_mul s w] at h1
  simpa using h1.unique h2

/-- The differential does not turn the radial direction round, and in the unit disc it does not
kill it. -/
theorem exists_fderiv_radialMap_self {w : ℂ} (hw : w ≠ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ (‖w‖ < 1 → 0 < a) ∧ fderiv ℝ radialMap w w = a • w := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hs : HasDerivAt (fun s : ℝ => s • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have h1 := ((contDiff_radialMap.differentiable (by simp)
    ((1 : ℝ) • w)).hasFDerivAt).comp_hasDerivAt (1 : ℝ) hs
  have he : radialMap ∘ (fun s : ℝ => s • w) =ᶠ[𝓝 1]
      fun s => (radialWeight (s * ‖w‖) / ‖w‖) • w := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with s hs
    rw [Function.comp_apply, radialMap, norm_smul, Real.norm_of_nonneg hs.le, smul_smul]
    congr 1
    field_simp
  have hk : HasDerivAt (fun s : ℝ => radialWeight (s * ‖w‖) / ‖w‖) (deriv radialWeight ‖w‖) 1 := by
    have h2 := (contDiff_radialWeight.differentiable (by simp) (1 * ‖w‖)).hasDerivAt.comp (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).mul_const ‖w‖)
    simpa [Function.comp_def, mul_div_assoc, hn.ne'] using h2.div_const ‖w‖
  exact ⟨deriv radialWeight ‖w‖, Monotone.deriv_nonneg fun s s' h => radialWeight_mono h,
    deriv_radialWeight_pos, by
      simpa using h1.unique ((hk.smul_const w).congr_of_eventuallyEq he)⟩


section BookFunction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

open scoped Classical in
/-- The angle of an open book, multiplied by the weight of the radius in the tubes. -/
def bookFunction (π : M → ℂ) (T : Knot.Tube L) (x : M) : ℂ :=
  if h : ∃ i, ∃ p : ℝ × ℂ, T i p = x then radialMap h.choose_spec.choose.2 else π x

variable {π : M → ℂ} {T : Knot.Tube L}

/-- In a tube the function is that of the disc coordinate. -/
theorem bookFunction_apply (i : Fin n) (p : ℝ × ℂ) : bookFunction π T (T i p) = radialMap p.2 := by
  have h : ∃ j, ∃ q : ℝ × ℂ, T j q = T i p := ⟨i, p, rfl⟩
  rw [bookFunction, dif_pos h,
    show h.choose_spec.choose.2 = p.2 from (T.injective h.choose_spec.choose_spec).2.1]

/-- Outside the closed tubes the function is the angle. -/
theorem bookFunction_of_notMem (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : M}
    (hx : x ∉ T.closedTube) : bookFunction π T x = π x := by
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, p, rfl⟩ := h
    have hp : 1 ≤ ‖p.2‖ := by
      by_contra hq
      exact hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by simpa using (not_le.1 hq).le⟩, rfl⟩)
    have h0 : p.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hp)
    rw [bookFunction_apply, radialMap, radialWeight_of_one_le hp,
      show T i p = T i (p.1, p.2) from rfl, hπ i p.1 p.2 h0, Complex.real_smul]
    push_cast
    ring
  · rw [bookFunction, dif_neg h]

variable [T2Space M]

/-- The function is smooth. -/
theorem contMDiff_bookFunction
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (bookFunction π T) := by
  intro x
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, p, rfl⟩ := h
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (f' := fun q : ℝ × ℂ => radialMap q.2)
      (by simp) ((T.contMDiff_self i) p) (T.mfderiv_self_bijective i p)
      (contDiff_radialMap.comp contDiff_snd).contMDiff.contMDiffAt
      (Eventually.of_forall fun q => bookFunction_apply i q)
  · have hx : x ∈ T.closedTubeᶜ := fun hx => by
      obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hx
      exact h ⟨j, q, hq⟩
    have hxB : x ∉ ⋃ i, range (L i) := fun hb => h <| by
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hb
      exact ⟨j, (s, 0), T.core j s⟩
    refine (hsm x hxB).congr_of_eventuallyEq ?_
    filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact bookFunction_of_notMem hπ hy

/-- The differential of the function in a tube. -/
theorem mfderiv_bookFunction_apply
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n) (p v : ℝ × ℂ) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bookFunction π T) (T i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v) =
      fderiv ℝ radialMap p.2 v.2 := by
  have h := mfderiv_comp_apply p
    ((contMDiff_bookFunction hsm hπ).mdifferentiableAt (by simp))
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) v
  refine h.symm.trans ?_
  have hd : HasFDerivAt (fun q : ℝ × ℂ => radialMap q.2)
      ((fderiv ℝ radialMap p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (contDiff_radialMap.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd
  rw [show bookFunction π T ∘ T i = fun q : ℝ × ℂ => radialMap q.2 from
    funext fun q => bookFunction_apply i q, mfderiv_eq_fderiv, hd.fderiv]
  rfl

end BookFunction

end ContactClass
