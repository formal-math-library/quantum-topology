/-
Off the pole the twist along a sphere is homotopic to the identity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.ShellTwist

/-!
# The twist along a sphere off the pole

In stereographic coordinates from the pole a sphere less the pole is a plane.  The turn by an angle
is the multiplication by a complex number of norm one, and this number is joined to `1` in the disc.
So the twist along the sphere is homotopic to the identity off the pole.

## Main definitions

* `InstantonKnot.stereoMul c`: the multiplication by `c` in stereographic coordinates.

## Main results

* `InstantonKnot.IsSphereShell.exists_homotopy`: the homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {c : ℂ} {x : EuclideanSpace ℝ (Fin 3)}

/-- The number `‖c‖ ^ 2 * (r + z) + (r - z)` for the point of height `z` on the sphere of radius
`r`. -/
def stereoDenom (c : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖c‖ ^ 2 * (‖x‖ + x 2) + (‖x‖ - x 2)

/-- The spheres about the origin are multiplied by `c` in stereographic coordinates from the
pole. -/
def stereoMul (c : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖x‖ / stereoDenom c x) • !₂[2 * (c * ⟨x 0, x 1⟩).re, 2 * (c * ⟨x 0, x 1⟩).im,
    ‖c‖ ^ 2 * (‖x‖ + x 2) - (‖x‖ - x 2)]

/-- The height is at most the norm. -/
theorem abs_apply_two_le (x : EuclideanSpace ℝ (Fin 3)) : |x 2| ≤ ‖x‖ :=
  PiLp.norm_apply_le x 2

/-- The denominator is positive off the pole. -/
theorem stereoDenom_pos (c : ℂ) (hx : x 2 < ‖x‖) : 0 < stereoDenom c x := by
  have h1 := (abs_le.1 (abs_apply_two_le x)).1
  have h2 : 0 ≤ ‖c‖ ^ 2 * (‖x‖ + x 2) := mul_nonneg (sq_nonneg _) (by linarith)
  rw [stereoDenom]
  linarith

/-- The multiplication by a number of norm one is a turn about the third axis. -/
theorem stereoMul_of_norm_eq_one (hc : ‖c‖ = 1) (hx : x ≠ 0) : stereoMul c x = mulAxis c x := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ‖x‖ / stereoDenom c x = 1 / 2 := by
    rw [stereoDenom, hc, show 1 ^ 2 * (‖x‖ + x 2) + (‖x‖ - x 2) = 2 * ‖x‖ by ring]
    field_simp
  rw [stereoMul, h1, hc]
  ext i
  fin_cases i <;> simp [mulAxis]
  ring

/-- The multiplication keeps the spheres. -/
theorem norm_stereoMul (c : ℂ) (hx : x 2 < ‖x‖) : ‖stereoMul c x‖ = ‖x‖ := by
  have h0 := stereoDenom_pos c hx
  have h1 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have h2 : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h3 : ‖(!₂[2 * (c * ⟨x 0, x 1⟩).re, 2 * (c * ⟨x 0, x 1⟩).im,
      ‖c‖ ^ 2 * (‖x‖ + x 2) - (‖x‖ - x 2)] : EuclideanSpace ℝ (Fin 3))‖ = stereoDenom c x := by
    refine (sq_eq_sq₀ (norm_nonneg _) h0.le).1 ?_
    rw [EuclideanSpace.norm_sq_eq, stereoDenom]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination -4 * ‖c‖ ^ 2 * h1 - 4 * (x 0 ^ 2 + x 1 ^ 2) * h2
  rw [stereoMul, norm_smul, h3, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']

/-- The pole is not in the image of the other points. -/
theorem stereoMul_apply_two_lt (c : ℂ) (hx : x 2 < ‖x‖) : stereoMul c x 2 < ‖x‖ := by
  have h0 := stereoDenom_pos c hx
  have h1 : stereoMul c x 2 =
      ‖x‖ / stereoDenom c x * (‖c‖ ^ 2 * (‖x‖ + x 2) - (‖x‖ - x 2)) := rfl
  have h2 : 0 < ‖x‖ := by
    have := (abs_le.1 (abs_apply_two_le x)).1
    linarith
  rw [h1, div_mul_eq_mul_div, div_lt_iff₀ h0, stereoDenom]
  exact mul_lt_mul_of_pos_left (by linarith) h2

/-- The multiplication is continuous off the pole, in the number and the point. -/
theorem continuousAt_stereoMul (c : ℂ) (hx : x 2 < ‖x‖) :
    ContinuousAt (fun q : ℂ × EuclideanSpace ℝ (Fin 3) => stereoMul q.1 q.2) (c, x) := by
  have h0 := stereoDenom_pos c hx
  have h1 : Continuous fun q : ℂ × EuclideanSpace ℝ (Fin 3) => stereoDenom q.1 q.2 := by
    unfold stereoDenom
    fun_prop
  refine ContinuousAt.smul ((continuous_norm.comp continuous_snd).continuousAt.div h1.continuousAt
    h0.ne') (Continuous.continuousAt ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hr := Complex.continuous_re
  have hi := Complex.continuous_im
  fin_cases i <;> simp [Complex.mul_re, Complex.mul_im] <;> fun_prop

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {β : EuclideanSpace ℝ (Fin 3) → Y}
  {δ κ : ℝ} {a : ℝ → ℝ}

/-- **Off the pole the twist along a sphere is homotopic to the identity.**  The homotopy keeps
every concentric sphere less the pole. -/
theorem IsSphereShell.exists_homotopy (hβ : IsSphereShell o β δ) (ha : Continuous a) (hκ : κ < δ)
    (h1 : ∀ s, κ < |s - 1| → Complex.exp (a s * Complex.I) = 1) {Θ : Y → Y}
    (hΘ : ∀ x, |‖x‖ - 1| < δ → Θ (β x) = β (shellTurn a x))
    (hΘ1 : ∀ y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}, Θ y = y) :
    ∃ H : ℝ × Y → Y,
      (∀ s, ∀ y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ ∧ x 2 = ‖x‖}, ContinuousAt H (s, y)) ∧
      (∀ y, H (0, y) = y ∧ H (1, y) = Θ y) ∧
      (∀ s, ∀ y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}, H (s, y) = y) ∧
      ∀ s x, |‖x‖ ^ 2 - 1| ≤ κ → x 2 < ‖x‖ → ∃ z, H (s, β x) = β z ∧ ‖z‖ = ‖x‖ ∧ z 2 < ‖z‖ := by
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {x | |‖x‖ - 1| < δ} with hW
  have hWo : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have hCW : {x : EuclideanSpace ℝ (Fin 3) | |‖x‖ ^ 2 - 1| ≤ κ} ⊆ W := fun x hx =>
    ((abs_norm_sub_one_le x).trans hx).trans_lt hκ
  have hW0 : ∀ x ∈ W, x ≠ 0 := fun x hx h => by
    have h2 := (abs_lt.1 (show |‖x‖ - 1| < δ from hx)).1
    rw [h, norm_zero] at h2
    linarith [hβ.lt_one]
  let k : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ := fun q =>
    (1 - q.1) + q.1 * Complex.exp (a (‖q.2‖ ^ 2) * Complex.I)
  have hk : Continuous k := by fun_prop
  classical
  let H : ℝ × Y → Y := fun q => if q.2 ∈ β '' W then
    β (stereoMul (k (q.1, Function.invFunOn β W q.2)) (Function.invFunOn β W q.2)) else q.2
  have hH : ∀ s, ∀ x ∈ W, H (s, β x) = β (stereoMul (k (s, x)) x) := fun s x hx => by
    simp only [H]
    rw [if_pos (mem_image_of_mem β hx), hβ.injOn.leftInvOn_invFunOn hx]
  have hid : ∀ s, ∀ y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}, H (s, y) = y := fun s y hy => by
    by_cases hyW : y ∈ β '' W
    · obtain ⟨x, hx, rfl⟩ := hyW
      have h2 : k (s, x) = 1 := by
        simp only [k]
        rw [h1 _ (not_le.1 fun hx' => hy ⟨x, hx', rfl⟩), mul_one, sub_add_cancel]
      rw [hH s x hx, h2, stereoMul_of_norm_eq_one norm_one (hW0 x hx), mulAxis_one]
    · exact if_neg hyW
  refine ⟨H, fun s y hy => ?_, fun y => ?_, hid, fun s x hx hx2 => ⟨_, hH s x (hCW hx),
    norm_stereoMul _ hx2, (stereoMul_apply_two_lt _ hx2).trans_eq (norm_stereoMul _ hx2).symm⟩⟩
  · by_cases hyC : y ∈ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ}
    · have hyo := (Manifold.isOpen_image_of_isLocalDiffeomorphAt hWo
        hβ.isLocalDiffeomorphAt).mem_nhds (image_mono hCW hyC)
      obtain ⟨x, hx, rfl⟩ := hyC
      have hx2 : x 2 < ‖x‖ := lt_of_le_of_ne (abs_le.1 (abs_apply_two_le x)).2
        fun h => hy ⟨x, ⟨hx, h⟩, rfl⟩
      have hi : ContinuousAt (Function.invFunOn β W) (β x) :=
        (Manifold.isLocalDiffeomorphAt_invFunOn hWo hβ.injOn (hCW hx)
          (hβ.isLocalDiffeomorphAt x (hCW hx))).contMDiffAt.continuousAt
      have hix : Function.invFunOn β W (β x) = x := hβ.injOn.leftInvOn_invFunOn (hCW hx)
      have hb : ContinuousAt β (stereoMul (k (s, x)) x) :=
        (hβ.isLocalDiffeomorphAt _
          (by rw [norm_stereoMul _ hx2]; exact hCW hx)).contMDiffAt.continuousAt
      have hf : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => β (stereoMul (k q) q.2))
          (s, x) :=
        ContinuousAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => stereoMul (k q) q.2) hb
          (ContinuousAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (k q, q.2))
            (continuousAt_stereoMul (k (s, x)) hx2) (hk.prodMk continuous_snd).continuousAt)
      have hg : ContinuousAt (fun q : ℝ × Y => (q.1, Function.invFunOn β W q.2)) (s, β x) :=
        continuousAt_fst.prodMk (hi.comp_of_eq (x := (s, β x)) (f := Prod.snd) continuousAt_snd rfl)
      refine ContinuousAt.congr (hf.comp_of_eq hg (Prod.ext rfl hix)) ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds hyo] with q hq
      exact (if_pos hq).symm
    · refine ContinuousAt.congr (f := Prod.snd) continuousAt_snd ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        ((Manifold.isClosed_image_of_isLocalDiffeomorphAt hβ.isLocalDiffeomorphAt
          (isCompact_shell κ) hCW).isOpen_compl.mem_nhds hyC)] with q hq
      exact (hid q.1 q.2 hq).symm
  · by_cases hyW : y ∈ β '' W
    · obtain ⟨x, hx, rfl⟩ := hyW
      rw [hH 0 x hx, hH 1 x hx, hΘ x hx]
      constructor
      · rw [show k (0, x) = 1 by simp [k], stereoMul_of_norm_eq_one norm_one (hW0 x hx),
          mulAxis_one]
      · rw [show k (1, x) = Complex.exp (a (‖x‖ ^ 2) * Complex.I) by simp [k],
          stereoMul_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I _) (hW0 x hx), shellTurn]
    · have hyC : y ∉ β '' {x | |‖x‖ ^ 2 - 1| ≤ κ} := fun hy => hyW (image_mono hCW hy)
      rw [hid 0 y hyC, hid 1 y hyC, hΘ1 y hyC]
      exact ⟨rfl, rfl⟩

end FurtherProofs.InstantonKnot

end
