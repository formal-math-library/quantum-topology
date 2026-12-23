/-
A gauge on a shell about a long line in Euclidean four-space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.RayFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Average

/-!
# Gauges on shells about a line

A shell about a line in Euclidean four-space is simply connected, so a connection form with small
curvature has a gauge there in which the form itself is small.  If the curvature is bounded by a
function of the position along the line, the form is bounded by the same function.  If the form is
periodic along the line, the gauge is periodic up to a constant factor, the holonomy.

## Main definitions

* `FurtherProofs.InstantonKnot.ThinCircle.axisSq`: the squared distance from the line.
* `FurtherProofs.InstantonKnot.ThinCircle.shell r R`: the shell.

## Main result

* `FurtherProofs.InstantonKnot.ThinCircle.exists_shellGauge_one`: the gauge on a shell of
  radius one.
-/

open scoped ContDiff Quaternion Topology
open Set Filter FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.ThinCircle

/-- The projection to the axis. -/
def axisPart : EuclideanSpace ℝ (Fin 4) →L[ℝ] (EuclideanSpace ℝ (Fin 4)) :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.single 0 1)

/-- The squared distance from the axis. -/
def axisSq (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

/-- The points whose distance from the axis is between `r` and `R`. -/
def shell (r R : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | r ^ 2 < axisSq x ∧ axisSq x < R ^ 2}

theorem axisPart_apply (x : EuclideanSpace ℝ (Fin 4)) :
    axisPart x = EuclideanSpace.single 0 (x 0) := by
  ext i
  simp [axisPart]

variable {b x : EuclideanSpace ℝ (Fin 4)}

theorem axisSq_rayPoint (τ : ℝ) : axisSq (rayPoint axisPart b (τ, x)) =
    (1 - τ) ^ 2 * axisSq b + 2 * τ * (1 - τ) * (b 1 * x 1 + b 2 * x 2 + b 3 * x 3) +
      τ ^ 2 * axisSq x := by
  simp [axisSq, rayPoint, axisPart_apply]
  ring

theorem rayPoint_apply_zero (hb : b 0 = 0) (τ : ℝ) : rayPoint axisPart b (τ, x) 0 = x 0 := by
  simp [rayPoint, axisPart_apply, hb]
  ring

theorem isOpen_shell (r R : ℝ) : IsOpen (shell r R) := by
  have h : Continuous axisSq := by unfold axisSq; fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- The points which are not behind the hole. -/
theorem mem_rayDomain (hb : axisSq b = 64) (hx : 9 ≤ axisSq x) (hx' : axisSq x ≤ 64)
    (hi : -16 ≤ b 1 * x 1 + b 2 * x 2 + b 3 * x 3) : x ∈ rayDomain axisPart b (shell 1 16) := by
  intro τ hτ
  have h1 : b 1 * x 1 + b 2 * x 2 + b 3 * x 3 ≤ 64 := by
    unfold axisSq at hb hx'
    nlinarith [sq_nonneg (b 1 - x 1), sq_nonneg (b 2 - x 2), sq_nonneg (b 3 - x 3)]
  have h2 : 0 ≤ τ * (1 - τ) := mul_nonneg hτ.1 (sub_nonneg.2 hτ.2)
  show _ < _ ∧ _ < _
  rw [axisSq_rayPoint, hb]
  generalize b 1 * x 1 + b 2 * x 2 + b 3 * x 3 = i at *
  generalize axisSq x = q at *
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hi h2, mul_le_mul_of_nonneg_left hx (sq_nonneg τ),
      sq_nonneg (105 * (1 - τ) - 25)]
  · nlinarith [mul_le_mul_of_nonneg_left h1 h2, mul_le_mul_of_nonneg_left hx' (sq_nonneg τ)]

theorem norm_sub_axisPart (x : EuclideanSpace ℝ (Fin 4)) : ‖x - axisPart x‖ ^ 2 = axisSq x := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, axisSq]
  simp [axisPart_apply]

theorem norm_axisPart_le (x : EuclideanSpace ℝ (Fin 4)) : ‖axisPart x‖ ≤ ‖x‖ := by
  rw [axisPart_apply, PiLp.norm_single]
  exact PiLp.norm_apply_le x 0

/-- A frame over a parallel of the axis in coordinates. -/
theorem gaugeForm_comp_axisPart {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    {v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
    (hv : DifferentiableAt ℝ v (axisPart x + b)) (w : EuclideanSpace ℝ (Fin 4)) :
    gaugeForm (fun x => v (axisPart x + b)) (fun x => (A (axisPart x + b)).comp axisPart) x w =
      gaugeForm v A (axisPart x + b) (axisPart w) := by
  have h := (hv.hasFDerivAt.comp x (axisPart.hasFDerivAt.add_const b)).fderiv
  rw [gaugeForm_apply, gaugeForm_apply, ContinuousLinearMap.comp_apply]
  congr 2
  exact DFunLike.congr_fun h w

variable {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]} {φ : ℝ → ℝ}

/-- **A frame on the points which are seen from a parallel of the axis.** -/
theorem exists_nextFrame (hA : IsConnectionOn A (shell 1 16)) (hφ0 : ∀ s, 0 ≤ φ s)
    (hφ : ∀ x ∈ shell 1 16, ∀ v w, ‖formCurvature A x v w‖ ≤ φ (x 0) * ‖v‖ * ‖w‖)
    (hb0 : b 0 = 0) (hb : axisSq b = 64) {D₀ : Set (EuclideanSpace ℝ (Fin 4))} (hD₀ : IsOpen D₀)
    {v₀ : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
    (hv₀ : ContDiffOn ℝ ∞ v₀ D₀) (hv₀1 : ∀ x ∈ D₀, ‖v₀ x‖ = 1) (hbD : ∀ x, axisPart x + b ∈ D₀)
    {M : ℝ} (hM : ∀ x w, ‖gaugeForm v₀ A (axisPart x + b) (axisPart w)‖ ≤ M * φ (x 0) * ‖w‖) :
    ∃ v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], ContDiffOn ℝ ∞ v (rayDomain axisPart b (shell 1 16)) ∧
      (∀ x ∈ rayDomain axisPart b (shell 1 16), ‖v x‖ = 1) ∧
      (∀ x, v (axisPart x + b) = v₀ (axisPart x + b)) ∧
      (∀ x ∈ rayDomain axisPart b (shell 1 16), axisSq x ≤ 64 →
        ‖gaugeForm v A x‖ ≤ (M + 16) * φ (x 0)) ∧
      ∀ (a : EuclideanSpace ℝ (Fin 4)) (c : ℍ[ℝ]), axisPart a = a →
        (∀ x ∈ shell 1 16, x + a ∈ shell 1 16 ∧ A (x + a) = A x) →
          (∀ x ∈ D₀, v₀ (x + a) = v₀ x * c) →
            ∀ x ∈ rayDomain axisPart b (shell 1 16), v (x + a) = v x * c := by
  have hπb : axisPart b = 0 := by
    rw [axisPart_apply, hb0]
    simp
  have hππ (x : EuclideanSpace ℝ (Fin 4)) :
    axisPart (axisPart x) = axisPart x := by simp [axisPart_apply]
  have hH : ContDiff ℝ ∞ fun x => v₀ (axisPart x + b) := contDiffOn_univ.1
    (hv₀.comp (axisPart.contDiff.add contDiff_const).contDiffOn fun x _ => hbD x)
  obtain ⟨v, hv, hv1, hvb, hvn, hva⟩ := exists_rayFrame (π := axisPart) (b := b) hA
    (isOpen_shell 1 16) hH.contDiffOn fun x _ => hv₀1 _ (hbD x)
  refine ⟨v, hv, hv1, fun x => ?_, fun x hx hx64 => ?_, fun a c ha hac hc => hva a c ha hac
    fun x _ => ?_⟩
  · have h1 : axisPart (axisPart x + b) + b = axisPart x + b := by
      rw [map_add, hππ, hπb, add_zero]
    have h2 (i : Fin 3) : (axisPart x + b) i.succ = b i.succ := by simp [axisPart_apply]
    have h3 : axisSq (axisPart x + b) = 64 := by
      rw [← hb]
      exact congr_arg₂ _ (congr_arg₂ _ (congrArg (· ^ 2) (h2 0)) (congrArg (· ^ 2) (h2 1)))
        (congrArg (· ^ 2) (h2 2))
    rw [hvb _ (mem_rayDomain hb (by rw [h3]; norm_num) h3.le ?_) h1, h1]
    have h4 : b 1 * (axisPart x + b) 1 + b 2 * (axisPart x + b) 2 + b 3 * (axisPart x + b) 3 =
        axisSq b := by
      rw [show (axisPart x + b) 1 = b 1 from h2 0, show (axisPart x + b) 2 = b 2 from h2 1,
        show (axisPart x + b) 3 = b 3 from h2 2, axisSq]
      ring
    rw [h4, hb]
    norm_num
  · have h1 : ‖x - (axisPart x + b)‖ ≤ 16 := by
      have h2 : ‖x - axisPart x‖ ≤ 8 := by
        nlinarith [norm_sub_axisPart x, norm_nonneg (x - axisPart x)]
      have h3 : ‖b‖ = 8 := by
        have h4 := norm_sub_axisPart b
        rw [hπb, sub_zero, hb] at h4
        nlinarith [norm_nonneg b]
      calc ‖x - (axisPart x + b)‖ = ‖x - axisPart x - b‖ := by rw [sub_sub]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    have hφx := hφ0 (x 0)
    have hM0 : 0 ≤ (M + 16) * φ (x 0) := by
      have h2 := (norm_nonneg _).trans (hM x (EuclideanSpace.single 0 1))
      rw [PiLp.norm_single, norm_one, mul_one] at h2
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun w => ?_
    refine (hvn x hx w (16 * φ (x 0) * ‖w‖) fun τ hτ => ?_).trans ?_
    · have h2 := hφ _ (hx τ hτ) (x - (axisPart x + b)) ((1 - τ) • axisPart w + τ • w)
      have h3 : ‖(1 - τ) • axisPart w + τ • w‖ ≤ ‖w‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2), Real.norm_of_nonneg hτ.1]
        nlinarith [mul_le_mul_of_nonneg_left (norm_axisPart_le w) (sub_nonneg.2 hτ.2)]
      rw [rayPoint_apply_zero hb0] at h2
      refine h2.trans ?_
      calc φ (x 0) * ‖x - (axisPart x + b)‖ * ‖(1 - τ) • axisPart w + τ • w‖
          ≤ φ (x 0) * 16 * ‖w‖ := by gcongr
        _ = _ := by ring
    · rw [gaugeForm_comp_axisPart ((hv₀.contDiffAt (hD₀.mem_nhds (hbD x))).differentiableAt
          (by simp))]
      linarith [hM x w]
  · show v₀ (axisPart (x + a) + b) = v₀ (axisPart x + b) * c
    rw [← hc _ (hbD x), map_add, ha]
    congr 1
    abel

/-- **Two frames along a segment** on which their covariant derivatives are small. -/
theorem norm_sub_le_of_segment {u v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
    {y : EuclideanSpace ℝ (Fin 4)} {L : ℝ}
    (hre : ∀ z ∈ segment ℝ x y, ∀ w, (A z w).re = 0)
    (hu : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ u z ∧ ‖u z‖ = 1 ∧ ‖gaugeForm u A z‖ ≤ L)
    (hv : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ v z ∧ ‖v z‖ = 1 ∧ ‖gaugeForm v A z‖ ≤ L) :
    ‖u y - v y‖ ≤ ‖u x - v x‖ + 2 * L * ‖y - x‖ := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  have h1 (z) (hz : z ∈ segment ℝ x y) : ‖u z - v z‖ = ‖star (u z) * v z - 1‖ := by
    have h2 : star (u z) * u z = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, (hu z hz).2.1]
      simp
    rw [← h2, ← mul_sub, norm_mul, norm_star, (hu z hz).2.1, one_mul, norm_sub_rev]
  have h2 := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => star (u z) * v z) (f' := fun z => fderiv ℝ (fun z => star (u z) * v z) z)
    (C := 2 * L) (fun z hz => (DifferentiableAt.mul (hu z hz).1.star
      (hv z hz).1).hasFDerivAt.hasFDerivWithinAt) (fun z hz => ?_)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  · rw [h1 _ (left_mem_segment ℝ x y), h1 _ (right_mem_segment ℝ x y)]
    have h3 := norm_sub_le_norm_sub_add_norm_sub (star (u y) * v y) (star (u x) * v x) 1
    linarith
  · obtain ⟨a1, a2, a3⟩ := hu z hz
    obtain ⟨b1, b2, b3⟩ := hv z hz
    refine (norm_fderiv_star_mul_le (hre z hz) a1 b1 a2 b2).trans ?_
    rw [← norm_gaugeForm a2, ← norm_gaugeForm b2]
    linarith

theorem mem_shell_add {r R : ℝ} {a : EuclideanSpace ℝ (Fin 4)} (ha : axisPart a = a)
    (hx : x ∈ shell r R) :
    x + a ∈ shell r R := by
  have h (i : Fin 3) : a i.succ = 0 := by
    rw [← ha]
    simp [axisPart_apply]
  have h1 : axisSq (x + a) = axisSq x := by
    simp [axisSq, show a 1 = 0 from h 0, show a 2 = 0 from h 1, show a 3 = 0 from h 2]
  exact ⟨h1 ▸ hx.1, h1 ▸ hx.2⟩

/-- **A frame on a parallel of the axis** which is parallel along it. -/
theorem exists_lineFrame (hA : IsConnectionOn A (shell 1 16)) (hb0 : b 0 = 0) (hb : axisSq b = 64)
    {a : EuclideanSpace ℝ (Fin 4)} (ha : axisPart a = a) (hAa : ∀ x ∈ shell 1 16, A (x + a) = A x) :
    ∃ (h : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]) (c : ℍ[ℝ]), ContDiff ℝ ∞ h ∧ (∀ x, ‖h x‖ = 1) ∧
      (∀ x w, gaugeForm h A (axisPart x + b) (axisPart w) = 0) ∧ ∀ x, h (x + a) = h x * c := by
  have hW := isOpen_shell 1 16
  let j : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 4)) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)
  have hj (s : ℝ) : j s = s • EuclideanSpace.single 0 1 := rfl
  have hjx (x : EuclideanSpace ℝ (Fin 4)) : axisPart x = j (x 0) := rfl
  have hπj (s : ℝ) : axisPart (j s) = j s := by
    ext i
    simp [axisPart_apply, hj]
  obtain ⟨h, hh, -⟩ := exists_isFrameAlong (j := j) (σ := fun x => x 0) (h := fun _ => 1) hA hW
    (fun x _ s s' => by rw [hj, hj, formCurvature_smul_smul]) (fun x s => by simp [hj])
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
    (fun x hx τ _ => by
      rw [sub_eq_add_neg]
      exact mem_shell_add (by rw [map_neg, map_smul, hπj]) hx) contDiffOn_const (by simp)
  have hbW : b ∈ shell 1 16 := by
    constructor <;> rw [hb] <;> norm_num
  have hππ (x : EuclideanSpace ℝ (Fin 4)) : axisPart (axisPart x) = axisPart x := by rw [hjx x, hπj]
  have hline (x : EuclideanSpace ℝ (Fin 4)) : axisPart x + b ∈ shell 1 16 := by
    rw [add_comm]
    exact mem_shell_add (hππ x) hbW
  have hπb : axisPart b = 0 := by
    rw [axisPart_apply, hb0]
    simp
  have hz (x : EuclideanSpace ℝ (Fin 4)) : axisPart (axisPart x + b) + b = axisPart x + b := by
    rw [map_add, hπb, add_zero, hππ]
  have hd (x : EuclideanSpace ℝ (Fin 4)) : DifferentiableAt ℝ h (axisPart x + b) :=
    (hh.contDiffOn.contDiffAt (hW.mem_nhds (hline x))).differentiableAt (by simp)
  refine ⟨fun x => h (axisPart x + b), star (h b) * h (b + a), contDiffOn_univ.1
    (hh.contDiffOn.comp (axisPart.contDiff.add contDiff_const).contDiffOn fun x _ => hline x),
    fun x => hh.norm_eq_one _ (hline x), fun x w => ?_, fun x => ?_⟩
  · have h1 := ((hd (axisPart x + b)).hasFDerivAt.comp (axisPart x + b)
      (axisPart.hasFDerivAt.add_const b)).fderiv
    have h2 := DFunLike.congr_fun h1 (axisPart w)
    have h3 := hh.gaugeForm_eq_zero (hline x) (w 0)
    rw [← hjx, gaugeForm_apply] at h3
    rw [gaugeForm_apply]
    simp only [hz]
    rw [← h3]
    congr 2
    refine h2.trans ?_
    rw [ContinuousLinearMap.comp_apply, hz, hππ]
  · have h2 : IsFrameAlong j A (shell 1 16) fun x => h (x + a) := by
      refine ⟨hh.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn
        fun x hx => mem_shell_add ha hx, fun x hx => hh.norm_eq_one _ (mem_shell_add ha hx),
        fun x s hx => ?_⟩
      rw [fderiv_comp_add_right, hh.fderiv_eq _ s (mem_shell_add ha hx), hAa x hx]
    have h3 := hh.eq_mul_of_isPreconnected hA hW h2 isOpen_univ isPreconnected_univ (x := b)
      (fun s _ => mem_shell_add (hπj s) hbW) (mem_univ 0) (mem_univ (x 0))
    simp only [map_zero, add_zero, ← hjx] at h3
    show h (axisPart (x + a) + b) = h (axisPart x + b) * _
    rw [map_add, ha, add_comm (axisPart x) b, ← h3]
    congr 1
    abel

/-- The coordinates of the points of a segment. -/
private theorem exists_apply_eq_of_mem_segment {p q z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ segment ℝ p q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i, z i = (1 - t) * p i + t * q i := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨t, ht.1, ht.2, fun i => by simp⟩

private theorem segment_south_east {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ segment ℝ (axisPart x + EuclideanSpace.single 3 (-8))
      (axisPart x + EuclideanSpace.single 1 8)) :
    z 0 = x 0 ∧ 9 ≤ axisSq z ∧ axisSq z ≤ 64 ∧ 0 ≤ z 1 ∧ z 3 ≤ 0 := by
  obtain ⟨t, ht0, ht1, hzt⟩ := exists_apply_eq_of_mem_segment hz
  have e0 : z 0 = x 0 := by simp [hzt, axisPart_apply]; ring
  have e1 : z 1 = t * 8 := by simp [hzt, axisPart_apply]
  have e2 : z 2 = 0 := by simp [hzt, axisPart_apply]
  have e3 : z 3 = (1 - t) * -8 := by simp [hzt, axisPart_apply]
  rw [axisSq, e1, e2, e3]
  refine ⟨e0, ?_, ?_, by linarith, by linarith⟩
  · nlinarith [sq_nonneg (2 * t - 1)]
  · nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]

private theorem segment_east {z : EuclideanSpace ℝ (Fin 4)} {m : ℝ} (hm : m ^ 2 = 64)
    (hz : z ∈ segment ℝ (axisPart x + EuclideanSpace.single 1 8)
      (axisPart x + EuclideanSpace.single 2 m)) :
    z 0 = x 0 ∧ 9 ≤ axisSq z ∧ axisSq z ≤ 64 ∧ z 3 = 0 := by
  obtain ⟨t, ht0, ht1, hzt⟩ := exists_apply_eq_of_mem_segment hz
  have e0 : z 0 = x 0 := by simp [hzt, axisPart_apply]; ring
  have e1 : z 1 = (1 - t) * 8 := by simp [hzt, axisPart_apply]
  have e2 : z 2 = t * m := by simp [hzt, axisPart_apply]
  have e3 : z 3 = 0 := by simp [hzt, axisPart_apply]
  rw [axisSq, e1, e2, e3, mul_pow t m, hm]
  refine ⟨e0, ?_, ?_, rfl⟩
  · nlinarith [sq_nonneg (2 * t - 1)]
  · nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]

private theorem segment_band {z : EuclideanSpace ℝ (Fin 4)} {m : ℝ} (hm : m ^ 2 = 64)
    (hmx : 0 ≤ m * x 2)
    (h1 : 16 < axisSq x) (h2 : axisSq x < 64) (h3 : -1 < x 3) (h4 : x 3 < 1)
    (hz : z ∈ segment ℝ (axisPart x + EuclideanSpace.single 2 m) x) :
    z 0 = x 0 ∧ 9 ≤ axisSq z ∧ axisSq z ≤ 64 ∧ -2 ≤ z 3 ∧ z 3 ≤ 2 := by
  obtain ⟨t, ht0, ht1, hzt⟩ := exists_apply_eq_of_mem_segment hz
  have e0 : z 0 = x 0 := by simp [hzt, axisPart_apply]; ring
  have e1 : z 1 = t * x 1 := by simp [hzt, axisPart_apply]
  have e2 : z 2 = (1 - t) * m + t * x 2 := by simp [hzt, axisPart_apply]
  have e3 : z 3 = t * x 3 := by simp [hzt, axisPart_apply]
  have e4 : axisSq z = (1 - t) ^ 2 * 64 + 2 * (t * (1 - t)) * (m * x 2) + t ^ 2 * axisSq x := by
    rw [axisSq, axisSq, e1, e2, e3, ← hm]
    ring
  have e5 : m * x 2 ≤ 64 := by
    unfold axisSq at h2
    nlinarith [sq_nonneg (m - x 2), sq_nonneg (x 1), sq_nonneg (x 3)]
  have e6 := mul_nonneg ht0 (sub_nonneg.2 ht1)
  rw [e3, e4]
  refine ⟨e0, ?_, ?_, by nlinarith, by nlinarith⟩
  · nlinarith [mul_nonneg e6 hmx, mul_le_mul_of_nonneg_left h1.le (sq_nonneg t),
      sq_nonneg (5 * t - 4)]
  · nlinarith [mul_le_mul_of_nonneg_left e5 e6, mul_le_mul_of_nonneg_left h2.le (sq_nonneg t)]

/-- Points of a slice near the axis are near each other. -/
private theorem norm_sub_le_sixteen {p q : EuclideanSpace ℝ (Fin 4)} (h0 : p 0 = q 0)
    (hp : axisSq p ≤ 64)
    (hq : axisSq q ≤ 64) : ‖p - q‖ ≤ 16 := by
  refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [PiLp.sub_apply, h0, sub_self]
  unfold axisSq at hp hq
  nlinarith [sq_nonneg (p 1 + q 1), sq_nonneg (p 2 + q 2), sq_nonneg (p 3 + q 3)]

/-- **The frames on the two halves of the shell** are near each other on the band between them. -/
theorem exists_halfFrames (hA : IsConnectionOn A (shell 1 16)) (hφ0 : ∀ s, 0 ≤ φ s)
    (hφ : ∀ x ∈ shell 1 16, ∀ v w, ‖formCurvature A x v w‖ ≤ φ (x 0) * ‖v‖ * ‖w‖)
    {a : EuclideanSpace ℝ (Fin 4)} (ha : axisPart a = a) (hAa : ∀ x ∈ shell 1 16, A (x + a) = A x) :
    ∃ (u v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]) (c : ℍ[ℝ]),
      (∀ x ∈ shell 4 8, -1 < x 3 → ContDiffAt ℝ ∞ u x ∧ ‖u x‖ = 1 ∧
        ‖gaugeForm u A x‖ ≤ 48 * φ (x 0) ∧ u (x + a) = u x * c) ∧
      (∀ x ∈ shell 4 8, x 3 < 1 → ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1 ∧
        ‖gaugeForm v A x‖ ≤ 48 * φ (x 0) ∧ v (x + a) = v x * c) ∧
      ∀ x ∈ shell 4 8, -1 < x 3 → x 3 < 1 → ‖u x - v x‖ ≤ 4608 * φ (x 0) := by
  have hW := isOpen_shell 1 16
  have hac (x) (hx : x ∈ shell 1 16) : x + a ∈ shell 1 16 ∧ A (x + a) = A x :=
    ⟨mem_shell_add ha hx, hAa x hx⟩
  -- the base points of the slices
  set bN : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 8 with hbN
  set bE : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 8 with hbE
  set bS : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 (-8) with hbS
  have hN0 : bN 0 = 0 := by simp [hbN]
  have hE0 : bE 0 = 0 := by simp [hbE]
  have hS0 : bS 0 = 0 := by simp [hbS]
  have hN : axisSq bN = 64 := by simp [hbN, axisSq]; norm_num
  have hE : axisSq bE = 64 := by simp [hbE, axisSq]; norm_num
  have hS : axisSq bS = 64 := by simp [hbS, axisSq]; norm_num
  have hDN (x) (h1 : 9 ≤ axisSq x) (h2 : axisSq x ≤ 64) (h3 : -2 ≤ x 3) :
      x ∈ rayDomain axisPart bN (shell 1 16) := mem_rayDomain hN h1 h2 (by simp [hbN]; linarith)
  have hDE (x) (h1 : 9 ≤ axisSq x) (h2 : axisSq x ≤ 64) (h3 : -2 ≤ x 1) :
      x ∈ rayDomain axisPart bE (shell 1 16) := mem_rayDomain hE h1 h2 (by simp [hbE]; linarith)
  have hDS (x) (h1 : 9 ≤ axisSq x) (h2 : axisSq x ≤ 64) (h3 : x 3 ≤ 2) :
      x ∈ rayDomain axisPart bS (shell 1 16) := mem_rayDomain hS h1 h2 (by simp [hbS]; linarith)
  obtain ⟨h, c, hh, hh1, hh0, hhc⟩ := exists_lineFrame hA hN0 hN ha hAa
  obtain ⟨vN, hvN, hvN1, hvNb, hvNn, hvNa⟩ := exists_nextFrame hA hφ0 hφ hN0 hN isOpen_univ
    hh.contDiffOn (fun x _ => hh1 x) (fun _ => mem_univ _) (M := 0) (fun x w => by rw [hh0]; simp)
  have hvNa' := hvNa a c ha hac fun x _ => hhc x
  have hline {b : EuclideanSpace ℝ (Fin 4)} (hb : b 0 = 0) {v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
    {M : ℝ} (x w : EuclideanSpace ℝ (Fin 4))
      (hv : ‖gaugeForm v A (axisPart x + b)‖ ≤ M * φ ((axisPart x + b) 0)) :
      ‖gaugeForm v A (axisPart x + b) (axisPart w)‖ ≤ M * φ (x 0) * ‖w‖ := by
    have h1 : (axisPart x + b) 0 = x 0 := by simp [axisPart_apply, hb]
    rw [h1] at hv
    exact ((gaugeForm v A (axisPart x + b)).le_opNorm _).trans
      (mul_le_mul hv (norm_axisPart_le w) (norm_nonneg _) ((norm_nonneg _).trans hv))
  have hE' (x : EuclideanSpace ℝ (Fin 4)) : axisSq (axisPart x + bE) = 64 := by
    simp [axisSq, axisPart_apply, hbE]
    norm_num
  have hS' (x : EuclideanSpace ℝ (Fin 4)) : axisSq (axisPart x + bS) = 64 := by
    simp [axisSq, axisPart_apply, hbS]
    norm_num
  have hEN (x : EuclideanSpace ℝ (Fin 4)) : axisPart x + bE ∈ rayDomain axisPart bN (shell 1 16) :=
    hDN _ (by rw [hE']; norm_num) (hE' x).le (by simp [axisPart_apply, hbE])
  have hSE (x : EuclideanSpace ℝ (Fin 4)) : axisPart x + bS ∈ rayDomain axisPart bE (shell 1 16) :=
    hDE _ (by rw [hS']; norm_num) (hS' x).le (by simp [axisPart_apply, hbS])
  obtain ⟨vE, hvE, hvE1, hvEb, hvEn, hvEa⟩ := exists_nextFrame hA hφ0 hφ hE0 hE
    (isOpen_rayDomain hW) hvN hvN1 hEN fun x w => hline hE0 x w (hvNn _ (hEN x) (hE' x).le)
  have hvEa' := hvEa a c ha hac hvNa'
  obtain ⟨vS, hvS, hvS1, hvSb, hvSn, hvSa⟩ := exists_nextFrame hA hφ0 hφ hS0 hS
    (isOpen_rayDomain hW) hvE hvE1 hSE fun x w => hline hS0 x w (hvEn _ (hSE x) (hS' x).le)
  have hvSa' := hvSa a c ha hac hvEa'
  have hD {b : EuclideanSpace ℝ (Fin 4)} {v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
    (hv : ContDiffOn ℝ ∞ v (rayDomain axisPart b (shell 1 16)))
      {x : EuclideanSpace ℝ (Fin 4)}
      (hx : x ∈ rayDomain axisPart b (shell 1 16)) : ContDiffAt ℝ ∞ v x :=
    hv.contDiffAt ((isOpen_rayDomain hW).mem_nhds hx)
  have hsh {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ shell 4 8) : 16 < axisSq x ∧ axisSq x < 64 := by
    have h1 := hx.1
    have h2 := hx.2
    norm_num at h1 h2
    exact ⟨h1, h2⟩
  -- all frames at the points of a slice
  have hN' {x z : EuclideanSpace ℝ (Fin 4)} (h0 : z 0 = x 0) (h1 : 9 ≤ axisSq z)
    (h2 : axisSq z ≤ 64) (h3 : -2 ≤ z 3) :
      DifferentiableAt ℝ vN z ∧ ‖vN z‖ = 1 ∧ ‖gaugeForm vN A z‖ ≤ 48 * φ (x 0) := by
    have hz := hDN z h1 h2 h3
    have h4 := hvNn z hz h2
    rw [h0] at h4
    exact ⟨(hD hvN hz).differentiableAt (by simp), hvN1 z hz, by linarith [hφ0 (x 0)]⟩
  have hE'' {x z : EuclideanSpace ℝ (Fin 4)} (h0 : z 0 = x 0) (h1 : 9 ≤ axisSq z)
    (h2 : axisSq z ≤ 64) (h3 : -2 ≤ z 1) :
      DifferentiableAt ℝ vE z ∧ ‖vE z‖ = 1 ∧ ‖gaugeForm vE A z‖ ≤ 48 * φ (x 0) := by
    have hz := hDE z h1 h2 h3
    have h4 := hvEn z hz h2
    rw [h0] at h4
    exact ⟨(hD hvE hz).differentiableAt (by simp), hvE1 z hz, by linarith [hφ0 (x 0)]⟩
  have hS'' {x z : EuclideanSpace ℝ (Fin 4)} (h0 : z 0 = x 0) (h1 : 9 ≤ axisSq z)
    (h2 : axisSq z ≤ 64) (h3 : z 3 ≤ 2) :
      DifferentiableAt ℝ vS z ∧ ‖vS z‖ = 1 ∧ ‖gaugeForm vS A z‖ ≤ 48 * φ (x 0) := by
    have hz := hDS z h1 h2 h3
    have h4 := hvSn z hz h2
    rw [h0] at h4
    exact ⟨(hD hvS hz).differentiableAt (by simp), hvS1 z hz, by linarith [hφ0 (x 0)]⟩
  refine ⟨vN, vS, c, fun x hx hx3 => ?_, fun x hx hx3 => ?_, fun x hx hx3 hx3' => ?_⟩
  · obtain ⟨h1, h2⟩ := hsh hx
    have hz := hDN x (by linarith) h2.le (by linarith)
    exact ⟨hD hvN hz, hvN1 x hz, (hN' rfl (by linarith) h2.le (by linarith)).2.2, hvNa' x hz⟩
  · obtain ⟨h1, h2⟩ := hsh hx
    have hz := hDS x (by linarith) h2.le (by linarith)
    exact ⟨hD hvS hz, hvS1 x hz, (hS'' rfl (by linarith) h2.le (by linarith)).2.2, hvSa' x hz⟩
  · obtain ⟨h1, h2⟩ := hsh hx
    have hre {z : EuclideanSpace ℝ (Fin 4)} (hz : 9 ≤ axisSq z) (hz' : axisSq z ≤ 64)
      (w : EuclideanSpace ℝ (Fin 4)) : (A z w).re = 0 :=
      hA.re z w ⟨by linarith, by linarith⟩
    obtain ⟨m, hm, hmx⟩ : ∃ m : ℝ, m ^ 2 = 64 ∧ 0 ≤ m * x 2 := by
      rcases le_total 0 (x 2) with h3 | h3
      · exact ⟨8, by norm_num, by linarith⟩
      · exact ⟨-8, by norm_num, by linarith⟩
    -- three segments from the third base point to the point
    have c1 := norm_sub_le_of_segment (A := A) (u := vE) (v := vS) (x := axisPart x + bS)
      (y := axisPart x + bE) (L := 48 * φ (x 0)) (fun z hz => by
        obtain ⟨z0, z1, z2, z3, z4⟩ := segment_south_east hz
        exact hre z1 z2) (fun z hz => by
        obtain ⟨z0, z1, z2, z3, z4⟩ := segment_south_east hz
        exact hE'' z0 z1 z2 (by linarith)) fun z hz => by
        obtain ⟨z0, z1, z2, z3, z4⟩ := segment_south_east hz
        exact hS'' z0 z1 z2 (by linarith)
    have c2 := norm_sub_le_of_segment (A := A) (u := vN) (v := vS) (x := axisPart x + bE)
      (y := axisPart x + EuclideanSpace.single 2 m) (L := 48 * φ (x 0)) (fun z hz => by
        obtain ⟨z0, z1, z2, z3⟩ := segment_east hm hz
        exact hre z1 z2) (fun z hz => by
        obtain ⟨z0, z1, z2, z3⟩ := segment_east hm hz
        exact hN' z0 z1 z2 (by linarith)) fun z hz => by
        obtain ⟨z0, z1, z2, z3⟩ := segment_east hm hz
        exact hS'' z0 z1 z2 (by linarith)
    have c3 := norm_sub_le_of_segment (A := A) (u := vN) (v := vS)
      (x := axisPart x + EuclideanSpace.single 2 m) (y := x) (L := 48 * φ (x 0)) (fun z hz => by
        obtain ⟨z0, z1, z2, z3, z4⟩ := segment_band hm hmx h1 h2 hx3 hx3' hz
        exact hre z1 z2) (fun z hz => by
        obtain ⟨z0, z1, z2, z3, z4⟩ := segment_band hm hmx h1 h2 hx3 hx3' hz
        exact hN' z0 z1 z2 z3) fun z hz => by
        obtain ⟨z0, z1, z2, z3, z4⟩ := segment_band hm hmx h1 h2 hx3 hx3' hz
        exact hS'' z0 z1 z2 z4
    obtain ⟨p0, -, p2, -⟩ := segment_east (x := x) hm (right_mem_segment ℝ _ _)
    obtain ⟨q0, -, q2, -⟩ := segment_east (x := x) hm (left_mem_segment ℝ _ _)
    obtain ⟨r0, -, r2, -⟩ := segment_south_east (x := x) (left_mem_segment ℝ _ _)
    have d1 := norm_sub_le_sixteen (q0.trans r0.symm) q2 r2
    have d2 := norm_sub_le_sixteen (p0.trans q0.symm) p2 q2
    have d3 := norm_sub_le_sixteen p0.symm h2.le p2
    rw [hvSb, sub_self, norm_zero] at c1
    rw [← hvEb] at c2
    have h0 : 0 ≤ 2 * (48 * φ (x 0)) := by linarith [hφ0 (x 0)]
    linarith [mul_le_mul_of_nonneg_left d1 h0, mul_le_mul_of_nonneg_left d2 h0,
      mul_le_mul_of_nonneg_left d3 h0]

/-- **The gauge on a shell of radius one about the axis.**  The factor `c` is the holonomy along
the period `a`. -/
theorem exists_shellGauge_one : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]} {φ : ℝ → ℝ}
      {a : EuclideanSpace ℝ (Fin 4)}, IsConnectionOn A (shell 1 16) →
      (∀ s, 0 ≤ φ s ∧ φ s ≤ δ) →
      (∀ x ∈ shell 1 16, ∀ v w, ‖formCurvature A x v w‖ ≤ φ (x 0) * ‖v‖ * ‖w‖) →
      axisPart a = a → (∀ x ∈ shell 1 16, A (x + a) = A x) →
        ∃ (v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]) (c : ℍ[ℝ]), ∀ x ∈ shell 4 8, ContDiffAt ℝ ∞ v x ∧
          ‖v x‖ = 1 ∧
          ‖gaugeForm v A x‖ ≤ C * φ (x 0) ∧ v (x + a) = v x * c := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  refine ⟨1 / 9216, 2 * (2 * (48 + 4608 * D)), by norm_num, by positivity,
    fun {A φ a} hA hφδ hφ ha hAa => ?_⟩
  obtain ⟨u, v, c, hu, hv, huv⟩ := exists_halfFrames hA (fun s => (hφδ s).1) hφ ha hAa
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 4) → ℝ := ![fun x => 1 - stepCutoff (-1 / 2) (x 3),
    fun x => stepCutoff (-1 / 2) (x 3)]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] := ![u, v]
  have hp : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 3 :=
    (EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  have hψ (i) : ContDiff ℝ ∞ (ψ i) := by
    fin_cases i
    · exact contDiff_const.sub ((contDiff_stepCutoff _).comp hp)
    · exact (contDiff_stepCutoff _).comp hp
  have hψ0 (i) (x) : 0 ≤ ψ i x := by
    fin_cases i
    · exact sub_nonneg.2 (stepCutoff_le_one _ _)
    · exact stepCutoff_nonneg _ _
  have hψ1 (x) : ∑ i, ψ i x = 1 := by simp [ψ]
  have hψD (i) (x) : ‖fderiv ℝ (ψ i) x‖ ≤ D := by
    have h1 : ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 4) => stepCutoff (-1 / 2) (x 3)) x‖ ≤ D := by
      have h2 := ((((contDiff_stepCutoff (-1 / 2)).differentiable (by simp))
          (x 3)).hasDerivAt.comp_hasFDerivAt
        x (EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt).fderiv
      refine ContinuousLinearMap.opNorm_le_bound _ hD0 fun w => ?_
      refine (congrArg norm (DFunLike.congr_fun h2 w)).trans_le ?_
      rw [smul_apply, norm_smul]
      exact mul_le_mul (hD _ _) (PiLp.norm_apply_le w 3) (norm_nonneg _) hD0
    fin_cases i
    · show ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 4) => 1 - stepCutoff (-1 / 2) (x 3)) x‖ ≤ D
      rwa [fderiv_const_sub, norm_neg]
    · exact h1
  let V : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] := fun x => ∑ i, ψ i x • f i x
  refine ⟨fun x => ‖V x‖⁻¹ • V x, c, fun x hx => ?_⟩
  have hφx := hφδ (x 0)
  have hxa := mem_shell_add ha hx
  have hxa3 : (x + a) 3 = x 3 := by
    rw [← ha]
    simp [axisPart_apply]
  obtain ⟨J, hJ0, hJ, hJη⟩ : ∃ J : Finset (Fin 2), (∀ i ∉ J, ψ i =ᶠ[𝓝 x] 0) ∧
      (∀ i ∈ J, ContDiffAt ℝ ∞ (f i) x ∧ ‖f i x‖ = 1 ∧ ‖gaugeForm (f i) A x‖ ≤ 48 * φ (x 0) ∧
        f i (x + a) = f i x * c ∧ ‖f i (x + a)‖ = 1) ∧
      ∀ i ∈ J, ∀ j ∈ J, ‖f i x - f j x‖ ≤ 4608 * φ (x 0) := by
    have h0 (h : x 3 < 1) : ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1 ∧ ‖gaugeForm v A x‖ ≤ 48 * φ (x 0) ∧
        v (x + a) = v x * c ∧ ‖v (x + a)‖ = 1 := by
      obtain ⟨h1, h2, h3, h4⟩ := hv x hx h
      exact ⟨h1, h2, h3, h4, (hv _ hxa (hxa3 ▸ h)).2.1⟩
    have h1 (h : -1 < x 3) : ContDiffAt ℝ ∞ u x ∧ ‖u x‖ = 1 ∧ ‖gaugeForm u A x‖ ≤ 48 * φ (x 0) ∧
        u (x + a) = u x * c ∧ ‖u (x + a)‖ = 1 := by
      obtain ⟨h1, h2, h3, h4⟩ := hu x hx h
      exact ⟨h1, h2, h3, h4, (hu _ hxa (hxa3 ▸ h)).2.1⟩
    have h2 : 0 ≤ 4608 * φ (x 0) := by linarith
    by_cases hN : -1 < x 3
    · by_cases hS : x 3 < 1
      · refine ⟨Finset.univ, fun i hi => absurd (Finset.mem_univ i) hi, fun i _ => ?_,
            fun i _ j _ => ?_⟩
        · fin_cases i
          exacts [h1 hN, h0 hS]
        · have h3 := huv x hx hN hS
          fin_cases i <;> fin_cases j
          · simpa [f] using h2
          · exact h3
          · exact (norm_sub_rev _ _).trans_le h3
          · simpa [f] using h2
      · refine ⟨{0}, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
        · obtain rfl : i = 1 := by
            fin_cases i
            · simp at hi
            · rfl
          have h3 : ∀ᶠ y in 𝓝 x, (1 / 2 : ℝ) < y 3 := hp.continuous.continuousAt.eventually_const_lt
            (by linarith)
          filter_upwards [h3] with y hy
          exact stepCutoff_eq_zero (by linarith)
        · obtain rfl := Finset.mem_singleton.1 hi
          exact h1 hN
        · obtain rfl := Finset.mem_singleton.1 hi
          obtain rfl := Finset.mem_singleton.1 hj
          simpa using h2
    · refine ⟨{1}, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
      · obtain rfl : i = 0 := by
          fin_cases i
          · rfl
          · simp at hi
        have h3 : ∀ᶠ y in 𝓝 x, y 3 < (-1 / 2 : ℝ) := hp.continuous.continuousAt.eventually_lt_const
          (by linarith)
        filter_upwards [h3] with y hy
        exact sub_eq_zero.2 (stepCutoff_eq_one hy.le).symm
      · obtain rfl := Finset.mem_singleton.1 hi
        exact h0 (by linarith)
      · obtain rfl := Finset.mem_singleton.1 hi
        obtain rfl := Finset.mem_singleton.1 hj
        simpa using h2
  have hJ1 : ∑ i ∈ J, ψ i x = 1 := by
    rw [← hψ1 x]
    exact Finset.sum_subset (Finset.subset_univ J) fun i _ hi => (hJ0 i hi).eq_of_nhds
  obtain ⟨i₀, hi₀⟩ : J.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hJ1
  have hre (w) : (A x w).re = 0 := hA.re x w ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨b1, b2⟩ := norm_leftCovDeriv_average_le (ψ := ψ) (v := f) hre hJ0
    (fun i _ => (hψ i).contDiffAt.differentiableAt (by simp)) (fun i _ => hψ0 i x) hJ1.ge
    (fun i hi => (hJ i hi).1.differentiableAt (by simp)) (fun i hi => (hJ i hi).2.1) hJη
    (by linarith)
  have hV0 : V x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hV : ContDiffAt ℝ ∞ V x := by
    refine ContDiffAt.sum fun i _ => ?_
    by_cases hi : i ∈ J
    · exact (hψ i).contDiffAt.smul (hJ i hi).1
    · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hJ0 i hi] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  have hV1 : ‖‖V x‖⁻¹ • V x‖ = 1 := norm_smul_inv_norm hV0
  refine ⟨contDiffAt_normalize hV hV0, hV1, ?_, ?_⟩
  · rw [norm_gaugeForm (u := fun x => ‖V x‖⁻¹ • V x) hV1]
    refine b2.trans ?_
    have h1 : ∑ i ∈ J, (‖leftCovDeriv A (f i) x‖ + 4608 * φ (x 0) * ‖fderiv ℝ (ψ i) x‖) ≤
        2 * ((48 + 4608 * D) * φ (x 0)) := by
      refine (Finset.sum_le_card_nsmul J _ ((48 + 4608 * D) * φ (x 0)) fun i hi => ?_).trans ?_
      · rw [← norm_gaugeForm (hJ i hi).2.1]
        have h2 := mul_le_mul_of_nonneg_left (hψD i x) (by linarith : 0 ≤ 4608 * φ (x 0))
        linarith [(hJ i hi).2.2.1]
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hφx.1)
        exact_mod_cast (Finset.card_le_univ J).trans (by simp)
    linarith
  · have hc : ‖c‖ = 1 := by
      obtain ⟨-, h1, -, h2, h3⟩ := hJ i₀ hi₀
      rwa [h2, norm_mul, h1, one_mul] at h3
    have h1 : V (x + a) = V x * c := by
      simp only [V, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ψ i (x + a) = ψ i x := by
        fin_cases i
        · exact congrArg (fun t => 1 - stepCutoff (-1 / 2) t) hxa3
        · exact congrArg (stepCutoff (-1 / 2)) hxa3
      by_cases hi : i ∈ J
      · rw [h2, (hJ i hi).2.2.2.1, smul_mul_assoc]
      · rw [h2, (hJ0 i hi).eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul, zero_mul]
    simp only [h1, norm_mul, hc, mul_one, smul_mul_assoc]

end FurtherProofs.InstantonKnot.ThinCircle
