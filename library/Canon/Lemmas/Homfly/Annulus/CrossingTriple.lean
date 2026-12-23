/-
The crossing triple of three closed braids in the annulus.
-/
import Canon.Lemmas.Homfly.Annulus.CrossingWindow
import Canon.Homfly.SkeinPush
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The crossing triple of closed braids in the annulus

The window of `Canon.Lemmas.Homfly.Annulus.CrossingWindow` is the image of a cylindrical chart
(`Homfly.AnnulusLoop.winChart`), in which the windows of a crossing and of its smoothing show the
standard pictures, while the loops agree outside.  So the closures of `σᵢ β`, `σᵢ⁻¹ β` and `β` are
the three members of a crossing relation of the skein.

## Main results

* `Homfly.AnnulusLoop.exists_crossing_triple`: the crossing triple of `σᵢ β`, `σᵢ⁻¹ β`, `β`.
-/

noncomputable section

namespace Homfly

namespace AnnulusLoop

open Set Braid Braid.ClosedBraid Skein
open scoped ContDiff Manifold Topology

variable {n : ℕ}

/-! ### Framed points of reparametrised and agreeing curves -/

/-- Curves that agree near the parameters have the same framed points there. -/
theorem framedPointsOn_congr {γ γ' f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ}
    (h : ∀ t ∈ s, γ =ᶠ[𝓝 t] γ') : framedPointsOn γ f s = framedPointsOn γ' f s := by
  ext q
  constructor <;> rintro ⟨t, ht, a, e, b, ha, he, rfl⟩ <;>
    exact ⟨t, ht, a, e, b, ha, he, by simp only [(h t ht).eq_of_nhds, (h t ht).deriv_eq]⟩

/-- Differentiable curves that agree on a closed interval have the same framed points there. -/
theorem framedPointsOn_congr_Icc {γ γ' f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Differentiable ℝ γ) (hγ' : Differentiable ℝ γ') {α β : ℝ} (hαβ : α < β)
    (h : EqOn γ γ' (Icc α β)) :
    framedPointsOn γ f (Icc α β) = framedPointsOn γ' f (Icc α β) := by
  have hd : ∀ t ∈ Icc α β, deriv γ t = deriv γ' t := fun t ht => by
    have hu := uniqueDiffOn_Icc hαβ t ht
    rw [← (hγ t).derivWithin hu, ← (hγ' t).derivWithin hu]
    exact derivWithin_congr h (h ht)
  ext q
  constructor <;> rintro ⟨t, ht, a, e, b, ha, he, rfl⟩ <;>
    exact ⟨t, ht, a, e, b, ha, he, by simp only [h ht, hd t ht]⟩

/-- The framed points of a curve run through by an increasing affine parameter. -/
theorem framedPointsOn_comp_affine (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c) (d : ℝ) (s : Set ℝ) :
    framedPointsOn (fun t => γ (d + c * t)) (fun _ => f) s =
      framedPointsOn γ (fun _ => f) ((fun t => d + c * t) '' s) := by
  have hd : ∀ t, deriv (fun t => γ (d + c * t)) t = c • deriv γ (d + c * t) := fun t => by
    rw [deriv_comp_mul_left c (fun u => γ (d + u)), deriv_comp_const_add]
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨d + c * t, mem_image_of_mem _ ht, a * c, e, b * c, mul_pos ha hc, he,
      by simp only [hd, smul_smul]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, e, b, ha, he, rfl⟩
    exact ⟨t, ht, a / c, e, b / c, div_pos ha hc, he,
      by simp only [hd, smul_smul, div_mul_cancel₀ _ hc.ne']⟩

/-- A map carries the framed points of a curve to those of the image curve, the field being
carried by the differential. -/
theorem image_pushPoints_framedPointsOn {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} (hγ : Differentiable ℝ γ)
    (hh : ∀ t ∈ s, DifferentiableAt ℝ h (γ t)) :
    pushPoints h '' framedPointsOn γ f s =
      framedPointsOn (h ∘ γ) (fun t => fderiv ℝ h (γ t) (f t)) s := by
  have hd : ∀ t ∈ s, deriv (h ∘ γ) t = fderiv ℝ h (γ t) (deriv γ t) := fun t ht =>
    ((hh t ht).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, ht, a, e, b, ha, he, by simp [pushPoints, hd t ht]⟩
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by simp [pushPoints, hd t ht]⟩

/-- The framed points of a loop are those of its strands over the first turn. -/
theorem loopPoints_eq_Icc {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (h : IsConfLoop π r z) : loopPoints r z = ⋃ a, framedPointsOn
      (fun θ => cyl (squashPos r z a θ) θ) (fun _ => vertical) (Icc 0 (2 * Real.pi)) := by
  refine subset_antisymm (fun q hq => ?_)
    (iUnion_mono fun a q ⟨t, _, hq⟩ => ⟨t, mem_univ t, hq⟩)
  obtain ⟨a, t, -, c, e, b, hc, he, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨k, θ, hθ, rfl⟩ := exists_int_mul_add_mem_Ico t
  have hfun : (fun t => cyl (squashPos r z a (t + k * (2 * Real.pi))) (t + k * (2 * Real.pi))) =
      fun t => cyl (squashPos r z ((π ^ k) a) t) t := funext fun t => by
    simp only [cyl_add_int_mul_two_pi, squashPos, h.shift_r_int, h.shift_z_int]
  refine mem_iUnion.2 ⟨(π ^ k) a, θ, ⟨hθ.1, hθ.2.le⟩, c, e, b, hc, he, ?_⟩
  have hd : deriv (fun t => cyl (squashPos r z a t) t) (θ + k * (2 * Real.pi)) =
      deriv (fun t => cyl (squashPos r z ((π ^ k) a) t) t) θ := by
    rw [← hfun, deriv_comp_add_const (fun t => cyl (squashPos r z a t) t)]
  rw [hd]
  exact Prod.ext (congrFun hfun θ) rfl

/-! ### The chart of the window -/

/-- The chart of the window: `p 0 + p 1` runs along the window, `p 0 - p 1` across the two slots
and `p 2` is the height. -/
def winChart (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cyl (squash (winRadius i (p 0 - p 1)), p 2) (winAngle (p 0 + p 1))

/-- The chart is smooth. -/
theorem contDiff_winChart (i : Fin (n - 1)) : ContDiff ℝ ∞ (winChart i) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_euclidean.1 contDiff_id k
  refine contDiff_cyl ((contDiff_squash ((contDiff_winRadius i).comp ((hc 0).sub (hc 1)))
    fun _ => winRadius_pos _ _).prodMk (hc 2)) ?_
  exact contDiff_const.add (contDiff_const.mul ((hc 0).add (hc 1)))

/-- The squashed radius increases with the coordinate across the window, at a positive rate. -/
theorem exists_hasDerivAt_squash_winRadius (i : Fin (n - 1)) (w : ℝ) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ HasDerivAt (fun w => squash (winRadius i w)) ρ' w := by
  set k := (Real.log ((n : ℝ) - i) - Real.log ((n : ℝ) - i - 1)) / 20 with hk
  have hk0 : 0 < k := by
    have := log_inner_lt i
    positivity
  have hR : HasDerivAt (winRadius i) (winRadius i w * k) w := by
    have h := ((((hasDerivAt_id w).div_const 20).mul_const
      (Real.log ((n : ℝ) - i) - Real.log ((n : ℝ) - i - 1))).const_add
      ((Real.log ((n : ℝ) - i) + Real.log ((n : ℝ) - i - 1)) / 2)).exp
    refine h.congr_deriv ?_
    rw [hk]
    show winRadius i w * _ = _
    ring
  have hpos := winRadius_pos i w
  have h1 : (1 : ℝ) + winRadius i w ≠ 0 := by linarith
  refine ⟨winRadius i w * k / (1 + winRadius i w) ^ 2, by positivity, ?_⟩
  have h := (hR.div (hR.const_add 1) h1).const_add 1
  exact h.congr_deriv (by ring)

/-- The differential of the chart. -/
theorem exists_fderiv_winChart (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ ρ ρ' : ℝ, 0 < ρ ∧ 0 < ρ' ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (winChart i) p v =
        !₂[ρ' * (v 0 - v 1) * Real.cos (winAngle (p 0 + p 1)) -
            ρ * (Real.pi / 40 * (v 0 + v 1)) * Real.sin (winAngle (p 0 + p 1)),
          ρ' * (v 0 - v 1) * Real.sin (winAngle (p 0 + p 1)) +
            ρ * (Real.pi / 40 * (v 0 + v 1)) * Real.cos (winAngle (p 0 + p 1)), v 2] := by
  obtain ⟨ρ', hρ', hd⟩ := exists_hasDerivAt_squash_winRadius i (p 0 - p 1)
  refine ⟨squash (winRadius i (p 0 - p 1)), ρ',
    zero_lt_one.trans (one_lt_squash (winRadius_pos _ _)), hρ', fun v => ?_⟩
  have hline : HasDerivAt (fun t : ℝ => winChart i (p + t • v))
      (fderiv ℝ (winChart i) p v) 0 :=
    HasFDerivAt.hasLineDerivAt (((contDiff_winChart i).differentiable (by simp)) p).hasFDerivAt v
  have hc : ∀ k : Fin 3, HasDerivAt (fun t : ℝ => winChart i (p + t • v) k)
      (fderiv ℝ (winChart i) p v k) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hr : HasDerivAt (fun t : ℝ => squash (winRadius i ((p 0 - p 1) + t * (v 0 - v 1))))
      (ρ' * (v 0 - v 1)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (v 0 - v 1)).const_add (p 0 - p 1)
    rw [one_mul] at h
    have hd' : HasDerivAt (fun w => squash (winRadius i w)) ρ'
        ((p 0 - p 1) + id (0 : ℝ) * (v 0 - v 1)) := by simpa using hd
    exact (hd'.comp (0 : ℝ) h :)
  have hθ : HasDerivAt (fun t : ℝ => winAngle ((p 0 + p 1) + t * (v 0 + v 1)))
      (Real.pi / 40 * (v 0 + v 1)) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (v 0 + v 1)).const_add (p 0 + p 1)).const_mul
      (Real.pi / 40)).const_add (Real.pi / 2)
    rw [one_mul] at h
    exact h
  have e0 : (fun t : ℝ => winChart i (p + t • v) 0) = fun t =>
      squash (winRadius i ((p 0 - p 1) + t * (v 0 - v 1))) *
        Real.cos (winAngle ((p 0 + p 1) + t * (v 0 + v 1))) := funext fun t => by
    simp only [winChart, cyl_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring_nf
  have e1 : (fun t : ℝ => winChart i (p + t • v) 1) = fun t =>
      squash (winRadius i ((p 0 - p 1) + t * (v 0 - v 1))) *
        Real.sin (winAngle ((p 0 + p 1) + t * (v 0 + v 1))) := funext fun t => by
    simp only [winChart, cyl_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring_nf
  have e2 : (fun t : ℝ => winChart i (p + t • v) 2) = fun t => p 2 + t * v 2 := funext fun t => by
    simp only [winChart, cyl_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  have h0' := h0.unique (hr.mul hθ.cos)
  have h1' := h1.unique (hr.mul hθ.sin)
  have h2' := h2.unique (((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2))
  simp only [zero_mul, add_zero, one_mul] at h0' h1' h2'
  ext k
  fin_cases k <;> simp [h0', h1', h2'] <;> ring

/-- The differential of the chart keeps the vertical vector. -/
theorem fderiv_winChart_vertical (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (winChart i) p vertical = vertical := by
  obtain ⟨ρ, ρ', -, -, h⟩ := exists_fderiv_winChart i p
  rw [h]
  ext k
  fin_cases k <;> simp [vertical]

/-- The chart has positive Jacobian. -/
theorem det_fderiv_winChart_pos (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det
      (fderiv ℝ (winChart i) p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨ρ, ρ', hρ, hρ', h⟩ := exists_fderiv_winChart i p
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, h]
  simp [Fin.ext_iff]
  nlinarith [Real.sin_sq_add_cos_sq (winAngle (p 0 + p 1)),
    mul_pos (mul_pos hρ hρ') Real.pi_pos]

/-- The chart is injective on the strip `|p 0 + p 1| ≤ 6`. -/
theorem winChart_injOn (i : Fin (n - 1)) :
    InjOn (winChart i) {p | |p 0 + p 1| ≤ 6} := by
  intro p (hp : |p 0 + p 1| ≤ 6) q (hq : |q 0 + q 1| ≤ 6) hpq
  obtain ⟨he, m, hm⟩ := cyl_eq_cyl
    (zero_lt_one.trans (one_lt_squash (winRadius_pos i _)))
    (zero_lt_one.trans (one_lt_squash (winRadius_pos i _))) hpq
  have hw := (winRadius_strictMono i).injective
    (squash_injective (winRadius_pos i _) (winRadius_pos i _) (congrArg Prod.fst he))
  have hz : p 2 = q 2 := congrArg Prod.snd he
  have hπ := Real.pi_pos
  have hm' : (p 0 + p 1) - (q 0 + q 1) = 80 * m := by
    unfold winAngle at hm
    nlinarith
  obtain ⟨h1, h2⟩ := abs_le.1 hp
  obtain ⟨h3, h4⟩ := abs_le.1 hq
  have hlo : (-1 : ℤ) < m := by
    have : (-1 : ℝ) < m := by linarith
    exact_mod_cast this
  have hhi : m < 1 := by
    have : (m : ℝ) < 1 := by linarith
    exact_mod_cast this
  obtain rfl : m = 0 := by omega
  rw [Int.cast_zero, mul_zero] at hm'
  ext k
  fin_cases k <;> simp <;> linarith

/-- A point of the standard cube lies in the strip. -/
theorem abs_add_le_of_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    |p 0 + p 1| ≤ 6 ∧ |p 0 - p 1| ≤ 6 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

variable {F : Set ℂ}

/-- The window is an oriented coordinate cube over the surface. -/
theorem isChartIn_winChart (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)
    (i : Fin (n - 1)) : IsChartIn (thickening F) (winChart i) := by
  refine ⟨⟨(contDiff_winChart i).contMDiff, fun p => ?_,
    fun p hp q hq => winChart_injOn i (abs_add_le_of_mem_standardBall hp).1
      (abs_add_le_of_mem_standardBall hq).1⟩, ?_⟩
  · exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      mfderiv_eq_fderiv (det_fderiv_winChart_pos i p)
  · rintro _ ⟨p, -, rfl⟩
    exact cyl_mem_thickening hF (one_lt_squash (winRadius_pos i _))
      (squash_lt_two (winRadius_pos i _)) _

/-- The arc of the standard cube that the chart carries to the path `P` of the window. -/
def winArc (P : ℝ → ℝ × ℝ) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(u + (P u).1) / 2, (u - (P u).1) / 2, (P u).2]

/-- The chart carries the arc of a path to that path. -/
theorem winChart_winArc (i : Fin (n - 1)) (P : ℝ → ℝ × ℝ) (u : ℝ) :
    winChart i (winArc P u) = cyl (squash (winRadius i (P u).1), (P u).2) (winAngle u) := by
  have h0 : winArc P u 0 - winArc P u 1 = (P u).1 := by simp [winArc]; ring
  have h1 : winArc P u 0 + winArc P u 1 = u := by simp [winArc]; ring
  rw [winChart, h0, h1]
  rfl

/-! ### Pictures and agreement -/

variable {i : Fin (n - 1)} {v : List (Fin (n - 1) × Bool)} {P Q P' Q' : ℝ → ℝ × ℝ} {b b' : Bool}

/-- The strand `a` of the loop of a window followed by a word, in three-space. -/
def winCurve (i : Fin (n - 1)) (v : List (Fin (n - 1) × Bool)) (P Q : ℝ → ℝ × ℝ) (b : Bool)
    (a : Fin n) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (squashPos (winR i v P Q b) (winZ i v P Q b) a θ) θ

/-- The strands are differentiable. -/
theorem differentiable_winCurve (h : IsWindow P Q b) (a : Fin n) :
    Differentiable ℝ (winCurve i v P Q b a) :=
  (contDiff_cyl (contDiff_squashPos (isConfLoop_win h) a) contDiff_id).differentiable (by simp)

/-- Over the first half turn the strands follow the window. -/
theorem winCurve_of_mem (h : IsWindow P Q b) (a : Fin n) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    winCurve i v P Q b a θ = cyl (squash (slotPos i P Q a (winTime θ)).1,
      (slotPos i P Q a (winTime θ)).2) θ := by
  simp only [winCurve, squashPos, (win_of_mem_Icc h a hθ).1, (win_of_mem_Icc h a hθ).2]

/-- In the window the strand of a slot is the image of an arc that follows the path of the
slot. -/
theorem framedPointsOn_winCurve_window (h : IsWindow P Q b) (a : Fin n) {S γ : ℝ → _}
    (hS : ∀ u, slotPos i P Q a u = (winRadius i (S u).1, (S u).2)) (hγ : Differentiable ℝ γ)
    (hγS : ∀ u ∈ Ioo (-7 : ℝ) 7, γ u = winArc S u) :
    framedPointsOn (winCurve i v P Q b a) (fun _ => vertical) (winAngle '' Icc (-6) 6) =
      pushPoints (winChart i) '' framedPointsOn γ (fun _ => vertical) (Icc (-6) 6) := by
  have hπ := Real.pi_pos
  rw [show winAngle = fun t => Real.pi / 2 + Real.pi / 40 * t from rfl,
    ← framedPointsOn_comp_affine _ vertical (by positivity),
    image_pushPoints_framedPointsOn hγ fun t _ =>
      (contDiff_winChart i).differentiable (by simp) _]
  simp only [fderiv_winChart_vertical]
  refine framedPointsOn_congr fun t ht => ?_
  have hnb : Ioo (-7 : ℝ) 7 ∈ 𝓝 t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  filter_upwards [hnb] with u hu
  have hθ : winAngle u ∈ Icc (0 : ℝ) Real.pi :=
    ⟨winAngle_neg_twenty ▸ winAngle_le_winAngle (by linarith [hu.1]),
      winAngle_twenty ▸ winAngle_le_winAngle (by linarith [hu.2])⟩
  show winCurve i v P Q b a (winAngle u) = winChart i (γ u)
  rw [winCurve_of_mem h a hθ, winTime_winAngle, hS, hγS u hu, winChart_winArc]

/-- **Inside the cube the loop of a window shows the arcs of its two paths.** -/
theorem showsPicture_win (h : IsWindow P Q b) {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm v * endPerm i b).SameCycle (f c) k)
    {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ)
    (hγP : ∀ u ∈ Ioo (-7 : ℝ) 7, γ u = winArc P u) (hδQ : ∀ u ∈ Ioo (-7 : ℝ) 7, δ u = winArc Q u)
    (hγu : ∀ u, γ u 0 + γ u 1 = u) (hδu : ∀ u, δ u 0 + δ u 1 = u) :
    ShowsPicture (winChart i)
      (framedPointsOn δ (fun _ => vertical) univ ∪ framedPointsOn γ (fun _ => vertical) univ)
      (curves (strandPerm v * endPerm i b) (winR i v P Q b) (winZ i v P Q b) f) := by
  unfold ShowsPicture
  rw [points_curves (isConfLoop_win h) hf]
  have hn : (i : ℕ) + 1 < n := by omega
  have hi : (i : ℕ) < n := by omega
  have hA := framedPointsOn_winCurve_window (v := v) h ⟨i, hi⟩
    (fun u => slotPos_left i P Q rfl u) hγ hγP
  have hB := framedPointsOn_winCurve_window (v := v) h ⟨i + 1, hn⟩
    (fun u => slotPos_right i P Q rfl u) hδ hδQ
  refine subset_antisymm ?_ ?_
  · rintro q ⟨hq, hqc⟩
    rw [loopPoints_eq_Icc (isConfLoop_win h)] at hq
    obtain ⟨a, θ, hθ, hq'⟩ := mem_iUnion.1 hq
    obtain ⟨p, hp, hpq⟩ := hqc
    have hq1 : q.1 = winCurve i v P Q b a θ := by
      obtain ⟨c, e, d, -, -, rfl⟩ := hq'
      rfl
    obtain ⟨hu, hw⟩ := abs_add_le_of_mem_standardBall hp
    obtain ⟨he, m', hm⟩ := cyl_eq_cyl (squashPos_pos (isConfLoop_win h) a θ)
      (zero_lt_one.trans (one_lt_squash (winRadius_pos i _))) (hq1.symm.trans hpq.symm)
    have hπ := Real.pi_pos
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    have hb1 : 0 < winAngle (p 0 + p 1) := winAngle_neg_twenty ▸ by
      unfold winAngle; nlinarith
    have hb2 : winAngle (p 0 + p 1) < Real.pi := winAngle_twenty ▸ by
      unfold winAngle; nlinarith
    have hlo : (-1 : ℤ) < m' := by
      have : (-1 : ℝ) < m' := by nlinarith [hθ.1]
      exact_mod_cast this
    have hhi : m' < 1 := by
      have : (m' : ℝ) < 1 := by nlinarith [hθ.2]
      exact_mod_cast this
    obtain rfl : m' = 0 := by omega
    obtain rfl : θ = winAngle (p 0 + p 1) := by
      rw [Int.cast_zero, zero_mul, sub_eq_zero] at hm
      exact hm
    have hr : winR i v P Q b a (winAngle (p 0 + p 1)) = winRadius i (p 0 - p 1) :=
      squash_injective ((isConfLoop_win h).pos _ _) (winRadius_pos i _) (congrArg Prod.fst he)
    rw [(win_of_mem_Icc h a ⟨hb1.le, hb2.le⟩).1, winTime_winAngle] at hr
    have hslot : (a : ℕ) = i ∨ (a : ℕ) = i + 1 := by
      by_contra hne
      rw [not_or] at hne
      rw [slotPos_other i P Q hne.1 hne.2] at hr
      have hm10 := winRadius_mem i (w := p 0 - p 1) (hw.trans (by norm_num))
      rcases other_radius (i := i) a hne.1 hne.2 with ho | ho <;> linarith [hr]
    have hu' : winAngle (p 0 + p 1) ∈ winAngle '' Icc (-6 : ℝ) 6 :=
      mem_image_of_mem _ ⟨hu1, hu2⟩
    have hqm : q ∈ framedPointsOn (winCurve i v P Q b a) (fun _ => vertical)
        (winAngle '' Icc (-6) 6) := ⟨_, hu', hq'⟩
    obtain ⟨x, hx, hsum, rfl⟩ : ∃ x, x ∈ framedPointsOn δ (fun _ => vertical) univ ∪
        framedPointsOn γ (fun _ => vertical) univ ∧ |x.1 0 + x.1 1| ≤ 6 ∧
        pushPoints (winChart i) x = q := by
      rcases hslot with ha | ha
      · obtain rfl : a = ⟨i, hi⟩ := Fin.ext ha
        rw [hA] at hqm
        obtain ⟨x, hx, rfl⟩ := hqm
        obtain ⟨t, ht, c, e, d, hc, hd, rfl⟩ := hx
        exact ⟨_, Or.inr ⟨t, mem_univ t, c, e, d, hc, hd, rfl⟩,
          by rw [hγu, abs_le]; exact ht, rfl⟩
      · obtain rfl : a = ⟨i + 1, hn⟩ := Fin.ext ha
        rw [hB] at hqm
        obtain ⟨x, hx, rfl⟩ := hqm
        obtain ⟨t, ht, c, e, d, hc, hd, rfl⟩ := hx
        exact ⟨_, Or.inl ⟨t, mem_univ t, c, e, d, hc, hd, rfl⟩,
          by rw [hδu, abs_le]; exact ht, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [mem_preimage, ← winChart_injOn i hu hsum hpq]
    exact hp
  · rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    obtain ⟨hu, -⟩ := abs_add_le_of_mem_standardBall hxb
    refine ⟨?_, x.1, hxb, rfl⟩
    rcases hx with hx | hx <;> obtain ⟨t, -, c, e, d, hc, hd, rfl⟩ := hx
    · rw [hδu, abs_le] at hu
      have hm : pushPoints (winChart i) _ ∈ pushPoints (winChart i) ''
          framedPointsOn δ (fun _ => vertical) (Icc (-6) 6) :=
        mem_image_of_mem _ ⟨t, hu, c, e, d, hc, hd, rfl⟩
      rw [← hB] at hm
      obtain ⟨s, -, hs⟩ := hm
      exact mem_iUnion.2 ⟨⟨i + 1, hn⟩, s, mem_univ s, hs⟩
    · rw [hγu, abs_le] at hu
      have hm : pushPoints (winChart i) _ ∈ pushPoints (winChart i) ''
          framedPointsOn γ (fun _ => vertical) (Icc (-6) 6) :=
        mem_image_of_mem _ ⟨t, hu, c, e, d, hc, hd, rfl⟩
      rw [← hA] at hm
      obtain ⟨s, -, hs⟩ := hm
      exact mem_iUnion.2 ⟨⟨i, hi⟩, s, mem_univ s, hs⟩

/-- Two windows that agree before `-2` and, up to the exchange of slots, from `2` on give loops
with the same framed points outside the cube. -/
theorem loopPoints_win_subset (h : IsWindow P Q b) (h' : IsWindow P' Q' b')
    (e : Equiv.Perm (Fin n)) (he : ∀ a, endPerm i b' (e a) = endPerm i b a)
    (hbefore : ∀ u ≤ (-2 : ℝ), P u = P' u ∧ Q u = Q' u)
    (hafter : ∀ u, (2 : ℝ) ≤ u → ∀ a, slotPos i P Q a u = slotPos i P' Q' (e a) u)
    (hcube : ∀ u ∈ Icc (-2 : ℝ) 2, winArc P u ∈ standardBall ∧ winArc Q u ∈ standardBall) :
    loopPoints (winR i v P Q b) (winZ i v P Q b) \
        Prod.fst ⁻¹' (winChart i '' standardBall) ⊆
      loopPoints (winR i v P' Q' b') (winZ i v P' Q' b') := by
  rintro q ⟨hq, hqc⟩
  rw [loopPoints_eq_Icc (isConfLoop_win h)] at hq
  obtain ⟨a, θ, hθ, hq'⟩ := mem_iUnion.1 hq
  have hπ := Real.pi_pos
  have h20 := winAngle_neg_twenty
  have h20' := winAngle_twenty
  have hm2 : 0 < winAngle (-2) := by unfold winAngle; linarith
  have hp2 : winAngle 2 < Real.pi := by unfold winAngle; linarith
  have move : ∀ (a' : Fin n) (α β : ℝ), α < β → θ ∈ Icc α β →
      EqOn (winCurve i v P Q b a) (winCurve i v P' Q' b' a') (Icc α β) →
      q ∈ loopPoints (winR i v P' Q' b') (winZ i v P' Q' b') := by
    intro a' α β hαβ hmem heq
    have hm : q ∈ framedPointsOn (winCurve i v P Q b a) (fun _ => vertical) (Icc α β) :=
      ⟨θ, hmem, hq'⟩
    rw [framedPointsOn_congr_Icc (differentiable_winCurve h a) (differentiable_winCurve h' a')
      hαβ heq] at hm
    obtain ⟨s, -, hs⟩ := hm
    exact mem_iUnion.2 ⟨a', s, mem_univ s, hs⟩
  rcases le_total θ (winAngle (-2)) with hl | hl
  · refine move a 0 (winAngle (-2)) hm2 ⟨hθ.1, hl⟩ fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) Real.pi := ⟨hs.1, hs.2.trans (by unfold winAngle; linarith)⟩
    have hu : winTime s ≤ -2 := by
      have := winTime_le_winTime hs.2
      rwa [winTime_winAngle] at this
    rw [winCurve_of_mem h a hs', winCurve_of_mem h' a hs']
    simp only [slotPos, (hbefore _ hu).1, (hbefore _ hu).2]
  rcases le_total (winAngle 2) θ with hr | hr
  · refine move (e a) (winAngle 2) (2 * Real.pi) (by linarith) ⟨hr, hθ.2⟩ fun s hs => ?_
    rcases le_total s Real.pi with hsπ | hsπ
    · have hs' : s ∈ Icc (0 : ℝ) Real.pi :=
        ⟨le_trans (by unfold winAngle; linarith) hs.1, hsπ⟩
      have hu : 2 ≤ winTime s := by
        have := winTime_le_winTime hs.1
        rwa [winTime_winAngle] at this
      rw [winCurve_of_mem h a hs', winCurve_of_mem h' (e a) hs', hafter _ hu]
    · simp only [winCurve, squashPos, (win_of_mem_Icc' h a ⟨hsπ, hs.2⟩).1,
        (win_of_mem_Icc' h a ⟨hsπ, hs.2⟩).2, (win_of_mem_Icc' h' (e a) ⟨hsπ, hs.2⟩).1,
        (win_of_mem_Icc' h' (e a) ⟨hsπ, hs.2⟩).2, he]
  have hu : winTime θ ∈ Icc (-2 : ℝ) 2 := by
    constructor
    · have := winTime_le_winTime hl
      rwa [winTime_winAngle] at this
    · have := winTime_le_winTime hr
      rwa [winTime_winAngle] at this
  have hθ' : θ ∈ Icc (0 : ℝ) Real.pi := ⟨hθ.1, by linarith⟩
  have inCube : ∀ S, slotPos i P Q a (winTime θ) =
      (winRadius i (S (winTime θ)).1, (S (winTime θ)).2) →
      winArc S (winTime θ) ∈ standardBall → False := fun S hS hball => by
    refine hqc ⟨winArc S (winTime θ), hball, ?_⟩
    obtain ⟨c, d, g, -, -, rfl⟩ := hq'
    show _ = winCurve i v P Q b a θ
    rw [winChart_winArc, winAngle_winTime, winCurve_of_mem h a hθ', hS]
  by_cases h₀ : (a : ℕ) = i
  · exact (inCube P (slotPos_left i P Q h₀ _) (hcube _ hu).1).elim
  by_cases h₁ : (a : ℕ) = i + 1
  · exact (inCube Q (slotPos_right i P Q h₁ _) (hcube _ hu).2).elim
  refine move a 0 Real.pi hπ hθ' fun s hs => ?_
  rw [winCurve_of_mem h a hs, winCurve_of_mem h' a hs, slotPos_other i P Q h₀ h₁,
    slotPos_other i P' Q' h₀ h₁]

/-- Two such windows, with both pairs of paths in the cube, give loops that agree off the cube. -/
theorem agreeOff_win (h : IsWindow P Q b) (h' : IsWindow P' Q' b')
    {m m' : ℕ} {f : Fin m → Fin n} {f' : Fin m' → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm v * endPerm i b).SameCycle (f c) k)
    (hf' : ∀ k : Fin n, ∃! c : Fin m', (strandPerm v * endPerm i b').SameCycle (f' c) k)
    (e : Equiv.Perm (Fin n)) (he : ∀ a, endPerm i b' (e a) = endPerm i b a)
    (hbefore : ∀ u ≤ (-2 : ℝ), P u = P' u ∧ Q u = Q' u)
    (hafter : ∀ u, (2 : ℝ) ≤ u → ∀ a, slotPos i P Q a u = slotPos i P' Q' (e a) u)
    (hcube : ∀ u ∈ Icc (-2 : ℝ) 2, winArc P u ∈ standardBall ∧ winArc Q u ∈ standardBall)
    (hcube' : ∀ u ∈ Icc (-2 : ℝ) 2, winArc P' u ∈ standardBall ∧ winArc Q' u ∈ standardBall) :
    AgreeOff (winChart i)
      (curves (strandPerm v * endPerm i b) (winR i v P Q b) (winZ i v P Q b) f)
      (curves (strandPerm v * endPerm i b') (winR i v P' Q' b') (winZ i v P' Q' b') f') := by
  unfold AgreeOff
  rw [points_curves (isConfLoop_win h) hf, points_curves (isConfLoop_win h') hf']
  refine subset_antisymm
    (fun q hq => ⟨loopPoints_win_subset h h' e he hbefore hafter hcube hq, hq.2⟩)
    (fun q hq => ⟨loopPoints_win_subset h' h e⁻¹ (fun a => ?_)
      (fun u hu => ⟨(hbefore u hu).1.symm, (hbefore u hu).2.symm⟩) (fun u hu a => ?_) hcube' hq,
      hq.2⟩)
  · rw [← he]
    simp
  · rw [hafter u hu]
    simp

/-- The arcs of the two paths of a crossing or a smoothing lie in the cube near the centre. -/
theorem winArc_mem_standardBall {P : ℝ → ℝ × ℝ} {u : ℝ} (hu : u ∈ Icc (-2 : ℝ) 2)
    (hw : |(P u).1| ≤ 4) (hz : |(P u).2| ≤ 3) : winArc P u ∈ standardBall := by
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  intro k
  fin_cases k <;> simp [winArc] <;> first
    | exact hz
    | (rw [abs_le]; constructor <;> linarith [hu.1, hu.2])

/-- The paths of a crossing lie in the cube near the centre. -/
theorem cross_mem_standardBall (b : Bool) :
    ∀ u ∈ Icc (-2 : ℝ) 2, winArc (crossP b) u ∈ standardBall ∧
      winArc (crossQ b) u ∈ standardBall := by
  intro u hu
  have h2 : |u| ≤ 2 := abs_le.2 hu
  have hh : |crossSign b * hill u| ≤ 3 := by
    have := hill_le_one u
    have h0 := hill_nonneg u
    cases b <;> simp [crossSign, abs_of_nonneg h0] <;> linarith
  have hh' : |crossSign b| * |hill u| ≤ 3 := by rwa [← abs_mul]
  exact ⟨winArc_mem_standardBall hu
      (by simp [crossP, hold_of_abs_le (h2.trans (by norm_num))]; linarith) (by simpa [crossP]),
    winArc_mem_standardBall hu
      (by simp [crossQ, hold_of_abs_le (h2.trans (by norm_num))]; linarith) (by simpa [crossQ])⟩

/-- The paths of a smoothing lie in the cube near the centre. -/
theorem smooth_mem_standardBall :
    ∀ u ∈ Icc (-2 : ℝ) 2, winArc smoothP u ∈ standardBall ∧ winArc smoothQ u ∈ standardBall := by
  intro u hu
  have h2 : |u| ≤ 2 := abs_le.2 hu
  have hs : |hold (smoothAbs u)| ≤ 4 := by
    have h0 := smoothAbs_pos u
    have h3 := smoothAbs_le u
    rw [hold_of_abs_le (by rw [abs_of_pos h0]; linarith), abs_of_pos h0]
    linarith
  exact ⟨winArc_mem_standardBall hu (by simpa [smoothP]) (by simp [smoothP]),
    winArc_mem_standardBall hu (by simpa [smoothQ]) (by simp [smoothQ])⟩

/-- Away from the centre the paths of a crossing are flat. -/
theorem cross_flat (b : Bool) {u : ℝ} (hu : 1 ≤ |u|) :
    crossP b u = (-hold u, 0) ∧ crossQ b u = (hold u, 0) := by
  simp [crossP, crossQ, hill_of_one_le hu]

variable (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)

/-- **The crossing triple of closed braids.** The closures of `σᵢ β`, `σᵢ⁻¹ β` and `β` show the
two crossings and the smoothing in a coordinate cube, and agree outside. -/
theorem exists_crossing_triple (i : Fin (n - 1)) (β : BraidGroup n) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Tp Tm Tz : {L // IsSurfaceTangle F ∅ ∅ L}), IsChartIn (thickening F) φ ∧
      ShowsPicture φ positiveCrossing Tp ∧ ShowsPicture φ negativeCrossing Tm ∧
      ShowsPicture φ orientedSmoothing Tz ∧ AgreeOff φ Tp Tm ∧ AgreeOff φ Tp Tz ∧
      Quot.mk _ Tp = braidClass hF (BraidGroup.σ i * β) ∧
      Quot.mk _ Tm = braidClass hF ((BraidGroup.σ i)⁻¹ * β) ∧
      Quot.mk _ Tz = braidClass hF β := by
  obtain ⟨v, rfl⟩ := exists_word β
  have hc := fun b => isConfLoop_win (v := v) (i := i) (isWindow_cross b)
  have hs := isConfLoop_win (v := v) (i := i) isWindow_smooth
  have hu1 : ∀ u : ℝ, u ≤ -2 → 1 ≤ |u| := fun u hu => by rw [abs_of_neg] <;> linarith
  have hu2 : ∀ u : ℝ, 2 ≤ u → 1 ≤ |u| := fun u hu => by rw [abs_of_pos] <;> linarith
  have harc : ∀ t, ∀ k : Fin 3, k = 0 ∨ k = 1 →
      Knot.mirrorMap (Knot.overArc t) k = Knot.overArc t k ∧
      Knot.mirrorMap (Knot.underArc t) k = Knot.underArc t k := by
    intro t k hk
    rcases hk with rfl | rfl <;> simp [Knot.mirrorMap_apply]
  have dOver : Differentiable ℝ Knot.overArc :=
    (contDiff_euclidean.2 fun k => by
      fin_cases k <;> simp [Knot.overArc] <;>
        first | exact contDiff_hill | fun_prop : ContDiff ℝ ∞ Knot.overArc).differentiable (by simp)
  have dUnder : Differentiable ℝ Knot.underArc :=
    (contDiff_euclidean.2 fun k => by
      fin_cases k <;> simp [Knot.underArc] <;>
        first | exact contDiff_hill.neg | fun_prop :
      ContDiff ℝ ∞ Knot.underArc).differentiable (by simp)
  have dMirror : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, Differentiable ℝ γ →
      Differentiable ℝ fun t => Knot.mirrorMap (γ t) := fun hγ =>
    Knot.mirrorMap.differentiable.comp hγ
  have dArc : ∀ σ : ℝ, Differentiable ℝ (smoothingArc σ) := fun σ =>
    (contDiff_euclidean.2 fun k => by
      fin_cases k <;> simp [smoothingArc] <;>
        first
          | exact ((contDiff_id.sub (contDiff_const.mul contDiff_smoothAbs)).div_const _)
          | exact ((contDiff_id.add (contDiff_const.mul contDiff_smoothAbs)).div_const _)
          | exact contDiff_const :
      ContDiff ℝ ∞ (smoothingArc σ)).differentiable (by simp)
  have hold7 : ∀ u ∈ Ioo (-7 : ℝ) 7, hold u = u := fun u hu =>
    hold_of_abs_le (abs_le.2 ⟨hu.1.le, hu.2.le⟩)
  have hold7' : ∀ u ∈ Ioo (-7 : ℝ) 7, hold (smoothAbs u) = smoothAbs u := fun u hu => by
    rcases le_or_gt |u| 6 with h6 | h6
    · refine hold_of_abs_le ?_
      rw [abs_of_pos (smoothAbs_pos u)]
      linarith [smoothAbs_le u]
    · have h7 : |u| ≤ 7 := abs_le.2 ⟨hu.1.le, hu.2.le⟩
      refine hold_of_abs_le ?_
      rw [smoothAbs_eq_abs_of_le (by linarith), abs_abs]
      exact h7
  refine ⟨winChart i, ⟨_, isSurfaceTangle_curves hF (hc true) (existsUnique_sameCycle_cycleMin _)⟩,
    ⟨_, isSurfaceTangle_curves hF (hc false) (existsUnique_sameCycle_cycleMin _)⟩,
    ⟨_, isSurfaceTangle_curves hF hs (existsUnique_sameCycle_cycleMin _)⟩,
    isChartIn_winChart hF i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact showsPicture_win (isWindow_cross true) (existsUnique_sameCycle_cycleMin _) dUnder dOver
      (fun u hu => by ext k; fin_cases k <;>
        simp [Knot.underArc, winArc, crossP, crossSign, hold7 u hu])
      (fun u hu => by ext k; fin_cases k <;>
        simp [Knot.overArc, winArc, crossQ, crossSign, hold7 u hu])
      (fun u => by simp [Knot.underArc]) (fun u => by simp [Knot.overArc])
  · exact showsPicture_win (isWindow_cross false) (existsUnique_sameCycle_cycleMin _)
      (dMirror dUnder) (dMirror dOver)
      (fun u hu => by ext k; fin_cases k <;>
        simp [Knot.mirrorMap_apply, Knot.underArc, winArc, crossP, crossSign, hold7 u hu])
      (fun u hu => by ext k; fin_cases k <;>
        simp [Knot.mirrorMap_apply, Knot.overArc, winArc, crossQ, crossSign, hold7 u hu])
      (fun u => by rw [(harc u 0 (.inl rfl)).2, (harc u 1 (.inr rfl)).2]; simp [Knot.underArc])
      (fun u => by rw [(harc u 0 (.inl rfl)).1, (harc u 1 (.inr rfl)).1]; simp [Knot.overArc])
  · exact showsPicture_win isWindow_smooth (existsUnique_sameCycle_cycleMin _) (dArc (-1)) (dArc 1)
      (fun u hu => by ext k; fin_cases k <;>
        simp [smoothingArc, winArc, smoothP, hold7' u hu]; all_goals ring)
      (fun u hu => by ext k; fin_cases k <;>
        simp [smoothingArc, winArc, smoothQ, hold7' u hu]; all_goals ring)
      (fun u => by simp [smoothingArc]; ring) (fun u => by simp [smoothingArc]; ring)
  · exact agreeOff_win (isWindow_cross true) (isWindow_cross false)
      (existsUnique_sameCycle_cycleMin _)
      (existsUnique_sameCycle_cycleMin _) 1 (fun _ => rfl)
      (fun u hu => by simp [cross_flat _ (hu1 u hu)])
      (fun u hu a => by simp [slotPos, cross_flat _ (hu2 u hu)])
      (cross_mem_standardBall true) (cross_mem_standardBall false)
  · refine agreeOff_win (isWindow_cross true) isWindow_smooth (existsUnique_sameCycle_cycleMin _)
      (existsUnique_sameCycle_cycleMin _) (BraidGroup.adjSwap n i)
      (fun _ => rfl) (fun u hu => ?_) (fun u hu a => ?_) (cross_mem_standardBall true)
      smooth_mem_standardBall
    · rw [(cross_flat true (hu1 u hu)).1, (cross_flat true (hu1 u hu)).2, smoothP, smoothQ,
        smoothAbs_eq_abs (by nlinarith), abs_of_neg (by linarith), hold_neg, neg_neg]
      exact ⟨rfl, rfl⟩
    · have hA : smoothP u = (hold u, 0) ∧ smoothQ u = (-hold u, 0) := by
        rw [smoothP, smoothQ, smoothAbs_eq_abs (by nlinarith), abs_of_pos (by linarith)]
        exact ⟨rfl, rfl⟩
      by_cases h₀ : (a : ℕ) = i
      · rw [slotPos_left i _ _ h₀, slotPos_right i _ _ (adjSwap_val_left i h₀),
          (cross_flat true (hu2 u hu)).1, hA.2]
      by_cases h₁ : (a : ℕ) = i + 1
      · rw [slotPos_right i _ _ h₁, slotPos_left i _ _ (adjSwap_val_right i h₁),
          (cross_flat true (hu2 u hu)).2, hA.1]
      have hfix : BraidGroup.adjSwap n i a = a := Fin.ext (adjSwap_val_other i h₀ h₁)
      rw [hfix, slotPos_other i _ _ h₀ h₁, slotPos_other i _ _ h₀ h₁]
  · exact (loopClass_cross hF true).trans (congrArg _ (map_mul (BraidGroup.mk n)
      (FreeGroup.mk [(i, true)]) (FreeGroup.mk v)))
  · exact (loopClass_cross hF false).trans (congrArg _ (map_mul (BraidGroup.mk n)
      (FreeGroup.mk [(i, false)]) (FreeGroup.mk v)))
  · exact loopClass_smooth hF

end AnnulusLoop

end Homfly
