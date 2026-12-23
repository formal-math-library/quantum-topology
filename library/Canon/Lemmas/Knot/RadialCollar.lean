/-
The radial collar of a round chart circle in a surface of Euclidean three-space.
-/
import Canon.Lemmas.Knot.LevelPlane
import Canon.Lemmas.Knot.SpanningLevelCurve
import Canon.Lemmas.Knot.SpanCompressionJordan
import Canon.Lemmas.Manifold.StripCollar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The radial collar of a chart circle

Let `φ` be a chart of `ℝ³` whose target contains the closed ball of radius two, and let `F` be a
subset of `ℝ³`, with a structure of smooth surface with boundary for which the inclusion is a
smooth domain, which in the chart is the part `|z| ≥ 1` of the plane `y₀ = 0`: the complement of
the open unit disc of that plane.  The unit circle of the plane then has a collar in `F` which is
radial in the chart: the point at height `s` over the point `z` of the circle is the point of the
plane with coordinate `z / (1 - arctan s / π)`.

With this collar, an identification of `F` with the standard disc of the plane
(`BordismB.IsStandardDisc`, whose collar is `(s, z) ↦ (1 - arctan s / π) z`) is, near the
boundary circle and in the chart, the inversion `w ↦ w / |w|²` in the unit circle.

## Main results

* `Knot.collarHeight`: the height `σ ∈ [0, 1)` as a function of `q = 1 - 1 / |z| ∈ [0, 1/2)`.
* `Knot.exists_radial_collar`: the radial collar.
-/

open scoped Manifold ContDiff Topology
open Set Real

namespace Knot

/-- The height in the strip `[0, 1)` of the point at distance `1 / (1 - q)` from the centre of
the chart, `0 ≤ q < 1/2`: the number `σ` with `arctan (σ / (1 - σ)) = π q`. -/
noncomputable def collarHeight (q : ℝ) : ℝ :=
  Real.sin (π * q) / (Real.cos (π * q) + Real.sin (π * q))

/-- The height that belongs to `q = arctan (σ / (1 - σ)) / π` is `σ`. -/
theorem collarHeight_arctan {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) :
    collarHeight (Real.arctan (σ / (1 - σ)) / π) = σ := by
  have h1' : 0 < 1 - σ := by linarith
  unfold collarHeight
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arctan, Real.cos_arctan]
  have hs : 0 < √(1 + (σ / (1 - σ)) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [← add_div, div_div_div_cancel_right₀ hs.ne']
  field_simp
  ring

/-- The denominator of `Knot.collarHeight` is positive for `-1/4 < q < 3/4`. -/
theorem cos_add_sin_pos {q : ℝ} (h0 : -(1 / 4) < q) (h1 : q < 3 / 4) :
    0 < Real.cos (π * q) + Real.sin (π * q) := by
  have hpi := Real.pi_pos
  have h : Real.cos (π * q) + Real.sin (π * q) = √2 * Real.sin (π * q + π / 4) := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (-(1 / 2 : ℝ) * (Real.cos (π * q) + Real.sin (π * q))) * h2
  rw [h]
  have hpos : 0 < Real.sin (π * q + π / 4) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith
  positivity

/-- The height lies in `[0, 1)` for `0 ≤ q < 1/2`. -/
theorem collarHeight_mem {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1 / 2) :
    0 ≤ collarHeight q ∧ collarHeight q < 1 := by
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sin (π * q) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith)
  have hc : 0 < Real.cos (π * q) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  unfold collarHeight
  refine ⟨div_nonneg hs (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- The number `q` is recovered from the height: `arctan (σ / (1 - σ)) / π = q` for
`σ = collarHeight q`, `0 ≤ q < 1/2`. -/
theorem arctan_collarHeight {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1 / 2) :
    Real.arctan (collarHeight q / (1 - collarHeight q)) / π = q := by
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sin (π * q) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith)
  have hc : 0 < Real.cos (π * q) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have h : collarHeight q / (1 - collarHeight q) = Real.tan (π * q) := by
    unfold collarHeight
    rw [Real.tan_eq_sin_div_cos]
    have hcs : Real.cos (π * q) + Real.sin (π * q) ≠ 0 := by linarith
    have h1s : 1 - Real.sin (π * q) / (Real.cos (π * q) + Real.sin (π * q)) =
        Real.cos (π * q) / (Real.cos (π * q) + Real.sin (π * q)) := by
      field_simp
      ring
    rw [h1s, div_div_div_cancel_right₀ hcs]
  rw [h, Real.arctan_tan (by nlinarith) (by nlinarith), mul_div_cancel_left₀ _ hpi.ne']

/-- The height is a smooth function of `q` on `-1/4 < q < 3/4`. -/
theorem contDiffAt_collarHeight {q : ℝ} (h0 : -(1 / 4) < q) (h1 : q < 3 / 4) :
    ContDiffAt ℝ ∞ collarHeight q := by
  have hm : ContDiffAt ℝ ∞ (fun q : ℝ => π * q) q := contDiffAt_const.mul contDiffAt_id
  exact (Real.contDiff_sin.contDiffAt.comp q hm).div
    ((Real.contDiff_cos.contDiffAt.comp q hm).add (Real.contDiff_sin.contDiffAt.comp q hm))
    (cos_add_sin_pos h0 h1).ne'

/-- The norm of a point of the plane `x = 0` is the modulus of its complex coordinate. -/
theorem norm_levelPoint_zero (z : ℂ) : ‖levelPoint 0 z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]
  simp [levelPoint]

section Collar

open Manifold

variable {F : Set (EuclideanSpace ℝ (Fin 3))} [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **The radial collar of a chart circle.**  Let `F` be a subset of `ℝ³` with a structure of
smooth surface with boundary for which the inclusion is a smooth domain, and let `φ` be a chart
of `ℝ³`, with target containing the closed ball of radius two, in which `F` is the part `|z| ≥ 1`
of the plane `y₀ = 0` inside the ball of radius two.  Then the unit circle of that plane has a
collar in `F` which is radial in the chart: an injective local diffeomorphism `c` of
`[0, ∞) × S¹` into `F` with `c (s, z) = φ⁻¹ (0, z / (1 - arctan s / π))`. -/
theorem exists_radial_collar
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hF1 : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ < 2 → φ.symm (levelPoint 0 z) ∈ F)
    (hF2 : ∀ x ∈ F, x ∈ φ.source → ‖φ x‖ < 2 → (φ x) 0 = 0 ∧ 1 ≤ ‖planeCoord (φ x)‖) :
    ∃ c : EuclideanHalfSpace 1 × Circle → F,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
      ∀ p, (c p : EuclideanSpace ℝ (Fin 3)) =
        φ.symm (levelPoint 0
          (((1 - Real.arctan (halfLineCoord p.1) / π)⁻¹ : ℝ) * (p.2 : ℂ))) := by
  classical
  have hpi := Real.pi_pos
  -- some room around the ball of radius two
  obtain ⟨δ, hδ0, hδ1, hballδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 + δ) ⊆ φ.target := by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
      2).exists_cthickening_subset_open φ.open_target hball
    rw [cthickening_closedBall hδ.le (by norm_num)] at hsub
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun y hy => hsub ?_⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    linarith [min_le_left δ 1]
  -- smoothness of the chart
  have hφs : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  have hφc : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have hpcc : Continuous fun y : EuclideanSpace ℝ (Fin 3) => ‖planeCoord y‖ :=
    continuous_norm.comp contDiff_planeCoord.continuous
  -- the radius as a function of the height in the strip
  set r : ℝ → ℝ := fun σ => (1 - Real.arctan (σ / (1 - σ)) / π)⁻¹ with hr
  have hr0 : ∀ σ, 0 ≤ σ → σ < 1 → 1 ≤ r σ ∧ r σ < 2 ∧
      1 - (r σ)⁻¹ = Real.arctan (σ / (1 - σ)) / π := by
    intro σ h0 h1
    have h1' : 0 < 1 - σ := by linarith
    have ha0 : 0 ≤ Real.arctan (σ / (1 - σ)) := Real.arctan_nonneg.2 (div_nonneg h0 h1'.le)
    have ha1 : Real.arctan (σ / (1 - σ)) < π / 2 := Real.arctan_lt_pi_div_two _
    have h2 : 0 ≤ Real.arctan (σ / (1 - σ)) / π := div_nonneg ha0 hpi.le
    have h3 : Real.arctan (σ / (1 - σ)) / π < 1 / 2 := by
      rw [div_lt_iff₀ hpi]
      linarith
    have h4 : 0 < 1 - Real.arctan (σ / (1 - σ)) / π := by linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [hr]
      rw [one_le_inv₀ h4]
      linarith
    · simp only [hr]
      rw [inv_lt_comm₀ h4 (by norm_num)]
      linarith
    · simp only [hr]
      rw [inv_inv]
      ring
  -- the strip coordinates
  set β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    φ.symm (levelPoint 0 ((r p.1 : ℂ) * Complex.exp (p.2 * Complex.I))) with hβ
  have hnorm : ∀ (ρ t : ℝ), 0 ≤ ρ → ‖(ρ : ℂ) * Complex.exp (t * Complex.I)‖ = ρ := by
    intro ρ t hρ
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ]
  -- the open sets
  set P : ℝ → ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun a b c =>
    {y | ‖y‖ < a ∧ b < ‖planeCoord y‖ ∧ ‖planeCoord y‖ < c} with hP
  set Q : ℝ → ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun a b c =>
    {y | ‖y‖ ≤ a ∧ b ≤ ‖planeCoord y‖ ∧ ‖planeCoord y‖ ≤ c} with hQ
  have hPo : ∀ a b c, IsOpen (P a b c) := fun a b c =>
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const hpcc).inter (isOpen_lt hpcc continuous_const))
  have hQc : ∀ a b c, a ≤ 2 + δ → IsCompact (Q a b c) := by
    intro a b c ha
    have hcl : IsClosed (Q a b c) :=
      (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const hpcc).inter (isClosed_le hpcc continuous_const))
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 + δ)).of_isClosed_subset hcl
      fun y hy => mem_closedBall_zero_iff.2 (hy.1.trans ha)
  have hQt : ∀ a b c, a ≤ 2 + δ → Q a b c ⊆ φ.target := fun a b c ha y hy =>
    hballδ (mem_closedBall_zero_iff.2 (hy.1.trans ha))
  have hQimg : ∀ a b c, a ≤ 2 + δ → IsClosed (φ.symm '' Q a b c) := fun a b c ha =>
    ((hQc a b c ha).image_of_continuousOn (φ.continuousOn_symm.mono (hQt a b c ha))).isClosed
  have hPQ : ∀ a b c, φ.source ∩ φ ⁻¹' P a b c ⊆ φ.symm '' Q a b c := by
    rintro a b c x ⟨hx, h1, h2, h3⟩
    exact ⟨φ x, ⟨h1.le, h2.le, h3.le⟩, φ.left_inv hx⟩
  have hQP : ∀ a b c a' b' c', a ≤ 2 + δ → a < a' → b' < b → c < c' →
      φ.symm '' Q a b c ⊆ φ.source ∩ φ ⁻¹' P a' b' c' := by
    rintro a b c a' b' c' ha h1 h2 h3 _ ⟨y, hy, rfl⟩
    have hyt := hQt a b c ha hy
    refine ⟨φ.map_target hyt, ?_⟩
    show φ (φ.symm y) ∈ P a' b' c'
    rw [φ.right_inv hyt]
    exact ⟨lt_of_le_of_lt hy.1 h1, lt_of_lt_of_le h2 hy.2.1, lt_of_le_of_lt hy.2.2 h3⟩
  have hOpen : ∀ a b c, IsOpen (φ.source ∩ φ ⁻¹' P a b c) := fun a b c =>
    φ.continuousOn.isOpen_inter_preimage φ.open_source (hPo a b c)
  -- the strip neighbourhood, and the local formula of the height
  set U : Set (EuclideanSpace ℝ (Fin 3)) := φ.source ∩ φ ⁻¹' P 2 (7 / 8) 2 with hU
  set O : Set (EuclideanSpace ℝ (Fin 3)) := φ.source ∩ φ ⁻¹' P (2 + δ) (5 / 6) 4 with hO
  have hfsm : ∀ x ∈ O, ContDiffAt ℝ ∞
      (fun x => collarHeight (1 - ‖planeCoord (φ x)‖⁻¹)) x := by
    rintro x ⟨hx, h1, h2, h3⟩
    have h4 : ContDiffAt ℝ ∞ φ x := hφc.contDiffAt (φ.open_source.mem_nhds hx)
    have h5 : ContDiffAt ℝ ∞ (fun x => planeCoord (φ x)) x :=
      contDiff_planeCoord.contDiffAt.comp x h4
    have h2' : (5 / 6 : ℝ) < ‖planeCoord (φ x)‖ := h2
    have h3' : ‖planeCoord (φ x)‖ < 4 := h3
    have h6 : planeCoord (φ x) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h2'
      norm_num at h2'
    have hpos : 0 < ‖planeCoord (φ x)‖ := by linarith
    have h7 : ContDiffAt ℝ ∞ (fun x => 1 - ‖planeCoord (φ x)‖⁻¹) x :=
      contDiffAt_const.sub ((h5.norm ℝ h6).inv hpos.ne')
    have h8 : ‖planeCoord (φ x)‖⁻¹ < 6 / 5 := by
      rw [inv_lt_comm₀ hpos (by norm_num)]
      linarith
    have h9 : 1 / 4 < ‖planeCoord (φ x)‖⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hpos]
      linarith
    exact (contDiffAt_collarHeight (q := 1 - ‖planeCoord (φ x)‖⁻¹) (by linarith)
      (by linarith)).comp x h7
  -- the cutoff
  have hAcl : IsClosed (φ.symm '' Q 2 (7 / 8) 2) := hQimg _ _ _ (by linarith)
  have hBcl : IsClosed (φ.symm '' Q (2 + δ / 2) (6 / 7) 3) := hQimg _ _ _ (by linarith)
  have hO1 : IsOpen (φ.source ∩ φ ⁻¹' P (2 + δ / 2) (6 / 7) 3) := hOpen _ _ _
  have hAO1 : φ.symm '' Q 2 (7 / 8) 2 ⊆ φ.source ∩ φ ⁻¹' P (2 + δ / 2) (6 / 7) 3 :=
    hQP _ _ _ _ _ _ (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hO1B : φ.source ∩ φ ⁻¹' P (2 + δ / 2) (6 / 7) 3 ⊆ φ.symm '' Q (2 + δ / 2) (6 / 7) 3 :=
    hPQ _ _ _
  have hBO : φ.symm '' Q (2 + δ / 2) (6 / 7) 3 ⊆ O :=
    hQP _ _ _ _ _ _ (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hUA : U ⊆ φ.symm '' Q 2 (7 / 8) 2 := hPQ _ _ _
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ⊤) hO1.isClosed_compl hAcl
    (disjoint_left.2 fun x hx hxA => hx (hAO1 hxA))
  have hχs : ContDiff ℝ ∞ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    contMDiff_iff_contDiff.1 χ.contMDiff
  set h : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    χ x * collarHeight (1 - ‖planeCoord (φ x)‖⁻¹) with hh
  have hhs : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact hχs.contDiffAt.mul (hfsm x hx)
    · have hxB : x ∈ (φ.symm '' Q (2 + δ / 2) (6 / 7) 3)ᶜ := fun hxB => hx (hBO hxB)
      have hev : h =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hBcl.isOpen_compl.mem_nhds hxB] with y hy
        have hy0 : χ y = 0 := hχ0 fun hyO => hy (hO1B hyO)
        simp [hh, hy0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hhU : ∀ x ∈ U, h x = collarHeight (1 - ‖planeCoord (φ x)‖⁻¹) := by
    intro x hx
    have h1 : χ x = 1 := hχ1 (hUA hx)
    simp [hh, h1]
  -- the strip lies in `F ∩ U`
  have hβmem : ∀ σ t : ℝ, 0 ≤ σ → σ < 1 →
      levelPoint 0 ((r σ : ℂ) * Complex.exp (t * Complex.I)) ∈ φ.target ∧
      β (σ, t) ∈ F ∩ U ∧ φ (β (σ, t)) = levelPoint 0 ((r σ : ℂ) * Complex.exp (t * Complex.I))
      := by
    intro σ t h0 h1
    obtain ⟨hr1, hr2, -⟩ := hr0 σ h0 h1
    have hn : ‖(r σ : ℂ) * Complex.exp (t * Complex.I)‖ = r σ := hnorm (r σ) t (by linarith)
    have ht : levelPoint 0 ((r σ : ℂ) * Complex.exp (t * Complex.I)) ∈ φ.target := by
      apply hball
      rw [mem_closedBall_zero_iff, norm_levelPoint_zero, hn]
      linarith
    have hφβ : φ (β (σ, t)) = levelPoint 0 ((r σ : ℂ) * Complex.exp (t * Complex.I)) :=
      φ.right_inv ht
    refine ⟨ht, ⟨hF1 _ (by rw [hn]; exact hr1) (by rw [hn]; exact hr2), φ.map_target ht, ?_⟩,
      hφβ⟩
    show φ (β (σ, t)) ∈ P 2 (7 / 8) 2
    rw [hφβ]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_levelPoint_zero, hn]
      exact hr2
    · rw [planeCoord_levelPoint, hn]
      linarith
    · rw [planeCoord_levelPoint, hn]
      exact hr2
  have hmem : ∀ σ t, 0 ≤ σ → σ < 1 → β (σ, t) ∈ F ∩ U ∧ h (β (σ, t)) = σ := by
    intro σ t h0 h1
    obtain ⟨-, hFU, hφβ⟩ := hβmem σ t h0 h1
    obtain ⟨hr1, -, hr3⟩ := hr0 σ h0 h1
    refine ⟨hFU, ?_⟩
    rw [hhU _ hFU.2, hφβ, planeCoord_levelPoint, hnorm (r σ) t (by linarith), hr3,
      collarHeight_arctan h0 h1]
  -- smoothness of the strip
  have hβs : ContDiffOn ℝ ∞ β (Ico 0 1 ×ˢ univ) := by
    have hinner : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
        levelPoint 0 ((r p.1 : ℂ) * Complex.exp (p.2 * Complex.I))) (Ico 0 1 ×ˢ univ) := by
      intro p hp
      have hp1 : 1 - p.1 ≠ 0 := by
        have := hp.1.2
        linarith
      have hrs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => r p.1) p := by
        have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1 / (1 - p.1)) p :=
          contDiffAt_fst.div (contDiffAt_const.sub contDiffAt_fst) hp1
        have h2 : ContDiffAt ℝ ∞
            (fun p : ℝ × ℝ => 1 - Real.arctan (p.1 / (1 - p.1)) / π) p :=
          contDiffAt_const.sub ((Real.contDiff_arctan.contDiffAt.comp p h1).div_const π)
        have h3 : 1 - Real.arctan (p.1 / (1 - p.1)) / π ≠ 0 := by
          obtain ⟨h4, -, h5⟩ := hr0 p.1 hp.1.1 hp.1.2
          have h6 : (r p.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4
          have h7 : 0 < (r p.1)⁻¹ := inv_pos.2 (by linarith)
          linarith
        exact h2.inv h3
      have hrc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (r p.1 : ℂ)) p :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp p hrs
      have hexp : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Complex.exp (p.2 * Complex.I)) p := by
        have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ) * Complex.I) p :=
          (Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_snd).mul contDiffAt_const
        exact (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp p h2
      exact ((contDiff_levelPoint 0).contDiffAt.comp p (hrc.mul hexp)).contDiffWithinAt
    exact hφs.comp hinner fun p hp => (hβmem p.1 p.2 hp.1.1 hp.1.2).1
  have hper : ∀ s t, β (s, t + 2 * π) = β (s, t) := by
    intro s t
    simp only [hβ]
    congr 3
    rw [Complex.ofReal_add, add_mul]
    have : ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hinj : ∀ s t t', 0 ≤ s → s < 1 → β (s, t) = β (s, t') →
      ∃ k : ℤ, t - t' = k * (2 * π) := by
    intro s t t' h0 h1 heq
    obtain ⟨ht, -, -⟩ := hβmem s t h0 h1
    obtain ⟨ht', -, -⟩ := hβmem s t' h0 h1
    have h2 := levelPoint_injective 0 (φ.symm.injOn ht ht' heq)
    have hrne : (r s : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      linarith [(hr0 s h0 h1).1]
    have h3 : Complex.exp (t * Complex.I) = Complex.exp (t' * Complex.I) :=
      mul_left_cancel₀ hrne h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨k, ?_⟩
    have h4 : ((t : ℂ) - t') * Complex.I = (k * (2 * π) : ℝ) * Complex.I := by
      push_cast
      linear_combination hk
    have h5 := mul_right_cancel₀ Complex.I_ne_zero h4
    exact_mod_cast h5
  have hloc : ∀ x ∈ F ∩ U, 0 ≤ h x ∧ h x < 1 ∧
      ∃ W ∈ 𝓝 x, ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ θ W ∧
        ∀ y ∈ F ∩ W, β (h y, θ y) = y := by
    rintro x ⟨hxF, hxU⟩
    have hq : ∀ y ∈ F ∩ U, (φ y) 0 = 0 ∧ 0 < ‖planeCoord (φ y)‖ ∧
        0 ≤ 1 - ‖planeCoord (φ y)‖⁻¹ ∧ 1 - ‖planeCoord (φ y)‖⁻¹ < 1 / 2 := by
      rintro y ⟨hyF, hyU⟩
      obtain ⟨h1, h2⟩ := hF2 y hyF hyU.1 hyU.2.1
      have h3 : ‖planeCoord (φ y)‖ < 2 := hyU.2.2.2
      have hpos : 0 < ‖planeCoord (φ y)‖ := by linarith
      have h4 : ‖planeCoord (φ y)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
      have h5 : 1 / 2 < ‖planeCoord (φ y)‖⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hpos]
        linarith
      exact ⟨h1, hpos, by linarith, by linarith⟩
    obtain ⟨-, hpos, hq0, hq1⟩ := hq x ⟨hxF, hxU⟩
    obtain ⟨hc0, hc1⟩ := collarHeight_mem hq0 hq1
    rw [hhU x hxU]
    refine ⟨hc0, hc1, ?_⟩
    set t₀ : ℝ := Complex.arg (planeCoord (φ x)) with ht₀
    set W : Set (EuclideanSpace ℝ (Fin 3)) := U ∩ (φ.source ∩ φ ⁻¹'
      {y | planeCoord y * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane}) with hW
    have hWo : IsOpen W := by
      refine (hOpen _ _ _).inter (φ.continuousOn.isOpen_inter_preimage φ.open_source ?_)
      exact Complex.isOpen_slitPlane.preimage
        (contDiff_planeCoord.continuous.mul continuous_const)
    have hxW : x ∈ W := by
      refine ⟨hxU, hxU.1, ?_⟩
      show planeCoord (φ x) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane
      have h1 : planeCoord (φ x) * (Circle.exp t₀ : ℂ)⁻¹ = (‖planeCoord (φ x)‖ : ℂ) := by
        rw [Circle.coe_exp, ht₀]
        nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I (planeCoord (φ x))]
        rw [mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
      rw [h1]
      exact Complex.ofReal_mem_slitPlane.2 hpos
    refine ⟨W, hWo.mem_nhds hxW, fun y =>
      Complex.arg (planeCoord (φ y) * (Circle.exp t₀ : ℂ)⁻¹) + t₀, ?_, ?_⟩
    · rintro y ⟨hyU, hys, hy⟩
      have h4 : ContDiffAt ℝ ∞ φ y := hφc.contDiffAt (φ.open_source.mem_nhds hys)
      have h5 : ContDiffAt ℝ ∞ (fun y => planeCoord (φ y) * (Circle.exp t₀ : ℂ)⁻¹) y :=
        (contDiff_planeCoord.contDiffAt.comp y h4).mul contDiffAt_const
      exact (((Manifold.contDiffAt_arg hy).comp y h5).add contDiffAt_const).contDiffWithinAt
    · rintro y ⟨hyF, hyU, hys, hy⟩
      obtain ⟨hy0, hypos, hyq0, hyq1⟩ := hq y ⟨hyF, hyU⟩
      rw [hhU y hyU]
      simp only [hβ, hr]
      rw [arctan_collarHeight hyq0 hyq1]
      have hz : (((1 - (1 - ‖planeCoord (φ y)‖⁻¹))⁻¹ : ℝ) : ℂ) *
          Complex.exp (((Complex.arg (planeCoord (φ y) * (Circle.exp t₀ : ℂ)⁻¹) + t₀ : ℝ) : ℂ) *
            Complex.I) = planeCoord (φ y) := by
        have h1 : (1 - (1 - ‖planeCoord (φ y)‖⁻¹))⁻¹ = ‖planeCoord (φ y)‖ := by
          rw [sub_sub_cancel, inv_inv]
        rw [h1, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc]
        have h2 : ‖planeCoord (φ y) * (Circle.exp t₀ : ℂ)⁻¹‖ = ‖planeCoord (φ y)‖ := by
          rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, mul_one]
        have h3 := Complex.norm_mul_exp_arg_mul_I (planeCoord (φ y) * (Circle.exp t₀ : ℂ)⁻¹)
        rw [h2] at h3
        rw [h3, Circle.coe_exp, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
      rw [hz]
      have h6 : levelPoint 0 (planeCoord (φ y)) = φ y := by
        rw [← hy0]
        exact levelPoint_planeCoord (φ y)
      rw [h6, φ.left_inv hys]
  obtain ⟨c, hc, hci, hcv⟩ := hsd.exists_collar_of_strip one_pos (hOpen _ _ _) hβs hper hmem
    hinj hhs hloc
  refine ⟨c, hc, hci, fun p => ?_⟩
  rw [hcv]
  simp only [hβ, hr]
  have hs := halfLineCoord_nonneg p.1
  have h1 : 0 < 1 + halfLineCoord p.1 := by linarith
  have h2 : 1 * halfLineCoord p.1 / (1 + halfLineCoord p.1) /
      (1 - 1 * halfLineCoord p.1 / (1 + halfLineCoord p.1)) = halfLineCoord p.1 := by
    field_simp
    ring
  rw [h2]
  have h3 : Complex.exp ((Complex.arg (p.2 : ℂ) : ℂ) * Complex.I) = (p.2 : ℂ) := by
    have := Complex.norm_mul_exp_arg_mul_I (p.2 : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
  rw [h3]

end Collar

end Knot
