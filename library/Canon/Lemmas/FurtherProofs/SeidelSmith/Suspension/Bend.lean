/-
The time over a pair of planes, and tangent vectors of the subsets of the suspension.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Setting

/-!
# Tangent vectors of the suspension

The time over the pair of planes is smooth, lies between zero and one and is constant near the
corners.  Tangent vectors of a subset of a product are pairs of velocities.  Those of the resting
subset have real parts in the planes; those of the moving subset lie over tangent vectors of the
circles, and their part in the fibre is the derivative of the motion in a tangent vector of the
subset and the derivative of the time.

## Main definitions

* `SeidelSmith.velocity c`: the velocity of a curve at the time zero.
* `SeidelSmith.motionDerivative F r m`: the derivative of a motion in the time and the point.

## Main results

* `SeidelSmith.contMDiff_bend`, `SeidelSmith.eventually_bend_eq`: the time over the planes.
* `SeidelSmith.mem_tangentVectors_iff`: tangent vectors of subsets of a product.
* `SeidelSmith.exists_of_mem_tangentVectors_restingSet`,
  `SeidelSmith.exists_of_mem_tangentVectors_movingSet`: those of the two subsets.
-/

open Filter Function HeegaardFloer Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The time over the planes -/

/-- The coordinate of the plane without `-i` is smooth. -/
theorem contMDiff_coordinate :
    ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) ∞ fun ζ : puncturedPlane => ζ.1 0 :=
  (contDiff_apply ℝ ℂ (0 : Fin 1)).contMDiff.comp contMDiff_subtype_val

/-- The position is smooth. -/
theorem contMDiff_position : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℝ) ∞ position :=
  ((Complex.reCLM.contDiff.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun z =>
    (by positivity : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0)).contMDiff).comp contMDiff_coordinate

/-- The time of the motion is smooth. -/
theorem contMDiff_bend : ContMDiff 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) ∞ bend := by
  have h1 : ContMDiff (𝓘(ℝ, Fin 1 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℝ) ∞ bend := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition (2 * q.1 + 1 / 2) *
        Real.smoothTransition (1 / 2 - 2 * q.2) :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact h2.contMDiff.comp ((contMDiff_position.comp contMDiff_fst).prodMk_space
      (contMDiff_position.comp contMDiff_snd))
  exact h1.comp contMDiff_ofJoined

/-- The time of the motion lies between zero and one. -/
theorem bend_mem (ζ : PlanePair) : bend ζ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The positions of the corners. -/
theorem position_corner (b : Bool) : position (corner b) = if b then 1 / 2 else -1 / 2 := by
  cases b <;> norm_num [position, corner, leftCorner, rightCorner]

/-- The pairs where the motion has not begun. -/
theorem bend_eq_zero {ζ : PlanePair} (h : position ζ.1 ≤ -1 / 4 ∨ 1 / 4 ≤ position ζ.2) :
    bend ζ = 0 := by
  rcases h with h | h
  · rw [bend, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [bend, Real.smoothTransition.zero_of_nonpos (x := 1 / 2 - 2 * _) (by linarith), mul_zero]

/-- The pairs where the motion is over. -/
theorem bend_eq_one {ζ : PlanePair} (h : 1 / 4 ≤ position ζ.1) (h' : position ζ.2 ≤ -1 / 4) :
    bend ζ = 1 := by
  rw [bend, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- Near the corners the time of the motion is constant. -/
theorem eventually_bend_eq (b : Bool × Bool) :
    ∀ᶠ ζ in 𝓝 (corners b), bend ζ = if b = (true, false) then 1 else 0 := by
  have h1 := (contMDiff_position.continuous.comp continuous_fst).tendsto (corners b)
  have h2 := (contMDiff_position.continuous.comp continuous_snd).tendsto (corners b)
  change Tendsto _ _ (𝓝 (position (corner b.1))) at h1
  change Tendsto _ _ (𝓝 (position (corner b.2))) at h2
  rw [position_corner] at h1 h2
  obtain ⟨_ | _, _ | _⟩ := b
  · filter_upwards [h1.eventually_le_const (u := -1 / 4) (by norm_num)] with ζ h
    simpa using bend_eq_zero (.inl h)
  · filter_upwards [h1.eventually_le_const (u := -1 / 4) (by norm_num)] with ζ h
    simpa using bend_eq_zero (.inl h)
  · filter_upwards [h1.eventually_const_le (u := 1 / 4) (by norm_num),
      h2.eventually_le_const (u := -1 / 4) (by norm_num)] with ζ h h'
    simpa using bend_eq_one h h'
  · filter_upwards [h2.eventually_const_le (u := 1 / 4) (by norm_num)] with ζ h
    simpa using bend_eq_zero (.inr h)

/-! ### Velocities in a product -/

section Product

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]

/-- The velocity of a curve at the time zero. -/
def velocity (c : ℝ → M) : Fin d → ℂ :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 (1 : ℝ)

/-- The velocity of a curve in the product. -/
theorem velocity_prodMk {c : ℝ → M} {b : ℝ → B}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0)
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) b 0) :
    velocity (fun τ => (c τ, b τ)) = joinEquiv d n (velocity c, velocity b) := by
  have h1 := (hasMFDerivAt_toJoined (c 0, b 0)).comp (0 : ℝ)
    (hc.hasMFDerivAt.prodMk hb.hasMFDerivAt)
  exact congrArg (fun L : ℝ →L[ℝ] Fin (d + n) → ℂ => L 1) h1.mfderiv

/-- Curves in the product are pairs of curves. -/
theorem contMDiff_curve_iff {c : ℝ → M × B} : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + n) → ℂ) ∞ c ↔
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun τ => (c τ).1) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) ∞ fun τ => (c τ).2 :=
  ⟨fun h => ⟨contMDiff_fst.comp (contMDiff_ofJoined.comp h),
    contMDiff_snd.comp (contMDiff_ofJoined.comp h)⟩,
    fun h => contMDiff_toJoined.comp (h.1.prodMk h.2)⟩

/-- The tangent vectors of a subset of the product. -/
theorem mem_tangentVectors_iff {S : Set (M × B)} {p : M × B} {V : Fin (d + n) → ℂ} :
    V ∈ tangentVectors S p ↔ ∃ (c : ℝ → M) (b : ℝ → B), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ c ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) ∞ b ∧ (∀ τ, (c τ, b τ) ∈ S) ∧ (c 0, b 0) = p ∧
        V = joinEquiv d n (velocity c, velocity b) := by
  constructor
  · rintro ⟨c, hc, hS, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := contMDiff_curve_iff.1 hc
    exact ⟨_, _, h1, h2, fun τ => hS ⟨τ, rfl⟩, rfl, velocity_prodMk
      (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))⟩
  · rintro ⟨c, b, hc, hb, hS, rfl, rfl⟩
    exact ⟨fun τ => (c τ, b τ), contMDiff_curve_iff.2 ⟨hc, hb⟩, by rintro _ ⟨τ, rfl⟩; exact hS τ,
      rfl, velocity_prodMk (hc.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))⟩

end Product

/-! ### Velocities in the planes -/

/-- The velocity of a curve in the plane. -/
theorem hasDerivAt_coordinate {b : ℝ → puncturedPlane}
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) b 0) :
    HasDerivAt (fun τ => (b τ).1 0) (velocity (d := 1) b 0) 0 := by
  have h1 := ((contMDiff_planeEmbedding.mdifferentiableAt (by simp)).hasMFDerivAt
    (x := b 0)).comp (0 : ℝ) hb.hasMFDerivAt
  let A : (Fin 1 → ℂ) →L[ℝ] ℂ × ℂ := mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ × ℂ) planeEmbedding (b 0)
  let D : ℝ →L[ℝ] Fin 1 → ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) b 0
  have h2 : HasFDerivAt (fun τ => planeEmbedding (b τ)) (A.comp D) 0 := h1.hasFDerivAt
  exact (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) h2.hasDerivAt).congr_deriv
    (mfderiv_planeEmbedding_fst (b 0) _)

/-- The velocity of a curve in the axis is real. -/
theorem velocity_of_realLine {b : ℝ → puncturedPlane}
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) b 0) (h : ∀ τ, b τ ∈ realLine) :
    (velocity (d := 1) b 0).im = 0 :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_coordinate hb)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall h))

/-- The velocity of a curve in the circle is tangent to it. -/
theorem velocity_of_unitCircle {b : ℝ → puncturedPlane}
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) b 0) (h : ∀ τ, b τ ∈ unitCircle) :
    ∃ x : ℝ, velocity (d := 1) b 0 = x * (Complex.I * (b 0).1 0) := by
  have h0 := hasDerivAt_coordinate hb
  have h1 : HasDerivAt (fun τ => (b τ).1 0 * (starRingEnd ℂ) ((b τ).1 0)) _ 0 :=
    h0.mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0)
  have h2 : ∀ τ, (b τ).1 0 * (starRingEnd ℂ) ((b τ).1 0) = 1 := fun τ => by
    rw [Complex.mul_conj', show ‖(b τ).1 0‖ = 1 from h τ]
    simp
  have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq (.of_forall h2))
  set z := (b 0).1 0
  set w := velocity (d := 1) b 0
  have h4 : (w * (starRingEnd ℂ) z).re = 0 := by
    have h5 := congrArg Complex.re h3
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.zero_re] at h5 ⊢
    linarith
  refine ⟨(w * (starRingEnd ℂ) z).im, ?_⟩
  calc w = w * (starRingEnd ℂ) z * z := by rw [mul_assoc, mul_comm _ z, h2 0, mul_one]
    _ = _ := by
      conv_lhs => rw [← Complex.re_add_im (w * (starRingEnd ℂ) z), h4]
      push_cast
      ring

/-! ### Tangent vectors of the two subsets -/

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {L : Set M}

/-- A tangent vector of the resting subset is one of the subset and real in the planes. -/
theorem exists_of_mem_tangentVectors_restingSet {p : M × PlanePair} {V : Fin (d + (1 + 1)) → ℂ}
    (hV : V ∈ tangentVectors (restingSet L) p) : ∃ v ∈ tangentVectors L p.1,
      ∃ x : Fin (1 + 1) → ℝ, V = joinEquiv d (1 + 1) (v, fun j => (x j : ℂ)) := by
  obtain ⟨c, b, hc, hb, hS, rfl, rfl⟩ := mem_tangentVectors_iff.1 hV
  obtain ⟨hb1, hb2⟩ := contMDiff_curve_iff.1 hb
  have h1 := velocity_of_realLine (hb1.mdifferentiableAt (by simp)) fun τ => (hS τ).2.1
  have h2 := velocity_of_realLine (hb2.mdifferentiableAt (by simp)) fun τ => (hS τ).2.2
  have h3 : velocity b = joinEquiv 1 1 (_, _) := velocity_prodMk
    (hb1.mdifferentiableAt (by simp)) (hb2.mdifferentiableAt (by simp))
  have h4 : ∀ j, (velocity (d := 1 + 1) b j).im = 0 := by
    rw [h3]
    refine Fin.addCases (fun j => ?_) fun j => ?_
    · rwa [Subsingleton.elim j 0, joinEquiv_castAdd]
    · rwa [Subsingleton.elim j 0, joinEquiv_natAdd]
  exact ⟨velocity c, ⟨c, hc, by rintro _ ⟨τ, rfl⟩; exact (hS τ).1, rfl, rfl⟩,
    fun j => (velocity b j).re, congrArg (fun t => joinEquiv d (1 + 1) (velocity c, t))
      (funext fun j => (Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h4])).symm)⟩

/-- The derivative of a motion in the time and the point. -/
def motionDerivative (F : ℝ → M → M) (r : ℝ) (m : M) : ℝ × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) (uncurry F) (r, m)

/-- The derivative of one diffeomorphism of the motion. -/
theorem hasMFDerivAt_motion {F : ℝ → M → M}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F)) (r : ℝ) (m : M) :
    HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (F r) m
      ((motionDerivative F r m).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ))) := by
  have h1 := ((hF.mdifferentiableAt (by simp)).hasMFDerivAt (x := (r, m))).comp m
    ((hasMFDerivAt_const r m).prodMk (hasMFDerivAt_id m))
  exact h1.congr_mfderiv rfl

/-- The motion carries tangent vectors of a subset to those of its position at the time `r`. -/
theorem motionDerivative_mem_tangentVectors {F : ℝ → M → M}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F)) (r : ℝ) {m : M}
    {u : Fin d → ℂ} (hu : u ∈ tangentVectors L m) :
    motionDerivative F r m (0, u) ∈ tangentVectors (F r '' L) (F r m) := by
  obtain ⟨c, hc, hcL, rfl, rfl⟩ := hu
  refine ⟨fun τ => F r (c τ), hF.comp (contMDiff_const.prodMk hc), ?_, rfl, ?_⟩
  · rintro _ ⟨τ, rfl⟩
    exact mem_image_of_mem _ (hcL ⟨τ, rfl⟩)
  · have h1 := ((hF.mdifferentiableAt (by simp)).hasMFDerivAt (x := (r, c 0))).comp (0 : ℝ)
      ((hasMFDerivAt_const r (0 : ℝ)).prodMk (hc.mdifferentiableAt (by simp)).hasMFDerivAt)
    exact congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) h1.mfderiv

/-- A tangent vector of the moving subset is tangent to the circles, and its part in the fibre moves
with the motion as the time does. -/
theorem exists_of_mem_tangentVectors_movingSet {F F' : ℝ → M → M}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F))
    (hF' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F'))
    (hl : ∀ r, LeftInverse (F' r) (F r)) {m : M} {ζ : PlanePair} {V : Fin (d + (1 + 1)) → ℂ}
    (hV : V ∈ tangentVectors (movingSet F L) (F (bend ζ) m, ζ)) :
    ∃ u ∈ tangentVectors L m, ∃ (x : Fin (1 + 1) → ℝ) (t : Fin (1 + 1) → ℂ),
      (∀ j, t j = x j * (Complex.I * joinEquiv 1 1 (ζ.1.1, ζ.2.1) j)) ∧
      V = joinEquiv d (1 + 1) (motionDerivative F (bend ζ) m (derivAt bend ζ t, u), t) := by
  obtain ⟨c, b, hc, hb, hS, hp, rfl⟩ := mem_tangentVectors_iff.1 hV
  obtain ⟨hp1, rfl⟩ := Prod.mk.inj hp
  obtain ⟨hb1, hb2⟩ := contMDiff_curve_iff.1 hb
  obtain ⟨x, hx⟩ := velocity_of_unitCircle (hb1.mdifferentiableAt (by simp)) fun τ => (hS τ).1
  obtain ⟨y, hy⟩ := velocity_of_unitCircle (hb2.mdifferentiableAt (by simp)) fun τ => (hS τ).2.1
  have h1 : velocity b = joinEquiv 1 1 (_, _) := velocity_prodMk
    (hb1.mdifferentiableAt (by simp)) (hb2.mdifferentiableAt (by simp))
  have hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun τ => bend (b τ) := contMDiff_bend.comp hb
  let q : ℝ → M := fun τ => F' (bend (b τ)) (c τ)
  have hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ q := hF'.comp (hr.prodMk hc)
  have hqL : ∀ τ, q τ ∈ L ∧ F (bend (b τ)) (q τ) = c τ := fun τ => by
    obtain ⟨l, hlL, hlc : F (bend (b τ)) l = c τ⟩ := (hS τ).2.2
    have h4 : q τ = l := (congrArg (F' (bend (b τ))) hlc.symm).trans (hl _ _)
    exact ⟨h4 ▸ hlL, h4 ▸ hlc⟩
  have hq0 : q 0 = m := (congrArg (F' (bend (b 0))) hp1).trans (hl _ _)
  refine ⟨velocity q, ⟨q, hq, by rintro _ ⟨τ, rfl⟩; exact (hqL τ).1, hq0, rfl⟩,
    ![x, y], velocity b, ?_, ?_⟩
  · rw [h1]
    refine Fin.addCases (fun j => ?_) fun j => ?_
    · rw [Subsingleton.elim j 0, joinEquiv_castAdd, joinEquiv_castAdd]
      exact hx
    · rw [Subsingleton.elim j 0, joinEquiv_natAdd, joinEquiv_natAdd]
      exact hy
  · have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) (uncurry F)
        (bend (b 0), q 0) (motionDerivative F (bend (b 0)) m) := by
      rw [hq0]
      exact (hF.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := h2.comp (0 : ℝ) ((hr.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
      (hq.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h4 : c = uncurry F ∘ fun τ => (bend (b τ), q τ) := funext fun τ => (hqL τ).2.symm
    have h5 := ((contMDiff_bend.mdifferentiableAt (by simp)).hasMFDerivAt (x := b 0)).comp (0 : ℝ)
      (hb.mdifferentiableAt (by simp)).hasMFDerivAt
    have h6 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ => bend (b τ)) 0 (1 : ℝ) : ℝ) =
        derivAt bend (b 0) (velocity b) :=
      congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h5.mfderiv
    refine congrArg (fun v => joinEquiv d (1 + 1) (v, velocity b)) ?_
    rw [← h6]
    refine Eq.trans ?_ (congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) h3.mfderiv)
    rw [← h4]
    rfl

end SeidelSmith
