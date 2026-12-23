/-
A smooth sphere of Euclidean three-space minus a chart disc.
-/
import Canon.Lemmas.Knot.SmoothSphere
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Knot.SeifertCap
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.PL.HalfSpaceAffine

/-!
# A smooth sphere minus a chart disc

A smooth sphere `S` of `ℝ³` (`Knot.IsSmoothSphere`) has a chart `φ` of `ℝ³` whose range contains
the closed ball of radius `2` and which carries `S` onto the plane `y₀ = 0`.  Removing from `S`
the open chart disc `φ⁻¹ {y₀ = 0, ‖y‖ < 1}` leaves a compact connected two-sided surface whose
edge is the chart circle `t ↦ φ⁻¹ (0, cos t, sin t)`, and this surface has genus zero: a class
of maps to the circle with degree zero along the chart circle extends over the disc to a class of
`S`, which is torsion.

## Main statements

* `Knot.IsSmoothSphere.exists_puncture`: the chart, the chart circle as a knot, and the punctured
  sphere as a two-sided spanning surface of it of type `(0, 1, 0)`.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Knot

namespace SpherePuncture

/-! ### A chart around a disc of radius two -/

/-- The homeomorphism `y ↦ c • (y - y₀)` of `ℝ³`, for `c ≠ 0`. -/
def scaleHomeo (c : ℝ) (hc : c ≠ 0) (y₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun y := c • (y - y₀)
  invFun z := c⁻¹ • z + y₀
  left_inv y := by simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv z := by simp [smul_smul, mul_inv_cancel₀ hc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A smooth sphere has a chart of `ℝ³` whose range contains the closed ball of radius `2` and
which carries the sphere onto the plane `y₀ = 0`. -/
theorem exists_chart {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsSmoothSphere S) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) ∧
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0} := by
  obtain ⟨p, hp⟩ := hS.isConnected.nonempty
  obtain ⟨φ₀, hφ₀, hpφ₀, hφ₀S⟩ := hS.isSurfaceAt hp
  have hy₀ : φ₀ p ∈ φ₀.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
    hφ₀S ▸ mem_image_of_mem φ₀ ⟨hpφ₀, hp⟩
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 φ₀.open_target _ hy₀.1
  have hc0 : 4 / ε ≠ 0 := by positivity
  let A := scaleHomeo (4 / ε) hc0 (φ₀ p)
  have hA1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (4 / ε) • (y - φ₀ p) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have hA2 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => (4 / ε)⁻¹ • z + φ₀ p :=
    (contDiff_id.const_smul _).add contDiff_const
  have hA : A.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡 3) :=
    toOpenPartialHomeomorph_mem_contDiffGroupoid A hA1 hA2
  have hAapp : ∀ y, A y = (4 / ε) • (y - φ₀ p) := fun _ => rfl
  have hAsymm : ∀ z, A.symm z = (4 / ε)⁻¹ • z + φ₀ p := fun _ => rfl
  have hsrc : (φ₀ ≫ₕ A.toOpenPartialHomeomorph).source = φ₀.source := by
    rw [OpenPartialHomeomorph.trans_source]
    simp
  have htgt : ∀ z, z ∈ (φ₀ ≫ₕ A.toOpenPartialHomeomorph).target ↔ A.symm z ∈ φ₀.target := by
    intro z
    rw [OpenPartialHomeomorph.trans_target]
    simp
  refine ⟨φ₀ ≫ₕ A.toOpenPartialHomeomorph, PL.trans_mem_maximalAtlas hφ₀ hA, ?_, ?_⟩
  · intro z hz
    rw [htgt]
    apply hεt
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, hAsymm, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have : (4 / ε)⁻¹ * ‖z‖ ≤ (4 / ε)⁻¹ * 2 := by gcongr
    have h2 : (4 / ε)⁻¹ * 2 = ε / 2 := by field_simp; ring
    linarith
  · rw [hsrc]
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hx, hxS⟩, rfl⟩
      have h1 : φ₀ x ∈ φ₀.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
        hφ₀S ▸ mem_image_of_mem φ₀ ⟨hx, hxS⟩
      refine ⟨(φ₀ ≫ₕ A.toOpenPartialHomeomorph).map_source (hsrc ▸ hx), ?_⟩
      show (A (φ₀ x)) 0 = 0
      rw [hAapp]
      have h10 : φ₀ x 0 = 0 := h1.2
      have h00 : φ₀ p 0 = 0 := hy₀.2
      simp [h10, h00]
    · rintro z ⟨hz, hz0⟩
      have hz' : A.symm z ∈ φ₀.target := (htgt z).1 hz
      have hz0' : z 0 = 0 := hz0
      have h0 : (A.symm z) 0 = 0 := by
        rw [hAsymm]
        have h00 : φ₀ p 0 = 0 := hy₀.2
        simp [hz0', h00]
      obtain ⟨x, ⟨hx, hxS⟩, hxz⟩ :=
        (hφ₀S ▸ (⟨hz', h0⟩ : A.symm z ∈ φ₀.target ∩ {y | y 0 = 0}) :
          A.symm z ∈ φ₀ '' (φ₀.source ∩ S))
      refine ⟨x, ⟨hx, hxS⟩, ?_⟩
      show A (φ₀ x) = z
      rw [hxz, A.apply_symm_apply]

/-! ### The chart circle -/

/-- The unit circle of the plane `y₀ = 0`: `t ↦ (0, cos t, sin t)`. -/
def yzCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, Real.cos t, Real.sin t]

theorem yzCircle_apply_zero (t : ℝ) : yzCircle t 0 = 0 := rfl

theorem yzCircle_apply_one (t : ℝ) : yzCircle t 1 = Real.cos t := rfl

theorem yzCircle_apply_two (t : ℝ) : yzCircle t 2 = Real.sin t := rfl

/-- The square of the norm of a vector of `ℝ³`, in coordinates. -/
theorem norm_sq_eq (y : EuclideanSpace ℝ (Fin 3)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The points of the circle have norm one. -/
theorem norm_yzCircle (t : ℝ) : ‖yzCircle t‖ = 1 := by
  have h : ‖yzCircle t‖ ^ 2 = 1 := by
    rw [norm_sq_eq, yzCircle_apply_zero, yzCircle_apply_one, yzCircle_apply_two]
    nlinarith [Real.cos_sq_add_sin_sq t]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The circle is a smooth curve. -/
theorem contDiff_yzCircle : ContDiff ℝ ∞ yzCircle := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

/-- The velocity of the circle. -/
theorem hasDerivAt_yzCircle (t : ℝ) :
    HasDerivAt yzCircle (!₂[0, -Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_const t (0 : ℝ)
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

/-- The circle is injective modulo `2π`. -/
theorem yzCircle_injective {s t : ℝ} (h : yzCircle s = yzCircle t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq h1 h2

/-- A point of norm one of the plane `y₀ = 0` is a point of the circle. -/
theorem exists_eq_yzCircle {y : EuclideanSpace ℝ (Fin 3)} (h0 : y 0 = 0) (h1 : ‖y‖ = 1) :
    ∃ t : ℝ, yzCircle t = y := by
  have h : y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have := norm_sq_eq y
    rw [h1, h0] at this
    linarith
  obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq h
  refine ⟨t, ?_⟩
  ext i
  fin_cases i
  · exact h0.symm
  · exact hc
  · exact hs

section Chart

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- In the domain of a chart that carries `S` onto the plane `y₀ = 0`, the points of `S` are
those whose first chart coordinate vanishes. -/
theorem mem_iff_chart_zero (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ φ.source) : x ∈ S ↔ φ x 0 = 0 := by
  constructor
  · intro hxS
    exact (hS ▸ mem_image_of_mem φ ⟨hx, hxS⟩ :
      φ x ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}).2
  · intro h0
    obtain ⟨x', ⟨hx', hx'S⟩, hxx⟩ :=
      (hS ▸ (⟨φ.map_source hx, h0⟩ : φ x ∈ φ.target ∩ {y | y 0 = 0}) :
        φ x ∈ φ '' (φ.source ∩ S))
    rwa [← φ.injOn hx' hx hxx]

/-- The points of the inverse image under the chart of a part of the plane `y₀ = 0` inside the
ball of radius `2`. -/
theorem mem_symm_image_iff (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    {P : ℝ → Prop} (hP : ∀ r, P r → r ≤ 2) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ φ.symm '' {y | y 0 = 0 ∧ P ‖y‖} ↔ x ∈ φ.source ∧ φ x 0 = 0 ∧ P ‖φ x‖ := by
  have hsub : {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ P ‖y‖} ⊆ φ.target :=
    fun y hy => hball (mem_closedBall_zero_iff.2 (hP _ hy.2))
  rw [φ.symm_image_eq_source_inter_preimage hsub]
  rfl

/-- The points of the circle lie in the range of the chart. -/
theorem yzCircle_mem_target (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (t : ℝ) : yzCircle t ∈ φ.target :=
  hball (by rw [mem_closedBall_zero_iff, norm_yzCircle]; norm_num)

/-- The chart circle `t ↦ φ⁻¹ (0, cos t, sin t)` is a knot. -/
theorem exists_link (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∀ t : ℝ, K₀ 0 t = φ.symm (yzCircle t) := by
  have htgt := yzCircle_mem_target hball
  have hsmooth : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  have hγ : ContDiff ℝ ∞ fun t => φ.symm (yzCircle t) :=
    hsmooth.comp_contDiff contDiff_yzCircle htgt
  refine ⟨Link.ofContDiff (fun _ t => φ.symm (yzCircle t)) (fun _ => hγ) (fun _ t => ?_)
    (fun _ t => ?_) (fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩), fun t => rfl⟩
  · show φ.symm (yzCircle (t + 2 * Real.pi)) = φ.symm (yzCircle t)
    simp only [yzCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hd : HasDerivAt (fun t => φ.symm (yzCircle t))
        (fderiv ℝ φ.symm (yzCircle t)
          (!₂[0, -Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 3))) t :=
      (differentiableAt_chart_symm hφ (htgt t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_yzCircle t)
    rw [hd.deriv]
    intro h0
    have h1 := fderiv_chart_comp_symm hφ (φ.map_target (htgt t))
      (!₂[0, -Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 3))
    rw [φ.right_inv (htgt t), h0, map_zero] at h1
    have h11 : (0 : ℝ) = -Real.sin t := congrFun (congrArg WithLp.ofLp h1) 1
    have h12 : (0 : ℝ) = Real.cos t := congrFun (congrArg WithLp.ofLp h1) 2
    have := Real.sin_sq_add_cos_sq t
    nlinarith
  · exact yzCircle_injective (φ.symm.injOn (htgt s) (htgt t) h)

/-- The image of the chart circle is the inverse image under the chart of the unit circle of
the plane `y₀ = 0`. -/
theorem carrier_eq {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t : ℝ, K₀ 0 t = φ.symm (yzCircle t)) :
    K₀.carrier = φ.symm '' {y | y 0 = 0 ∧ ‖y‖ = 1} := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    rw [Subsingleton.elim i 0, hK]
    exact ⟨yzCircle t, ⟨yzCircle_apply_zero t, norm_yzCircle t⟩, rfl⟩
  · rintro ⟨y, ⟨h0, h1⟩, rfl⟩
    obtain ⟨t, rfl⟩ := exists_eq_yzCircle h0 h1
    exact ⟨0, t, hK t⟩

/-! ### The punctured sphere is a spanning surface of the chart circle -/

/-- The inverse image under the chart of a part of the plane `y₀ = 0` inside the ball of radius
`2` lies in `S`. -/
theorem symm_image_subset (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0}) {P : ℝ → Prop} (hP : ∀ r, P r → r ≤ 2) :
    φ.symm '' {y | y 0 = 0 ∧ P ‖y‖} ⊆ S := by
  intro x hx
  obtain ⟨hxs, hx0, -⟩ := (mem_symm_image_iff hball hP).1 hx
  exact (mem_iff_chart_zero hS hxs).2 hx0

/-- The points of the sphere minus the open chart disc. -/
theorem mem_punctured_iff (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0}) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1} ↔ x ∈ S ∧ (x ∈ φ.source → 1 ≤ ‖φ x‖) := by
  rw [mem_sdiff, mem_symm_image_iff hball (P := fun r => r < 1) (fun r hr => by linarith)]
  constructor
  · rintro ⟨hxS, hx⟩
    refine ⟨hxS, fun hxs => ?_⟩
    by_contra hlt
    exact hx ⟨hxs, (mem_iff_chart_zero hS hxs).1 hxS, not_le.1 hlt⟩
  · rintro ⟨hxS, hx⟩
    exact ⟨hxS, fun h => absurd (hx h.1) (not_le.2 h.2.2)⟩

/-- The sphere minus the open chart disc is compact. -/
theorem isCompact_punctured (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0}) (hSc : IsCompact S) :
    IsCompact (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) := by
  have h : S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1} =
      S \ (φ.source ∩ φ ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    ext x
    rw [mem_punctured_iff hball hS]
    simp only [mem_sdiff, mem_inter_iff, mem_preimage, mem_ball_zero_iff, not_and, not_lt]
  rw [h]
  exact hSc.diff (φ.isOpen_inter_preimage isOpen_ball)

/-- The inverse image under the chart of the closed unit disc of the plane `y₀ = 0` is a closed
set. -/
theorem isClosed_closedDisc (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target) :
    IsClosed (φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1}) := by
  have hc : IsCompact {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ ‖y‖ ≤ 1} := by
    have h : {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ ‖y‖ ≤ 1} =
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ {y | y 0 = 0} := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff]
      tauto
    rw [h]
    exact (isCompact_closedBall _ _).inter_right
      (isClosed_eq (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const)
  refine (hc.image_of_continuousOn (φ.continuousOn_symm.mono fun y hy => ?_)).isClosed
  exact hball (mem_closedBall_zero_iff.2 (hy.2.trans (by norm_num)))

/-- Off the chart circle the punctured sphere is a smooth surface without boundary. -/
theorem isSurfaceAt_punctured (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    {p : EuclideanSpace ℝ (Fin 3)} (hpS : IsSurfaceAt S p)
    (hp : p ∈ S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1})
    (hpC : p ∉ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ = 1}) :
    IsSurfaceAt (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) p := by
  have hpD : p ∉ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} := by
    rw [mem_symm_image_iff hball (P := fun r => r ≤ 1) (fun r hr => by linarith)]
    rintro ⟨hps, hp0, hle⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hp.2 ((mem_symm_image_iff hball (P := fun r => r < 1)
        (fun r hr => by linarith)).2 ⟨hps, hp0, hlt⟩)
    · exact hpC ((mem_symm_image_iff hball (P := fun r => r = 1)
        (fun r hr => by linarith)).2 ⟨hps, hp0, heq⟩)
  refine hpS.of_inter_eq (isClosed_closedDisc hball).isOpen_compl hpD ?_
  ext x
  simp only [mem_inter_iff, mem_sdiff, mem_compl_iff]
  constructor
  · rintro ⟨hxS, hxD⟩
    refine ⟨⟨hxS, fun hx => hxD ?_⟩, hxD⟩
    obtain ⟨y, ⟨hy0, hy1⟩, rfl⟩ := hx
    exact ⟨y, ⟨hy0, hy1.le⟩, rfl⟩
  · rintro ⟨⟨hxS, -⟩, hxD⟩
    exact ⟨hxS, hxD⟩

/-- Along the chart circle the punctured sphere is a smooth surface with boundary curve the
chart circle. -/
theorem isSurfaceWithEdgeAt_punctured
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0}) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ = 1}) :
    IsSurfaceWithEdgeAt (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1})
      (φ.symm '' {y | y 0 = 0 ∧ ‖y‖ = 1}) p := by
  obtain ⟨hps, hp0, hp1⟩ := (mem_symm_image_iff hball (P := fun r => r = 1)
    (fun r hr => by linarith)).1 hp
  have hφc : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have hf : ContDiffOn ℝ ∞ (fun x => φ x 0) φ.source :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      hφc
  have hh : ContDiffOn ℝ ∞ (fun x => ‖φ x‖ ^ 2 - 1) φ.source :=
    (hφc.norm_sq ℝ).sub contDiffOn_const
  have hdf : fderiv ℝ (fun x => φ x 0) p =
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (fderiv ℝ φ p) := (hasFDerivAt_chart_zero hφ hps).fderiv
  have hdh : fderiv ℝ (fun x => ‖φ x‖ ^ 2 - 1) p =
      2 • (innerSL ℝ (φ p)).comp (fderiv ℝ φ p) :=
    ((differentiableAt_chart hφ hps).hasFDerivAt.norm_sq.sub_const 1).fderiv
  refine isSurfaceWithEdgeAt_of_levelSet (U := φ.source) (f := fun x => φ x 0)
    (h := fun x => ‖φ x‖ ^ 2 - 1)
    (v := fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1))
    (w := fderiv ℝ φ.symm (φ p) (φ p)) φ.open_source hps
    (contMDiffOn_iff_contDiffOn.2 hf) (contMDiffOn_iff_contDiffOn.2 hh) ?_ ?_ ?_ ?_ ?_
  · rw [mfderiv_eq_fderiv, hdf]
    show (fderiv ℝ φ p (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1))) 0 ≠ 0
    rw [fderiv_chart_comp_symm hφ hps]
    simp
  · rw [mfderiv_eq_fderiv, hdf]
    show (fderiv ℝ φ p (fderiv ℝ φ.symm (φ p) (φ p))) 0 = 0
    rw [fderiv_chart_comp_symm hφ hps]
    exact hp0
  · rw [mfderiv_eq_fderiv, hdh]
    show (2 : ℕ) • inner ℝ (φ p) (fderiv ℝ φ p (fderiv ℝ φ.symm (φ p) (φ p))) ≠ 0
    rw [fderiv_chart_comp_symm hφ hps, real_inner_self_eq_norm_sq, hp1]
    norm_num
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxs⟩
      obtain ⟨hxS, hx1⟩ := (mem_punctured_iff hball hS).1 hx
      refine ⟨⟨(mem_iff_chart_zero hS hxs).1 hxS, ?_⟩, hxs⟩
      nlinarith [hx1 hxs, norm_nonneg (φ x)]
    · rintro ⟨⟨hx0, hx1⟩, hxs⟩
      refine ⟨(mem_punctured_iff hball hS).2 ⟨(mem_iff_chart_zero hS hxs).2 hx0, fun _ => ?_⟩, hxs⟩
      nlinarith [norm_nonneg (φ x)]
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxs⟩
      obtain ⟨-, hx0, hx1⟩ := (mem_symm_image_iff hball (P := fun r => r = 1)
        (fun r hr => by linarith)).1 hx
      exact ⟨⟨hx0, by rw [hx1]; norm_num⟩, hxs⟩
    · rintro ⟨⟨hx0, hx1⟩, hxs⟩
      refine ⟨(mem_symm_image_iff hball (P := fun r => r = 1)
        (fun r hr => by linarith)).2 ⟨hxs, hx0, ?_⟩, hxs⟩
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)

/-! ### Connectedness -/

/-- The open annulus between the circles of radius `1` and `2` of the plane `y₀ = 0` is
connected. -/
theorem isPreconnected_annulus :
    IsPreconnected {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} := by
  have h : {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} =
      (fun q : ℝ × ℝ => q.1 • yzCircle q.2) '' (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) := by
    ext y
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hpos : 0 < ‖y‖ := by linarith
      obtain ⟨t, ht⟩ := exists_eq_yzCircle (y := ‖y‖⁻¹ • y)
        (by simp [h0]) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])
      exact ⟨‖y‖, t, ⟨h1, h2⟩, by rw [ht, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
    · rintro ⟨r, t, ⟨h1, h2⟩, rfl⟩
      have hr : ‖r • yzCircle t‖ = r := by
        rw [norm_smul, norm_yzCircle, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      refine ⟨?_, by rw [hr]; exact h1, by rw [hr]; exact h2⟩
      simp [yzCircle_apply_zero]
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  exact continuous_fst.smul (contDiff_yzCircle.continuous.comp continuous_snd)

/-- A separation of the sphere minus the closed chart disc whose first set contains the chart
annulus does not exist: together with the chart domain of radius `2` it would separate the
sphere. -/
theorem not_separated_of_annulus_subset
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0}) (hSc : IsPreconnected S)
    {U V : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} ⊆ U ∪ V)
    (hAU : φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} ⊆ U)
    {b : EuclideanSpace ℝ (Fin 3)} (hb : b ∈ S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1}) (hbV : b ∈ V)
    (hne : ¬ ((S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1}) ∩ (U ∩ V)).Nonempty) : False := by
  have hmemA : ∀ x, x ∈ φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} ↔
      x ∈ φ.source ∧ φ x 0 = 0 ∧ 1 < ‖φ x‖ ∧ ‖φ x‖ < 2 := fun x =>
    mem_symm_image_iff hball (P := fun r => 1 < r ∧ r < 2) (fun r hr => hr.2.le)
  have hmemD : ∀ x, x ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} ↔
      x ∈ φ.source ∧ φ x 0 = 0 ∧ ‖φ x‖ ≤ 1 := fun x =>
    mem_symm_image_iff hball (P := fun r => r ≤ 1) (fun r hr => by linarith)
  -- the closed chart ball of radius `3/2`
  have hK : IsClosed (φ.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2)) := by
    refine ((isCompact_closedBall _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono fun y hy => hball ?_)).isClosed
    exact closedBall_subset_closedBall (by norm_num) hy
  have hmemK : ∀ x, x ∈ φ.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) ↔
      x ∈ φ.source ∧ ‖φ x‖ ≤ 3 / 2 := by
    intro x
    rw [φ.symm_image_eq_source_inter_preimage
      ((closedBall_subset_closedBall (by norm_num)).trans hball)]
    simp
  have hW : IsOpen (φ.source ∩ φ ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) 2) :=
    φ.isOpen_inter_preimage isOpen_ball
  -- the annulus is not empty
  have hA1 : φ.symm ((3 / 2 : ℝ) • yzCircle 0) ∈
      φ.symm '' {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} := by
    refine mem_image_of_mem _ ⟨by simp [yzCircle_apply_zero], ?_, ?_⟩ <;>
      rw [norm_smul, norm_yzCircle] <;> norm_num
  have hA1S : φ.symm ((3 / 2 : ℝ) • yzCircle 0) ∈ S :=
    symm_image_subset hball hS (P := fun r => 1 < r ∧ r < 2) (fun r hr => hr.2.le) hA1
  -- the new separation of the sphere
  obtain ⟨x, hxS, hxU', hxV, hxK⟩ := hSc
    (U ∪ (φ.source ∩ φ ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) 2))
    (V ∩ (φ.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2))ᶜ)
    (hU.union hW) (hV.inter hK.isOpen_compl)
    (by
      intro x hxS
      by_cases hxW : x ∈ φ.source ∩ φ ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) 2
      · exact Or.inl (Or.inr hxW)
      · have hxD : x ∉ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} := by
          rw [hmemD]
          rintro ⟨hxs, -, hle⟩
          exact hxW ⟨hxs, by rw [mem_preimage, mem_ball_zero_iff]; linarith⟩
        rcases hcov ⟨hxS, hxD⟩ with hxU | hxV
        · exact Or.inl (Or.inl hxU)
        · refine Or.inr ⟨hxV, ?_⟩
          rw [mem_compl_iff, hmemK]
          rintro ⟨hxs, hle⟩
          exact hxW ⟨hxs, by rw [mem_preimage, mem_ball_zero_iff]; linarith⟩)
    ⟨_, hA1S, Or.inl (hAU hA1)⟩
    (by
      refine ⟨b, hb.1, hbV, ?_⟩
      rw [mem_compl_iff, hmemK]
      rintro ⟨hbs, hle⟩
      have hb0 : φ b 0 = 0 := (mem_iff_chart_zero hS hbs).1 hb.1
      have hb1 : 1 < ‖φ b‖ := by
        by_contra hcon
        exact hb.2 ((hmemD b).2 ⟨hbs, hb0, not_lt.1 hcon⟩)
      have hbA : b ∈ φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} :=
        (hmemA b).2 ⟨hbs, hb0, hb1, by linarith⟩
      exact hne ⟨b, hb, hAU hbA, hbV⟩)
  have hxKn : ¬ (x ∈ φ.source ∧ ‖φ x‖ ≤ 3 / 2) := by
    rw [← hmemK]
    exact hxK
  have hxD : x ∉ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} := by
    rw [hmemD]
    rintro ⟨hxs, -, hle⟩
    exact hxKn ⟨hxs, by linarith⟩
  rcases hxU' with hxU | ⟨hxs, hx2⟩
  · exact hne ⟨x, ⟨hxS, hxD⟩, hxU, hxV⟩
  · have hx0 : φ x 0 = 0 := (mem_iff_chart_zero hS hxs).1 hxS
    have hx1 : 1 < ‖φ x‖ := by
      by_contra hcon
      exact hxKn ⟨hxs, by linarith [not_lt.1 hcon]⟩
    rw [mem_preimage, mem_ball_zero_iff] at hx2
    exact hne ⟨x, ⟨hxS, hxD⟩, hAU ((hmemA x).2 ⟨hxs, hx0, hx1, hx2⟩), hxV⟩

/-- The sphere minus the open chart disc is connected. -/
theorem isConnected_punctured (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0}) (hSc : IsPreconnected S) :
    IsConnected (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) := by
  have hmemA : ∀ x, x ∈ φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} ↔
      x ∈ φ.source ∧ φ x 0 = 0 ∧ 1 < ‖φ x‖ ∧ ‖φ x‖ < 2 := fun x =>
    mem_symm_image_iff hball (P := fun r => 1 < r ∧ r < 2) (fun r hr => hr.2.le)
  have hmemD : ∀ x, x ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} ↔
      x ∈ φ.source ∧ φ x 0 = 0 ∧ ‖φ x‖ ≤ 1 := fun x =>
    mem_symm_image_iff hball (P := fun r => r ≤ 1) (fun r hr => by linarith)
  -- the chart annulus is connected and lies in the sphere minus the closed disc
  have hAsub : {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} ⊆ φ.target :=
    fun y hy => hball (mem_closedBall_zero_iff.2 hy.2.2.le)
  have hA : IsPreconnected (φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2}) :=
    isPreconnected_annulus.image _ (φ.continuousOn_symm.mono hAsub)
  have hAG : φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} ⊆
      S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} := by
    intro x hx
    refine ⟨symm_image_subset hball hS (P := fun r => 1 < r ∧ r < 2) (fun r hr => hr.2.le) hx, ?_⟩
    rw [hmemD]
    rintro ⟨-, -, hle⟩
    have := ((hmemA x).1 hx).2.2.1
    linarith
  -- the sphere minus the closed disc is connected
  have hG : IsPreconnected (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1}) := by
    intro U V hU hV hcov ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
    by_contra hne
    by_cases hAV : (φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} ∩ V).Nonempty
    · by_cases hAU : (φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} ∩ U).Nonempty
      · obtain ⟨x, hxA, hxUV⟩ := hA U V hU hV (hAG.trans hcov) hAU hAV
        exact hne ⟨x, hAG hxA, hxUV⟩
      · have hAV' : φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} ⊆ V := by
          intro x hx
          rcases hcov (hAG hx) with h | h
          · exact absurd ⟨x, hx, h⟩ hAU
          · exact h
        refine not_separated_of_annulus_subset hball hS hSc hV hU
          (by rwa [union_comm]) hAV' ha haU ?_
        rwa [inter_comm V U]
    · have hAU' : φ.symm '' {y | y 0 = 0 ∧ 1 < ‖y‖ ∧ ‖y‖ < 2} ⊆ U := by
        intro x hx
        rcases hcov (hAG hx) with h | h
        · exact h
        · exact absurd ⟨x, hx, h⟩ hAV
      exact not_separated_of_annulus_subset hball hS hSc hU hV hcov hAU' hb hbV hne
  have hsub : S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} ⊆ S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1} := by
    rintro x ⟨hxS, hxD⟩
    refine ⟨hxS, fun hx => hxD ?_⟩
    obtain ⟨y, ⟨hy0, hy1⟩, rfl⟩ := hx
    exact ⟨y, ⟨hy0, hy1.le⟩, rfl⟩
  have hne : (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}).Nonempty := by
    refine ⟨φ.symm ((3 / 2 : ℝ) • yzCircle 0), hsub (hAG (mem_image_of_mem _ ⟨?_, ?_, ?_⟩))⟩
    · simp [yzCircle_apply_zero]
    · rw [norm_smul, norm_yzCircle]; norm_num
    · rw [norm_smul, norm_yzCircle]; norm_num
  refine ⟨hne, hG.subset_closure hsub ?_⟩
  -- a point of the chart circle is a limit of points of the chart annulus
  intro x hx
  by_cases hxD : x ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1}
  · obtain ⟨hxs, hx0, hle⟩ := (hmemD x).1 hxD
    have hx1 : ‖φ x‖ = 1 := le_antisymm hle (((mem_punctured_iff hball hS).1 hx).2 hxs)
    have hxt : φ x ∈ φ.target := φ.map_source hxs
    have hlim : Filter.Tendsto (fun r : ℝ => φ.symm (r • φ x)) (𝓝[>] (1 : ℝ)) (𝓝 x) := by
      have h1 : Filter.Tendsto (fun r : ℝ => r • φ x) (𝓝[>] (1 : ℝ)) (𝓝 (φ x)) := by
        have : Filter.Tendsto (fun r : ℝ => r • φ x) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) • φ x)) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      have h2 := (φ.continuousAt_symm hxt).tendsto.comp h1
      rwa [φ.left_inv hxs] at h2
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with r hr
    refine hAG (mem_image_of_mem _ ⟨by simp [hx0], ?_, ?_⟩) <;>
      rw [norm_smul, hx1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1])]
    · exact hr.1
    · exact hr.2
  · exact subset_closure ⟨hx.1, hxD⟩

/-- The sphere minus the open chart disc is a two-sided spanning surface of the chart circle. -/
theorem isOrientedSpan_punctured {S : Set (EuclideanSpace ℝ (Fin 3))} (hSph : IsSmoothSphere S)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0})
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t : ℝ, K₀ 0 t = φ.symm (yzCircle t))
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal S ν) :
    IsOrientedSpan K₀ (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) ν := by
  have hsp : IsSpanning K₀.carrier (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) := by
    rw [carrier_eq hK]
    exact ⟨isCompact_punctured hball hS hSph.isCompact,
      isConnected_punctured hball hS hSph.isConnected.isPreconnected,
      fun p hp => isSurfaceAt_punctured hball (hSph.isSurfaceAt hp.1.1) hp.1 hp.2,
      fun p hp => isSurfaceWithEdgeAt_punctured hφ hball hS hp,
      ν, hν.mono sdiff_subset⟩
  exact hsp.isOrientedSpan (hν.mono sdiff_subset)

/-! ### Genus zero -/

/-- The point `(0, re z, im z)` of the unit circle of the plane `y₀ = 0`. -/
def circlePoint (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[0, (z : ℂ).re, (z : ℂ).im]

/-- The point of the circle at the angle `t`. -/
theorem circlePoint_exp (t : ℝ) : circlePoint (Circle.exp t) = yzCircle t := by
  ext i
  fin_cases i
  · rfl
  · show ((Circle.exp t : Circle) : ℂ).re = Real.cos t
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · show ((Circle.exp t : Circle) : ℂ).im = Real.sin t
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The points of the circle have norm one. -/
theorem norm_circlePoint (z : Circle) : ‖circlePoint z‖ = 1 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [circlePoint_exp, norm_yzCircle]

theorem circlePoint_apply_zero (z : Circle) : circlePoint z 0 = 0 := rfl

/-- The parametrisation of the circle of the plane `y₀ = 0` by the circle is continuous. -/
theorem continuous_circlePoint : Continuous circlePoint := by
  have h : Continuous fun z : Circle =>
      (WithLp.toLp 2 ![0, (z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  exact h

/-- The parametrisation of the circle of the plane `y₀ = 0` by the circle is injective. -/
theorem circlePoint_injective : Function.Injective circlePoint := by
  intro z w h
  have h1 : (z : ℂ).re = (w : ℂ).re := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (z : ℂ).im = (w : ℂ).im := congrFun (congrArg WithLp.ofLp h) 2
  exact Circle.ext (Complex.ext h1 h2)

/-- A point of norm one of the plane `y₀ = 0` is a point of the circle. -/
theorem exists_eq_circlePoint {y : EuclideanSpace ℝ (Fin 3)} (h0 : y 0 = 0) (h1 : ‖y‖ = 1) :
    ∃ z : Circle, circlePoint z = y := by
  obtain ⟨t, rfl⟩ := exists_eq_yzCircle h0 h1
  exact ⟨Circle.exp t, circlePoint_exp t⟩

/-- The group of classes of maps to the circle of the sphere minus the open chart disc has rank
at most one: a class with degree zero along the chart circle extends over the closed chart disc
to a class of the sphere, and the classes of the sphere are torsion. -/
theorem finrank_H1_punctured_le_one (hSph : IsSmoothSphere S)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0})
    [Module.Finite ℤ (Bruschlinsky.H1 ↥(S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}))] :
    Module.finrank ℤ (Bruschlinsky.H1 ↥(S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1})) ≤ 1 := by
  have hmemD : ∀ x, x ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} ↔
      x ∈ φ.source ∧ φ x 0 = 0 ∧ ‖φ x‖ ≤ 1 := fun x =>
    mem_symm_image_iff hball (P := fun r => r ≤ 1) (fun r hr => by linarith)
  have hDS : φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} ⊆ S :=
    symm_image_subset hball hS (P := fun r => r ≤ 1) (fun r hr => by linarith)
  have htgt : ∀ z : Circle, circlePoint z ∈ φ.target := fun z =>
    hball (by rw [mem_closedBall_zero_iff, norm_circlePoint]; norm_num)
  have hcont : Continuous fun z : Circle => φ.symm (circlePoint z) :=
    φ.continuousOn_symm.comp_continuous continuous_circlePoint htgt
  have hcD : ∀ z : Circle, φ.symm (circlePoint z) ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1} := fun z =>
    mem_image_of_mem _ ⟨circlePoint_apply_zero z, (norm_circlePoint z).le⟩
  have hcF : ∀ z : Circle,
      φ.symm (circlePoint z) ∈ S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1} := fun z =>
    (mem_punctured_iff hball hS).2 ⟨hDS (hcD z), fun _ => by
      rw [φ.right_inv (htgt z), norm_circlePoint]⟩
  have : CompactSpace ↥(S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) :=
    isCompact_iff_compactSpace.1 (isCompact_punctured hball hS hSph.isCompact)
  have : CompactSpace ↥(φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1}) :=
    isCompact_iff_compactSpace.1 (hSph.isCompact.of_isClosed_subset (isClosed_closedDisc hball) hDS)
  -- the sphere is glued from the punctured sphere and the closed disc along the chart circle
  let a : C(↥(S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}), ↥S) :=
    ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  let b : C(↥(φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1}), ↥S) :=
    ⟨Set.inclusion hDS, continuous_inclusion _⟩
  let n : Unit → C(Circle, ↥(S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1})) := fun _ =>
    ⟨fun z => ⟨φ.symm (circlePoint z), hcF z⟩, hcont.subtype_mk _⟩
  let n' : Unit → C(Circle, ↥(φ.symm '' {y | y 0 = 0 ∧ ‖y‖ ≤ 1})) := fun _ =>
    ⟨fun z => ⟨φ.symm (circlePoint z), hcD z⟩, hcont.subtype_mk _⟩
  have hglue : Bruschlinsky.IsCircleGluing a b n n' := by
    refine ⟨Set.inclusion_injective sdiff_subset, Set.inclusion_injective hDS, fun y => ?_,
      fun e z => rfl,
      fun p q hpq => ?_, ?_⟩
    · by_cases hy : (y : EuclideanSpace ℝ (Fin 3)) ∈ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}
      · refine Or.inr ⟨⟨y, ?_⟩, Subtype.ext rfl⟩
        obtain ⟨y', ⟨hy0, hy1⟩, hy'⟩ := hy
        exact ⟨y', ⟨hy0, hy1.le⟩, hy'⟩
      · exact Or.inl ⟨⟨y, y.2, hy⟩, Subtype.ext rfl⟩
    · have hpq' : (p : EuclideanSpace ℝ (Fin 3)) = q := congrArg Subtype.val hpq
      obtain ⟨hqs, hq0, hq1⟩ := (hmemD q).1 q.2
      have hp1 : 1 ≤ ‖φ (p : EuclideanSpace ℝ (Fin 3))‖ :=
        ((mem_punctured_iff hball hS).1 p.2).2 (hpq' ▸ hqs)
      rw [hpq'] at hp1
      obtain ⟨z, hz⟩ := exists_eq_circlePoint hq0 (le_antisymm hq1 hp1)
      refine ⟨(), z, Subtype.ext ?_, Subtype.ext ?_⟩
      · show φ.symm (circlePoint z) = p
        rw [hz, φ.left_inv hqs, hpq']
      · show φ.symm (circlePoint z) = q
        rw [hz, φ.left_inv hqs]
    · rintro ⟨e, z⟩ ⟨e', z'⟩ h
      have h1 : φ.symm (circlePoint z) = φ.symm (circlePoint z') := congrArg Subtype.val h
      have h2 := circlePoint_injective (φ.symm.injOn (htgt z) (htgt z') h1)
      rw [h2]
  -- the classes with degree zero along the chart circle are torsion
  have htors : ∀ α : LinearMap.ker (Bruschlinsky.degree (n ())),
      ∃ m : ℤ, m ≠ 0 ∧ m • α = 0 := by
    rintro ⟨α, hα⟩
    obtain ⟨γ, hγ, -⟩ := hglue.exists_pullback_eq α 0 (fun e => by
      rw [map_zero]
      exact LinearMap.mem_ker.1 hα)
    have := hSph.finite
    obtain ⟨m, hm, hmγ⟩ := Module.finrank_eq_zero_iff.1 hSph.finrank_eq_zero γ
    refine ⟨m, hm, Subtype.ext ?_⟩
    show m • α = 0
    rw [← hγ, ← map_smul, hmγ, map_zero]
  have hker : Module.finrank ℤ (LinearMap.ker (Bruschlinsky.degree (n ()))) = 0 :=
    Module.finrank_eq_zero_iff.2 htors
  have hq := (LinearMap.ker (Bruschlinsky.degree (n ()))).finrank_quotient_add_finrank
  have hr : Module.finrank ℤ
      (Bruschlinsky.H1 ↥(S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) ⧸
        LinearMap.ker (Bruschlinsky.degree (n ()))) ≤ 1 := by
    rw [(Bruschlinsky.degree (n ())).quotKerEquivRange.finrank_eq]
    calc Module.finrank ℤ (LinearMap.range (Bruschlinsky.degree (n ())))
        ≤ Module.finrank ℤ ℤ := Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℤ
  omega

end Chart

end SpherePuncture

/-- **The punctured sphere.**  A smooth sphere `S` of `ℝ³` has a chart `φ` of `ℝ³`, with the
closed ball of radius `2` in its range, which carries `S` onto the plane `y₀ = 0`, such that the
chart circle `t ↦ φ⁻¹ (0, cos t, sin t)` is a knot `K₀` and the sphere minus the open chart disc
is a two-sided spanning surface of `K₀` of genus zero. -/
theorem IsSmoothSphere.exists_puncture {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) :
    ∃ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0} ∧
      (∀ t : ℝ, K₀ 0 t = φ.symm !₂[0, Real.cos t, Real.sin t]) ∧
      IsOrientedSpan K₀ (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) ν ∧
      Surface.IsOfType ↥(S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) 0 1 0 := by
  obtain ⟨φ, hφ, hball, hφS⟩ := SpherePuncture.exists_chart hS
  obtain ⟨K₀, hK⟩ := SpherePuncture.exists_link hφ hball
  obtain ⟨ν, hν⟩ := hS.exists_isUnitNormal
  have hspan := SpherePuncture.isOrientedSpan_punctured hS hφ hball hφS hK hν
  obtain ⟨g, hg, hfin, hrank⟩ := hspan.exists_isOfType
  have hle := SpherePuncture.finrank_H1_punctured_le_one hS hball hφS
  have hg0 : g = 0 := by omega
  subst hg0
  exact ⟨φ, K₀, ν, hφ, hball, hφS, hK, hspan, hg⟩

end Knot
