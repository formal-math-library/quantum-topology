/-
Coordinates of the closure of a knot in the plane.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.SingularDetection.ClosureCurve
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.PlaneRegions
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.TubeCharts

/-!
# The torus part of the closure of a knot

The closure of a knot is the union of the complement of the tube and of a piece of the 3-torus.  A
point of the torus whose last coordinates are `a` and `exp (i π v)` has the place `exp (-m v) a` in
the plane.

## Main definitions and results

* `SingularDetection.planeDomain`: the places of the points of the piece.
* `SingularDetection.closurePlanePoint`, `SingularDetection.outerPoint`: the points of the closure
  at these places and at the points of the complement.
* `SingularDetection.outerPoint_meridianPoint`: both descriptions on the shell of the tube.
* `SingularDetection.isSolidChart_closurePlanePoint`: the places preserve orientation.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Set Filter Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

/-- The point of the 3-torus over `p` with place `η` in the plane. -/
def torusPlanePoint (m : ℝ) (p : Circle) (η : ℂ) : T3 :=
  torusPoint p (phase η) (Circle.exp (-(π * (Real.log ‖η‖ / m))))

/-- The angles of the point with place `exp χ` in the plane, up to a factor. -/
def torusAngles {m : ℝ} (hm : m ≠ 0) : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1 / (2 * π), q.2.im / (2 * π), -(q.2.re / (2 * m))]
      map_add' := fun q q' => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun c q => by ext k; fin_cases k <;> simp <;> ring
      invFun := fun x => (2 * π * x 0, ⟨-(2 * m * x 2), 2 * π * x 1⟩)
      left_inv := fun q => by
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> field_simp
      right_inv := fun x => by
        ext k
        fin_cases k <;> simp [field] }

/-- The point with place `exp χ` in the plane. -/
theorem torusPlanePoint_exp {m : ℝ} (hm : m ≠ 0) (q : ℝ × ℂ) :
    torusPlanePoint m (Circle.exp q.1) (Complex.exp q.2) =
      Manifold.FlatTorus.proj (torusAngles hm q) := by
  have h1 : phase (Complex.exp q.2) = Circle.exp q.2.im := by
    rw [← Complex.re_add_im q.2, Complex.exp_add, ← Complex.ofReal_exp, ← Circle.coe_exp,
      phase_ofReal_mul (Real.exp_pos _)]
    simp
  have h2 : Real.log ‖Complex.exp q.2‖ = q.2.re := by rw [Complex.norm_exp, Real.log_exp]
  refine (Manifold.FlatTorus.piCircle.toEquiv.symm_apply_eq).2 (funext fun k => ?_)
  refine Eq.trans ?_ (Manifold.FlatTorus.piCircle_proj (torusAngles hm q) k).symm
  rw [h1, h2]
  fin_cases k
  · exact congrArg Circle.exp (mul_div_cancel₀ _ (by positivity)).symm
  · exact congrArg Circle.exp (mul_div_cancel₀ _ (by positivity)).symm
  · refine congrArg Circle.exp ?_
    show _ = 2 * π * -(q.2.re / (2 * m))
    field_simp

/-- The place in the plane gives local coordinates on the 3-torus. -/
theorem isLocalDiffeomorphAt_torusPlanePoint {m : ℝ} (hm : m ≠ 0) (s : ℝ) {η : ℂ} (hη : η ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun q : ℝ × ℂ => torusPlanePoint m (Circle.exp q.1) q.2) (s, η) := by
  obtain ⟨z, rfl⟩ : ∃ z, Complex.exp z = η := ⟨_, Complex.exp_log hη⟩
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id Complex.exp) (w := (s, z))
    ((preserves_prodMap_exp (s, z)).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (.of_forall fun q => contDiff_prodMap_exp.contMDiff.contMDiffAt)) ?_
  rw [show (fun q : ℝ × ℂ => torusPlanePoint m (Circle.exp q.1) q.2) ∘ Prod.map id Complex.exp =
    Manifold.FlatTorus.proj ∘ torusAngles hm from funext (torusPlanePoint_exp hm)]
  exact IsLocalDiffeomorphAt.comp _ _ ((torusAngles hm).toDiffeomorph.isLocalDiffeomorph _)
    (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _)

/-- Whether a point of the 3-torus is taken out does not depend on its first coordinate, and remains
false as the second coordinate moves away from `1`. -/
theorem torusPoint_mem_piece {p q b : Circle} {t u : ℝ} (hu : |u| ≤ |t|) (ht : |t| ≤ π)
    (h : torusPoint p (Circle.exp u) b ∈ piece) : torusPoint q (Circle.exp t) b ∈ piece := by
  rintro ⟨⟨r, z⟩, ⟨-, hz1, hz2, hz3⟩, e⟩
  have h1 := congrArg (fun y => (torusCoord 1 y : ℂ).re) e
  have h2 := congrArg (torusCoord 2) e
  simp only [squareInTorus, torusCoord_one, torusCoord_two, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re] at h1 h2
  have hz : |z.re| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 hz1
  have h3 : π / 2 * |z.re| = |t| := by
    rw [← Real.cos_abs, ← Real.cos_abs t, abs_mul, abs_of_pos (half_pos pi_pos)] at h1
    exact Real.injOn_cos ⟨by positivity, by nlinarith [pi_pos]⟩ ⟨abs_nonneg t, ht⟩ h1
  have h4 : (2 * u / π) ^ 2 ≤ z.re ^ 2 := by
    rw [sq_le_sq, abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos, abs_mul, abs_two]
    linarith
  refine h ⟨(p, ⟨2 * u / π, z.im⟩), ⟨trivial, h4.trans hz1, hz2, ?_⟩, ?_⟩
  · refine le_trans ?_ hz3
    simp only [squareLevel]
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hz2)]
  · show torusPoint p (Circle.exp (π / 2 * (2 * u / π))) (Circle.exp (π * z.im)) = _
    rw [h2]
    congr 2
    field_simp

/-- The places in the plane of the points that are not taken out. -/
def planeDomain (m : ℝ) : Set ℂ := {η | η ≠ 0 ∧ torusPlanePoint m 1 η ∈ piece}

/-- They form an open set. -/
theorem isOpen_planeDomain {m : ℝ} (hm : m ≠ 0) : IsOpen (planeDomain m) := by
  rw [isOpen_iff_mem_nhds]
  rintro η ⟨h0, h1⟩
  have h2 : ContinuousAt (torusPlanePoint m 1) η := by
    have h3 := (isLocalDiffeomorphAt_torusPlanePoint hm 0 h0).contMDiffAt.continuousAt
    have h4 : torusPlanePoint m 1 = (fun q : ℝ × ℂ => torusPlanePoint m (Circle.exp q.1) q.2) ∘
        fun η => ((0 : ℝ), η) := funext fun η => by simp
    rw [h4]
    exact ContinuousAt.comp h3 (Continuous.prodMk_right (0 : ℝ)).continuousAt
  filter_upwards [isOpen_compl_singleton.mem_nhds h0, h2 (piece.isOpen.mem_nhds h1)] with z hz hz'
  exact ⟨hz, hz'⟩

/-- The place of a point that is not taken out may be turned away from `1`. -/
theorem mem_planeDomain {m r : ℝ} (hr : 0 < r) {t u : ℝ} (hu : |u| ≤ |t|) (ht : |t| ≤ π)
    (h : (r : ℂ) * Circle.exp u ∈ planeDomain m) : (r : ℂ) * Circle.exp t ∈ planeDomain m := by
  have h1 (t : ℝ) : torusPlanePoint m 1 ((r : ℂ) * Circle.exp t) =
      torusPoint 1 (Circle.exp t) (Circle.exp (-(π * (Real.log r / m)))) := by
    rw [torusPlanePoint, phase_ofReal_mul hr, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _), ?_⟩
  rw [h1]
  exact torusPoint_mem_piece hu ht (h1 u ▸ h.2)

/-- They form a connected set. -/
theorem isPreconnected_planeDomain (m : ℝ) : IsPreconnected (planeDomain m) := by
  have hcirc (r : ℝ) (S : Set ℝ) (hS : IsPreconnected S) :
      IsPreconnected ((fun t : ℝ => (r : ℂ) * Circle.exp t) '' S) :=
    hS.image _ (by fun_prop)
  have hray : IsPreconnected ((fun r : ℝ => (r : ℂ) * Circle.exp π) '' Ioi 0) :=
    isPreconnected_Ioi.image _ (by fun_prop)
  have hneg (r : ℝ) (hr : 0 < r) : (r : ℂ) * Circle.exp π ∈ planeDomain m := by
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _),
      mem_piece_of_re_nonpos ?_⟩
    rw [torusPlanePoint, torusCoord_one, phase_ofReal_mul hr]
    simp
  refine isPreconnected_of_forall ((1 : ℝ) * Circle.exp π) fun η hη => ?_
  have hr : 0 < ‖η‖ := norm_pos_iff.2 hη.1
  have he : (‖η‖ : ℂ) * Circle.exp (Complex.arg η) = η := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨S, hS, h1, h2, h3⟩ : ∃ S : Set ℝ, IsPreconnected S ∧ Complex.arg η ∈ S ∧
      (∀ t ∈ S, |Complex.arg η| ≤ |t| ∧ |t| ≤ π) ∧ ∃ t ∈ S, Circle.exp t = Circle.exp π := by
    rcases le_total 0 (Complex.arg η) with h | h
    · refine ⟨Icc (Complex.arg η) π, isPreconnected_Icc, ⟨le_rfl, Complex.arg_le_pi η⟩,
        fun t ht => ?_, π, ⟨Complex.arg_le_pi η, le_rfl⟩, rfl⟩
      rw [abs_of_nonneg h, abs_of_nonneg (h.trans ht.1)]
      exact ht
    · refine ⟨Icc (-π) (Complex.arg η), isPreconnected_Icc, ⟨(Complex.neg_pi_lt_arg η).le, le_rfl⟩,
        fun t ht => ?_, -π, ⟨le_rfl, (Complex.neg_pi_lt_arg η).le⟩,
        Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩⟩
      rw [abs_of_nonpos h, abs_of_nonpos (ht.2.trans h)]
      exact ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  obtain ⟨t, ht, h4⟩ := h3
  refine ⟨_, union_subset (image_subset_iff.2 fun r hr => hneg r hr) (image_subset_iff.2
    fun t ht => mem_planeDomain hr (h2 t ht).1 (h2 t ht).2 (he.symm ▸ hη)),
    Or.inl ⟨1, mem_Ioi.2 one_pos, rfl⟩, Or.inr ⟨_, h1, he⟩,
    hray.union _ ⟨_, hr, rfl⟩ ⟨t, ht, congrArg (fun z : Circle => (‖η‖ : ℂ) * z) h4⟩ (hcirc _ S hS)⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)

/-- The point of the closure over `p` with place `η` in the plane. -/
def closurePlanePoint (m : ℝ) (p : Circle) (η : ℂ) : Closed T :=
  closurePoint T p (phase η) (Circle.exp (-(π * (Real.log ‖η‖ / m))))

/-- The first coordinate does not matter. -/
theorem torusPlanePoint_mem_piece {m : ℝ} (p : Circle) {η : ℂ} (h : η ∈ planeDomain m) :
    torusPlanePoint m p η ∈ piece :=
  torusPoint_mem_piece le_rfl (abs_le.2 ⟨(Complex.neg_pi_lt_arg η).le, Complex.arg_le_pi η⟩) h.2

/-- The point of the closure, if it is not taken out. -/
theorem closurePlanePoint_eq {m : ℝ} (p : Circle) {η : ℂ} (h : η ∈ planeDomain m) :
    closurePlanePoint T m p η = (gluing T).inr ⟨_, torusPlanePoint_mem_piece p h⟩ :=
  closurePoint_of_mem T _

/-- The place in the plane gives local coordinates on the closure. -/
theorem isLocalDiffeomorphAt_closurePlanePoint {m : ℝ} (hm : m ≠ 0) (s : ℝ) {η : ℂ}
    (hη : η ∈ planeDomain m) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun q : ℝ × ℂ => closurePlanePoint T m (Circle.exp q.1) q.2) (s, η) := by
  classical
  let f : ℝ × ℂ → piece := fun q => if h : q.2 ∈ planeDomain m then
    ⟨_, torusPlanePoint_mem_piece (Circle.exp q.1) h⟩ else basePiece
  have hf (q : ℝ × ℂ) (hq : q.2 ∈ planeDomain m) :
      f q = ⟨_, torusPlanePoint_mem_piece (Circle.exp q.1) hq⟩ := dif_pos hq
  have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, η), q.2 ∈ planeDomain m :=
    continuous_snd.continuousAt.eventually ((isOpen_planeDomain hm).mem_nhds hη)
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f (s, η) := by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val piece _)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorphAt_torusPlanePoint hm s hη.1) ?_)
    filter_upwards [hev] with q hq
    exact (congrArg Subtype.val (hf q hq)).symm
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _ h1
    ((gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T) _)) ?_
  filter_upwards [hev] with q hq
  exact (congrArg _ (hf q hq)).trans (closurePlanePoint_eq T _ hq).symm

/-- The point of the closure at a point of the complement of the closed tube. -/
def outerPoint (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Closed T :=
  open Classical in (gluing T).inl (if h : y ∈ exteriorInterior T then ⟨y, h⟩ else basePoint T)

variable {T}

/-- The point of the closure at a point of the complement. -/
theorem outerPoint_eq {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ exteriorInterior T) : outerPoint T y = (gluing T).inl ⟨y, hy⟩ :=
  congrArg _ (dif_pos hy)

/-- The complement of the closed tube lies in the closure as an oriented manifold. -/
theorem outerPoint_spec {o : Manifold.Orientation (𝓡 3) (Closed T)}
    (ho : ((Manifold.sphereOrientation 3).restrictOpens (exteriorInterior T)).Preserves o
      (gluing T).inl) {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ exteriorInterior T) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (outerPoint T) y ∧
      (Manifold.sphereOrientation 3).PreservesAt o (outerPoint T) y := by
  have he : outerPoint T ∘ Subtype.val = (gluing T).inl := funext fun y => outerPoint_eq y.2
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (outerPoint T) y :=
    Manifold.isLocalDiffeomorphAt_of_comp_right (w := (⟨y, hy⟩ : exteriorInterior T))
      (Manifold.isLocalDiffeomorph_subtype_val _ _)
      (he ▸ (gluing T).isLocalDiffeomorphAt_inl (isSmooth_gluing T) _)
  exact ⟨h1, Manifold.Orientation.PreservesAt.of_comp_right (w := (⟨y, hy⟩ : exteriorInterior T))
    ((Manifold.sphereOrientation 3).restrictOpens_preserves _ _) (he ▸ ho _)
    (h1.contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))⟩

/-- The norm and the direction of a point of the square in the plane. -/
theorem planePoint_eq_mul (m : ℝ) (z : ℂ) :
    planePoint m z = (rexp (-(m * z.im)) : ℂ) * Circle.exp (π / 2 * z.re) := by
  rw [planePoint, Complex.exp_add, Circle.coe_exp]
  push_cast
  rfl

/-- The square in the plane is the square in the 3-torus. -/
theorem torusPlanePoint_planePoint {m : ℝ} (hm : m ≠ 0) (p : Circle) (z : ℂ) :
    torusPlanePoint m p (planePoint m z) = squareInTorus p z := by
  rw [torusPlanePoint, norm_planePoint, Real.log_exp, planePoint_eq_mul,
    phase_ofReal_mul (Real.exp_pos _), squareInTorus]
  congr 2
  field_simp

/-- The radius of a point in its meridian coordinate. -/
theorem norm_disc_meridianPoint (p : Circle) (ξ : ℂ) : ‖((‖ξ‖⁻¹ : ℝ) : ℂ) * (p : ℂ)‖ = ‖ξ‖⁻¹ := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_inv, norm_norm]

/-- The points of the tube in the complement of its closure. -/
theorem meridianPoint_mem_exteriorInterior (p : Circle) {ξ : ℂ} (h0 : ξ ≠ 0) (h1 : ‖ξ‖ < 1) :
    meridianPoint T p ξ ∈ exteriorInterior T := by
  refine (apply_mem_exteriorInterior_iff T _ _).2 ?_
  rwa [norm_disc_meridianPoint, one_lt_inv₀ (norm_pos_iff.2 h0)]

/-- The shell of the tube in the closure. -/
theorem outerPoint_meridianPoint {m : ℝ} (hm : m ≠ 0) (p : Circle) {ξ : ℂ} (h1 : 1 / 2 < ‖ξ‖)
    (h2 : ‖ξ‖ < 1) : outerPoint T (meridianPoint T p ξ) =
      closurePlanePoint T m p (planePoint m (squarePoint (‖ξ‖ ^ 2) (ξ / (‖ξ‖ : ℂ)))) := by
  have hξ : 0 < ‖ξ‖ := by linarith
  have hw := norm_disc_meridianPoint p ξ
  have hw1 : 1 < ‖((‖ξ‖⁻¹ : ℝ) : ℂ) * (p : ℂ)‖ := by rwa [hw, one_lt_inv₀ hξ]
  have hw2 : ‖((‖ξ‖⁻¹ : ℝ) : ℂ) * (p : ℂ)‖ < 2 := by
    rw [hw, inv_lt_comm₀ hξ two_pos]
    linarith
  have hy := meridianPoint_mem_exteriorInterior (T := T) p (norm_pos_iff.1 hξ) h2
  have hU : (⟨_, hy⟩ : exteriorInterior T) ∈ shellBand T :=
    ⟨_, ⟨trivial, mem_ball_zero_iff.2 hw2⟩, rfl⟩
  have h3 : toTorus T (meridianPoint T p ξ) =
      torusPlanePoint m p (planePoint m (squarePoint (‖ξ‖ ^ 2) (ξ / (‖ξ‖ : ℂ)))) := by
    rw [torusPlanePoint_planePoint hm, meridianPoint, tubePoint, toTorus,
      GaugeAnalysis.KnotExterior.discCoord_apply, phase_ofReal_mul (inv_pos.2 hξ), (shell_data T).2, hw,
      inv_pow, inv_inv, ← coe_phase (norm_pos_iff.1 hξ)]
    rfl
  have h4 : toTorus T (meridianPoint T p ξ) ∈ piece := toTorus_mem_piece T hw1.le hw2
  have h5 : torusPoint p (phase (planePoint m (squarePoint (‖ξ‖ ^ 2) (ξ / (‖ξ‖ : ℂ))))) _ ∈ piece :=
    h3 ▸ h4
  rw [outerPoint_eq hy, ← (gluing T).inr_σ hU, closurePlanePoint, closurePoint_of_mem T h5]
  exact congrArg _ (Subtype.ext ((coe_toPiece T hw1.le hw2).trans h3))

/-- Near the unit circle the places off the core are those of points that are not taken out. -/
theorem mem_planeDomain_of_notMem {m : ℝ} (hm : 0 < m) {η : ℂ} (h0 : η ≠ 0)
    (h1 : |Real.log ‖η‖| < 3 / 2 * m) (h2 : η ∉ planePoint m '' core) : η ∈ planeDomain m := by
  refine ⟨h0, ?_⟩
  rintro ⟨⟨q, z⟩, ⟨-, hz⟩, e⟩
  refine h2 ⟨z, hz, ?_⟩
  have hz2 : z.im ^ 2 ≤ (1 / 2) ^ 2 := by
    have := hz.2.2
    simp only [squareLevel] at this
    nlinarith [mul_nonneg (sq_nonneg z.re) (sub_nonneg.2 hz.2.1)]
  have e1 := congrArg (torusCoord 1) e
  have e2 := congrArg (torusCoord 2) e
  simp only [squareInTorus, torusPlanePoint, torusCoord_one, torusCoord_two] at e1 e2
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e2
  have h3 : z.im = -(Real.log ‖η‖ / m) + 2 * k := mul_left_cancel₀ pi_ne_zero (hk.trans (by ring))
  have h4 : |Real.log ‖η‖ / m| < 3 / 2 := by
    rw [abs_div, abs_of_pos hm, div_lt_iff₀ hm]
    exact h1
  have h5 := abs_le.1 (abs_le_of_sq_le_sq hz2 (by norm_num))
  rw [abs_lt] at h4
  have hk1 : (k : ℝ) < 1 := by linarith [h4.2, h5.2]
  have hk2 : (-1 : ℝ) < k := by linarith [h4.1, h5.1]
  norm_cast at hk1 hk2
  obtain rfl : k = 0 := by omega
  have h6 : -(m * z.im) = Real.log ‖η‖ := by
    rw [h3]
    push_cast
    field_simp
    ring
  rw [planePoint_eq_mul, h6, Real.exp_log (norm_pos_iff.2 h0), e1, coe_phase h0,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]

/-- **The place in the plane gives oriented coordinates** on the closure. -/
theorem isSolidChart_closurePlanePoint (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {o : Manifold.Orientation (𝓡 3) (Closed T)}
    (ho : ((Manifold.sphereOrientation 3).restrictOpens (exteriorInterior T)).Preserves o
      (gluing T).inl) {m δ : ℝ} {G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} (hG : IsPlaneMap m δ G) :
    IsSolidChart o (closurePlanePoint T m) (planeDomain m) := by
  have hm := hG.pos.ne'
  let Q : ℝ × ℂ → Closed T := fun q => closurePlanePoint T m (Circle.exp q.1) q.2
  have hQ (q : ℝ × ℂ) (hq : q ∈ univ ×ˢ planeDomain m) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Q q :=
    isLocalDiffeomorphAt_closurePlanePoint T hm q.1 hq.2
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (by norm_num : (1 / 2 : ℝ) < 1)
    (lt_add_of_pos_right (1 / 2) hG.delta_pos))
  obtain ⟨ξ, h1, h2, h3⟩ : ∃ ξ : ℂ, 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 1 ∧ ‖ξ‖ < 1 / 2 + δ := by
    refine ⟨r, ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨hr, lt_min_iff.1 hr'⟩
  have h0 : ξ ≠ 0 := norm_pos_iff.1 (by linarith)
  have h4 : G ξ ∈ planeDomain m := by
    have h6 : (0 : ℝ) < ‖ξ‖ ^ 2 := by positivity
    have h7 : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith
    have h8 := circle_re_sq_add (phase ξ)
    rw [coe_phase h0] at h8
    obtain ⟨h9, h10, -⟩ := squarePoint_mem h6 h7 h8
    rw [hG.eq_planePoint ξ h1.le h3.le]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [torusPlanePoint_planePoint hm]
    refine squareInTorus_mem_piece _ h9 h10 ?_
    rw [squareLevel_squarePoint h6 h7 h8]
    nlinarith
  have h5 : solidOrientation.PreservesAt o Q (0, G ξ) := by
    let f : ℝ × ℂ → ℝ × ℂ := Prod.map id G
    let g : ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q =>
      meridianPoint T (Circle.exp q.1) q.2
    have hf : ContDiff ℝ ∞ f := contDiff_id.prodMap G.contMDiff.contDiff
    obtain ⟨h6, h7⟩ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g (0, ξ) ∧
        solidOrientation.PreservesAt (Manifold.sphereOrientation 3) g (0, ξ) :=
      isSolidChart_meridianPoint hT 0 ξ h0
    obtain ⟨h8, h9⟩ := outerPoint_spec ho
      (show g (0, ξ) ∈ exteriorInterior T from meridianPoint_mem_exteriorInterior _ h0 h2)
    have h10 : solidOrientation.PreservesAt solidOrientation f (0, ξ) :=
      preservesAt_prodMap (G.contMDiff.contDiff.differentiable (by simp) ξ) (hG.det_pos ξ)
    refine h10.of_comp_right (ψ := Q) ((h9.comp h7 (h8.contMDiffAt.mdifferentiableAt (by simp))
      (h6.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_)
      ((hQ _ ⟨trivial, h4⟩).contMDiffAt.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp))
    have hn : Continuous fun q : ℝ × ℂ => ‖q.2‖ := continuous_snd.norm
    filter_upwards [hn.continuousAt.eventually (Ioo_mem_nhds h1 (lt_min h2 h3))] with q hq
    show outerPoint T (meridianPoint T (Circle.exp q.1) q.2) =
      closurePlanePoint T m (Circle.exp q.1) (G q.2)
    rw [outerPoint_meridianPoint hm _ hq.1 (lt_min_iff.1 hq.2).1,
      hG.eq_planePoint _ hq.1.le (lt_min_iff.1 hq.2).2.le]
  exact fun s η hη => ⟨(hQ (s, η) ⟨trivial, hη⟩).contMDiffAt,
    h5.of_isPreconnected_of_isLocalDiffeomorphAt (by simp)
      (isPreconnected_univ.prod (isPreconnected_planeDomain m)) hQ ⟨trivial, h4⟩ ⟨trivial, hη⟩⟩

end FurtherProofs.SingularDetection
