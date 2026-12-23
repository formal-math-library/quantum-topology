/-
The product of the two-sphere and the circle as a parallelisable manifold over `ℝ³`.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# A global frame of `S² × S¹`

The product of the unit sphere of `ℝ³` and the circle is charted over `ℝ³` by the products of
the charts of the factors.  Punctured space covers it by `y ↦ (y / |y|, exp (i log |y|))`, and
the three constant fields of space, times half the distance to the origin, descend to a global
frame.  It gives the orientation in which the frame is positive.

## Main definitions

* `HeegaardFloer.SphereCircleModel.Space`: the product, charted over `ℝ³` by `chartedSpace`.
* `HeegaardFloer.SphereCircleModel.frame`: the descended frame.
* `HeegaardFloer.SphereCircleModel.orientation`: the orientation for which it is positive.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Bundle

noncomputable section

namespace HeegaardFloer

namespace SphereCircleModel

/-- The dimension of space, for the charts of its unit sphere. -/
theorem fact_finrank : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

/-- The product of the unit sphere of `ℝ³` and the circle. -/
abbrev Space : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle

/-- The product of the models of the two factors is `ℝ³`. -/
def modelEquiv : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

/-- A product chart followed by the linear identification with `ℝ³`. -/
def liftChart (c : OpenPartialHomeomorph Space
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))) :
    OpenPartialHomeomorph Space (EuclideanSpace ℝ (Fin 3)) :=
  c.transHomeomorph modelEquiv.toHomeomorph

/-- The charts over `ℝ³`. -/
@[reducible] def chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Space where
  atlas := liftChart ''
    atlas (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) Space
  chartAt x :=
    liftChart (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) x)
  mem_chart_source x :=
    mem_chart_source (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) x
  chart_mem_atlas x := mem_image_of_mem _
    (chart_mem_atlas (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) x)

attribute [local instance] chartedSpace

/-- The changes of coordinates are smooth. -/
theorem isManifold : IsManifold (𝓡 3) ∞ Space :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨c, hc, rfl⟩ := he
    obtain ⟨c', hc', rfl⟩ := he'
    have h := ((contDiffGroupoid ∞ ((𝓡 2).prod (𝓡 1))).compatible hc hc').1
    have h' := h.comp (modelEquiv.symm.contDiff.contDiffOn
      (s := modelEquiv.symm ⁻¹' (c.symm ≫ₕ c').source)) fun x hx => by simpa using hx
    refine (modelEquiv.contDiff.comp_contDiffOn h').congr (fun x _ => ?_) |>.mono ?_
    · simp [liftChart]
    · intro x hx
      simpa [liftChart] using hx.1

attribute [local instance] isManifold

/-- The identity is smooth from the charts over `ℝ³` to the product charts. -/
theorem contMDiff_toProd :
    ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ (fun p : Space => p) := by
  intro x
  refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
  have hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source := mem_chart_source _ x
  refine (modelEquiv.symm.contDiff.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) x] with z hz
  simp only [extChartAt, OpenPartialHomeomorph.extend, mfld_simps, Function.comp_apply] at hz ⊢
  exact (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) x).right_inv
    (by simpa [chartAt, ChartedSpace.chartAt, liftChart] using hz)

/-- The identity is smooth from the product charts to the charts over `ℝ³`. -/
theorem contMDiff_ofProd :
    ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (fun p : Space => p) := by
  intro x
  refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
  refine (modelEquiv.contDiff.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [extChartAt_target_mem_nhds (I := (𝓡 2).prod (𝓡 1)) x] with z hz
  simp only [extChartAt, OpenPartialHomeomorph.extend, mfld_simps, Function.comp_apply] at hz ⊢
  exact congrArg modelEquiv ((chartAt
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) x).right_inv
    (by simpa using hz))

/-- The point of the sphere is a smooth function of the point of the product. -/
theorem contMDiff_coe_fst : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    (fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3))) :=
  (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).comp
    (contMDiff_fst.comp contMDiff_toProd)

/-- The complex number of the point of the circle is a smooth function. -/
theorem contMDiff_coe_snd : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun p : Space => (p.2 : ℂ)) :=
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (contMDiff_snd.comp contMDiff_toProd)

/-- The point of space over `(q, s)`: the point of the sphere moved along the `j`-th axis. -/
def moved (j : Fin 3) (q : Space × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (q.1.1 : EuclideanSpace ℝ (Fin 3)) + (Real.sin q.2 / 2) • EuclideanSpace.single j (1 : ℝ)

/-- The moved point is near the sphere. -/
theorem norm_moved_mem (j : Fin 3) (q : Space × ℝ) :
    ‖moved j q‖ ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  have h1 : ‖(q.1.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 q.1.1.2
  have h2 : ‖(Real.sin q.2 / 2) • EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 / 2 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_div, abs_two]
    linarith [Real.abs_sin_le_one q.2]
  have h3 := norm_add_le (q.1.1 : EuclideanSpace ℝ (Fin 3))
    ((Real.sin q.2 / 2) • EuclideanSpace.single j (1 : ℝ))
  have h4 := norm_sub_le (moved j q) ((Real.sin q.2 / 2) • EuclideanSpace.single j (1 : ℝ))
  rw [show moved j q - (Real.sin q.2 / 2) • EuclideanSpace.single j (1 : ℝ) =
    (q.1.1 : EuclideanSpace ℝ (Fin 3)) from add_sub_cancel_right _ _, h1] at h4
  unfold moved at *
  constructor <;> linarith

/-- The moved point is not the origin. -/
theorem moved_ne_zero (j : Fin 3) (q : Space × ℝ) : moved j q ≠ 0 := fun h => by
  have := (norm_moved_mem j q).1
  rw [h, norm_zero] at this
  linarith

/-- The moved point depends smoothly on `(q, s)`. -/
theorem contMDiff_moved (j : Fin 3) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (moved j) :=
  (contMDiff_coe_fst.comp contMDiff_fst).add
    (((Real.contDiff_sin.div_const 2).smul contDiff_const).comp_contMDiff contMDiff_snd)

/-- The image in `S² × S¹` of the moved point, over the point of the circle of `q`. -/
def flow (j : Fin 3) (q : Space × ℝ) : Space :=
  (⟨‖moved j q‖⁻¹ • moved j q, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (moved_ne_zero j q))])⟩,
    q.1.2 * Circle.exp (Real.log ‖moved j q‖))

/-- The image depends smoothly on `(q, s)`. -/
theorem contMDiff_flow (j : Fin 3) : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) ∞ (flow j) := by
  have hn : ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 →
      ContDiffAt ℝ ∞ (fun y => ‖y‖⁻¹ • y) y ∧ ContDiffAt ℝ ∞ (fun y => Real.log ‖y‖) y :=
    fun y hy => ⟨((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id,
      (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hy)).comp y (contDiffAt_norm ℝ hy)⟩
  refine contMDiff_ofProd.comp (ContMDiff.prodMk (ContMDiff.codRestrict_sphere
    (fun q => (hn _ (moved_ne_zero j q)).1.comp_contMDiffAt (contMDiff_moved j q)) _) ?_)
  exact ((contMDiff_snd.comp contMDiff_toProd).comp contMDiff_fst).mul
    (contMDiff_circleExp.comp fun q =>
      (hn _ (moved_ne_zero j q)).2.comp_contMDiffAt (contMDiff_moved j q))

/-- Moving by zero does nothing. -/
theorem flow_zero (j : Fin 3) (p : Space) : flow j (p, 0) = p := by
  have hm : moved j (p, 0) = (p.1 : EuclideanSpace ℝ (Fin 3)) := by simp [moved]
  have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
  refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [flow, hm, h1]

/-- The `j`-th field: the velocity of the image at time zero. -/
def frame (j : Fin 3) (p : Space) : TangentSpace (𝓡 3) p :=
  mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) (flow j) (p, 0)
    ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))

/-- The fields are smooth. -/
theorem contMDiff_frame (j : Fin 3) : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    ∞ (fun p => (⟨p, frame j p⟩ : TangentBundle (𝓡 3) Space)) := by
  have hsec : ContMDiff (𝓡 3) (((𝓡 3).prod 𝓘(ℝ)).tangent) ∞ fun p : Space =>
      (⟨(p, (0 : ℝ)), ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))⟩ :
        TangentBundle ((𝓡 3).prod 𝓘(ℝ)) (Space × ℝ)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := Space))).prodMk
        (contMDiff_const (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ))))
  have h := ((contMDiff_flow j).contMDiff_tangentMap (m := ∞) (by simp)).comp hsec
  convert h using 1
  funext p
  exact Bundle.TotalSpace.ext (flow_zero j p).symm HEq.rfl

/-- A left inverse of the covering near `p`. -/
def developing (p q : Space) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp (Complex.log ((q.2 : ℂ) / (p.2 : ℂ))).im • (q.1 : EuclideanSpace ℝ (Fin 3))

/-- The left inverse is smooth near `p`. -/
theorem contMDiffAt_developing (p : Space) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (developing p) p := by
  have hd : ContDiffAt ℝ ∞ (fun z : ℂ => Real.exp (Complex.log (z / (p.2 : ℂ))).im)
      ((p.2 : ℂ)) := by
    have h1 : ContDiffAt ℝ ∞ Complex.log ((p.2 : ℂ) / (p.2 : ℂ)) := by
      rw [div_self (Circle.coe_ne_zero p.2)]
      exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.log (z / (p.2 : ℂ))) (p.2 : ℂ) :=
      ContDiffAt.comp (p.2 : ℂ) h1 (f := fun z : ℂ => z / (p.2 : ℂ))
        (contDiffAt_id.div_const _)
    have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (z / (p.2 : ℂ))).im) (p.2 : ℂ) :=
      Complex.imCLM.contDiff.contDiffAt.comp (p.2 : ℂ) h2
    exact Real.contDiff_exp.contDiffAt.comp (p.2 : ℂ) h3
  exact (hd.comp_contMDiffAt (f := fun q : Space => (q.2 : ℂ)) (contMDiff_coe_snd p)).smul
    (contMDiff_coe_fst p)

/-- The left inverse recovers the moved point. -/
theorem developing_flow (j : Fin 3) (p : Space) (s : ℝ) :
    developing p (flow j (p, s)) = moved j (p, s) := by
  have hpos : 0 < ‖moved j (p, s)‖ := norm_pos_iff.2 (moved_ne_zero j _)
  have hl : |Real.log ‖moved j (p, s)‖| ≤ 1 := by
    obtain ⟨ha, hb⟩ := norm_moved_mem j (p, s)
    rw [abs_le]
    constructor
    · have := Real.one_sub_inv_le_log_of_pos hpos
      have h2 : ‖moved j (p, s)‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hpos two_pos]
        linarith
      linarith
    · have := Real.log_le_sub_one_of_pos hpos
      linarith
  have hc : (((flow j (p, s)).2 : Circle) : ℂ) / (p.2 : ℂ) =
      Complex.exp ((Real.log ‖moved j (p, s)‖ : ℝ) * Complex.I) := by
    simp only [flow, Circle.coe_mul, Circle.coe_exp]
    rw [mul_div_cancel_left₀ _ (Circle.coe_ne_zero p.2)]
  rw [abs_le] at hl
  have him : (((Real.log ‖moved j (p, s)‖ : ℝ) : ℂ) * Complex.I).im =
      Real.log ‖moved j (p, s)‖ := by simp
  unfold developing
  rw [hc, Complex.log_exp (by rw [him]; linarith [Real.pi_gt_three])
    (by rw [him]; linarith [Real.pi_gt_three]), him, Real.exp_log hpos]
  simp [flow, smul_smul, mul_inv_cancel₀ hpos.ne']

/-- The left inverse carries the `j`-th field to half the `j`-th unit vector. -/
theorem mfderiv_developing_frame (j : Fin 3) (p : Space) :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing p) p (frame j p) =
      (1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ) := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing p) p :=
    (contMDiffAt_developing p).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) (flow j) (p, (0 : ℝ)) :=
    (contMDiff_flow j _).mdifferentiableAt (by simp)
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡 3).prod 𝓘(ℝ)) (fun s : ℝ => (p, s)) (0 : ℝ)
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
  have hfl : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun s : ℝ => flow j (p, s)) (0 : ℝ)
      ((mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) (flow j) (p, (0 : ℝ))).comp
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.id ℝ ℝ))) :=
    hf.hasMFDerivAt.comp (0 : ℝ) hγ
  have hd' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing p) (flow j (p, 0))
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing p) p) := by
    rw [flow_zero]
    exact hd.hasMFDerivAt
  have hc := (hd'.comp (0 : ℝ) hfl).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => (developing_flow j p s).symm :
      (fun s : ℝ => moved j (p, s)) =ᶠ[𝓝 0] developing p ∘ fun s : ℝ => flow j (p, s))
  have hm : HasDerivAt (fun s : ℝ => moved j (p, s))
      ((1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 := by
    have := (((Real.hasDerivAt_sin 0).div_const 2).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add (p.1 : EuclideanSpace ℝ (Fin 3))
    simpa [moved] using this
  have hcm := hasMFDerivAt_unique hc hm.hasFDerivAt.hasMFDerivAt
  have := congrArg (fun A => A (1 : ℝ)) hcm
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing p) p (frame j p) =
      (ContinuousLinearMap.toSpanSingleton ℝ ((1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ))) 1 :=
    this
  simpa using h2

/-- The fields are linearly independent. -/
theorem linearIndependent_frame (p : Space) : LinearIndependent ℝ fun j => frame j p := by
  refine LinearIndependent.of_comp
    (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing p) p).toLinearMap ?_
  have h : (⇑(mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing p) p).toLinearMap ∘
      fun j => frame j p) = fun j => (1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ) :=
    funext fun j => mfderiv_developing_frame j p
  rw [h]
  have hb := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.map'
    ((1 / 2 : ℝ) • LinearMap.id) (by
      rw [LinearMap.ker_eq_bot]
      exact fun a b hab => by simpa using hab)
  exact (linearIndependent_equiv' (Equiv.refl (Fin 3)) (funext fun j => by simp; rfl)).1 hb

/-- The fields form a smooth global frame. -/
theorem isLocalFrameOn_frame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ where
  linearIndependent {p} _ := linearIndependent_frame p
  generating {p} _ := by
    refine ((linearIndependent_frame p).span_eq_top_of_card_eq_finrank ?_).ge
    show Fintype.card (Fin 3) = finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp
  contMDiffOn j := (contMDiff_frame j).contMDiffOn

/-- The orientation in which the frame is positive. -/
def orientation : Manifold.Orientation (𝓡 3) Space where
  toFun p := ((isLocalFrameOn_frame.toBasisAt (mem_univ p)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation
  locally_const := Manifold.Orientation.eventually_map_frame_orientation
    finrank_euclideanSpace_fin (fun p => isLocalFrameOn_frame.toBasisAt (mem_univ p))
    fun j => ((contMDiff_frame j).continuous).congr fun p => by
      rw [IsLocalFrameOn.toBasisAt_coe]

end SphereCircleModel

end HeegaardFloer
