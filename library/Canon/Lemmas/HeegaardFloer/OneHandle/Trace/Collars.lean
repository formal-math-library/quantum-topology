/-
The collars of the two ends of the cobordism of a one-handle on the three-sphere.
-/
import Canon.Lemmas.HeegaardFloer.OneHandle.Trace.Frame
import Canon.Lemmas.HeegaardFloer.SphereCircleModel

/-!
# The collars of the cobordism

The collar of the three-sphere runs radially, the radius growing from `1/2` towards `3/4`; that of
`S² × S¹` runs radially in `ℝ³`, the radius falling from `1` towards `3/4`.

## Main definitions

* `FloerAnalysis.OneHandleTrace.inCollar`, `FloerAnalysis.OneHandleTrace.outCollar`: the collars.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)
open Manifold (halfLineCoord halfLineMk)
open FloerAnalysis.UnknotTrace (inRadius outRadius inRadius_mem outRadius_mem inVec norm_inVec
  contMDiff_inVec)

noncomputable section

namespace FloerAnalysis.OneHandleTrace

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-! ### Local diffeomorphisms -/

section Collar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- A map of `[0, ∞) × X` into the cobordism that takes `{0} × X` to the boundary is a local
diffeomorphism when it is an immersion. -/
theorem isLocalDiffeomorph_of_injective [IsManifold (𝓡 3) ∞ X]
    {f : EuclideanHalfSpace 1 × X → Trace} (hf : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ f)
    (hinj : ∀ p, Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) f p))
    (hbd : ∀ x, cut (f (halfLineMk 0, x)) = 0) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ f := by
  have hbij : ∀ p, Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) f p) := fun p => by
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) f p).toLinearMap
    exact ⟨hinj p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
      (by simp)).1 (hinj p)⟩
  rintro ⟨t, x⟩
  by_cases h : halfLineCoord t = 0
  · obtain rfl : t = halfLineMk 0 := Manifold.halfLine_ext (by simp [h])
    exact Manifold.isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary (m := 3)
      (W := Trace) hf x (hbij _)
      (Eventually.of_forall fun x' => (isBoundaryPoint_iff _).2 (hbd x'))
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
      (Eventually.of_forall fun q => hf q) (hbij _)
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have hb' : (t, x) ∈ ((𝓡∂ 1).prod (𝓡 3)).boundary (EuclideanHalfSpace 1 × X) := hb
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb'
    exact h ((Manifold.mem_boundary_euclideanHalfSpace_iff _).1 hb'.1)

/-- The coordinate of the half-line and an immersion of `X` together are an immersion. -/
theorem injective_mfderiv_halfLine_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : X → F} {p : EuclideanHalfSpace 1 × X} (hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) ι p.2)
    (hιd : Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι p.2)) :
    Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ × F)
      (fun q : EuclideanHalfSpace 1 × X => (halfLineCoord q.1, ι q.2)) p) := by
  refine UnknotTrace.injective_mfderiv_prodVec
    (Manifold.contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero) (fun v w h => ?_)
    hι hιd
  have h' := ((UnknotTrace.mfderiv_halfLineCoord p.1 v).symm.trans h).trans
    (UnknotTrace.mfderiv_halfLineCoord p.1 w)
  exact PiLp.ext fun i => by
    rw [Fin.fin_one_eq_zero i]
    exact h'

end Collar

/-! ### The incoming collar -/

/-- The collar of the three-sphere lies in the domain. -/
theorem chart_inVec_mem (p : EuclideanHalfSpace 1 × S3) : chart pos (inVec p) ∈ domain := by
  obtain ⟨h1, h2⟩ := inRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  have hsum := norm_sq_eq (inVec p)
  rw [norm_inVec] at hsum
  refine ⟨?_, ?_⟩
  · rw [outerFun_chart_pos, norm_inVec]
    exact mul_nonneg (by positivity) (by nlinarith)
  · rw [fib_chart]
    nlinarith [norm_nonneg (split (inVec p)).2, sq_nonneg (split (inVec p)).1]

/-- The collar of the incoming end. -/
def inCollar (p : EuclideanHalfSpace 1 × S3) : Trace := toTrace (chart pos (inVec p))

theorem val_inCollar (p : EuclideanHalfSpace 1 × S3) :
    (inCollar p : Ambient) = chart pos (inVec p) :=
  val_toTrace (chart_inVec_mem p)

/-- The incoming collar is smooth. -/
theorem contMDiff_inCollar : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ inCollar := fun p =>
  contMDiffAt_toTrace chart_inVec_mem ((contMDiff_chart pos _).comp p (contMDiff_inVec p))

/-- The point of the half-line and the point of the sphere, recovered from a point of the
collar. -/
def inInv (y : E4) : ℝ × E4 := (1 / (4 * (3 / 4 - ‖y‖)) - 1, ‖y‖⁻¹ • y)

theorem inInv_inVec (p : EuclideanHalfSpace 1 × S3) :
    inInv (inVec p) = (halfLineCoord p.1, p.2.1) := by
  have ht := Manifold.halfLineCoord_nonneg p.1
  have h1 : (0 : ℝ) < 1 + halfLineCoord p.1 := by linarith
  have hr := (inRadius_mem ht).1
  refine Prod.ext ?_ ?_
  · simp only [inInv, norm_inVec, inRadius]
    field_simp
    ring
  · simp only [inInv, norm_inVec]
    rw [inVec, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-- The cutting function vanishes on the bottom of the incoming collar. -/
theorem cut_inCollar_zero (x : S3) : cut (inCollar (halfLineMk 0, x)) = 0 := by
  rw [val_inCollar, cut, outerFun_chart_pos, norm_inVec]
  simp [inRadius]
  norm_num

/-- The incoming collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ inCollar := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine isLocalDiffeomorph_of_injective contMDiff_inCollar (fun p => ?_) cut_inCollar_zero
  have hr := inRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  have hy : ‖inVec p‖ ≠ 0 := by
    rw [norm_inVec]
    linarith [hr.1]
  have hn : DifferentiableAt ℝ (fun y : E4 => ‖y‖) (inVec p) :=
    (contDiffAt_norm ℝ (norm_ne_zero_iff.1 hy) (n := 1)).differentiableAt one_ne_zero
  refine injective_mfderiv_of_coords pos ((contMDiff_inCollar p).mdifferentiableAt (by simp))
    val_inCollar (P := inInv) ?_ inInv_inVec (injective_mfderiv_halfLine_prod
      (Manifold.mdifferentiableAt_coe_sphere (n := 3) p.2)
      (Manifold.injective_mfderiv_coe_sphere (m := 3) p.2))
  unfold inInv
  simp only [one_div]
  refine (((((differentiableAt_const _).sub hn).const_mul 4).inv ?_).sub_const 1).prodMk
    ((hn.inv hy).smul differentiableAt_id)
  rw [Pi.sub_apply, norm_inVec]
  linarith [hr.2]

/-- The incoming collar is injective. -/
theorem injective_inCollar : Function.Injective inCollar := fun p q h => by
  have h' := (inInv_inVec p).symm.trans ((congrArg inInv (injective_chart pos
    (by rw [← val_inCollar, h, val_inCollar]))).trans (inInv_inVec q))
  exact Prod.ext (Manifold.halfLine_ext (Prod.ext_iff.1 h').1) (Subtype.ext (Prod.ext_iff.1 h').2)

/-! ### The outgoing collar -/

/-- The embedding of `S² × S¹` in `ℝ³ × ℂ`. -/
def factorsVec (y : Space) : E3 × ℂ := (y.1.1, (y.2 : ℂ))

/-- The embedding of `S² × S¹` is smooth. -/
theorem mdifferentiableAt_factorsVec (y : Space) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3 × ℂ) factorsVec y :=
  (SphereCircleModel.contMDiff_coe_fst.prodMk_space SphereCircleModel.contMDiff_coe_snd
    y).mdifferentiableAt (by simp)

/-- The embedding of `S² × S¹` is an immersion. -/
theorem injective_mfderiv_factorsVec (y : Space) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) factorsVec y) := by
  have := finrank_real_complex_fact'
  have h1 : MDifferentiableAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) (fun p : Space => p) y :=
    (SphereCircleModel.contMDiff_toProd y).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (fun x : sphere (0 : E3) 1 => x.1) y.1 :=
    Manifold.mdifferentiableAt_coe_sphere (n := 2) y.1
  have h3 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle => (c : ℂ)) y.2 :=
    UnknotTrace.contMDiff_circleVal.mdifferentiableAt (by simp)
  have h := mfderiv_comp y ((h2.comp y mdifferentiableAt_fst).prodMk_space
    (h3.comp y mdifferentiableAt_snd) : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, E3 × ℂ)
      (fun p : sphere (0 : E3) 1 × Circle => (p.1.1, (p.2 : ℂ))) y) h1
  have h' : mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) factorsVec y = _ := h
  rw [h']
  exact (UnknotTrace.injective_mfderiv_prodVec h2
    (Manifold.injective_mfderiv_coe_sphere (m := 2) y.1) h3
    (injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) y.2)).comp
      (Manifold.bijective_mfderiv_of_leftInverse (g := fun p : Space => p) h1
        ((SphereCircleModel.contMDiff_ofProd y).mdifferentiableAt (by simp))
        (Eventually.of_forall fun _ => rfl) (by simp)).1

/-- The collar of `S² × S¹` in the ambient manifold. -/
def outPoint (p : EuclideanHalfSpace 1 × Space) : Ambient :=
  ambientDiffeo (p.2.2, outRadius (halfLineCoord p.1) • p.2.1.1)

@[simp] theorem fib_outPoint (p : EuclideanHalfSpace 1 × Space) :
    fib (outPoint p) = outRadius (halfLineCoord p.1) • p.2.1.1 := by
  simp [fib, outPoint]

@[simp] theorem circ_outPoint (p : EuclideanHalfSpace 1 × Space) :
    circ (outPoint p) = (p.2.2 : ℂ) := by
  simp [circ, outPoint]

/-- The length of the coordinate in `ℝ³` there. -/
theorem norm_fib_outPoint (p : EuclideanHalfSpace 1 × Space) :
    ‖fib (outPoint p)‖ = outRadius (halfLineCoord p.1) := by
  have h := (outRadius_mem (Manifold.halfLineCoord_nonneg p.1)).1
  rw [fib_outPoint, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]

/-- The collar of `S² × S¹` lies in the domain. -/
theorem outPoint_mem (p : EuclideanHalfSpace 1 × Space) : outPoint p ∈ domain := by
  obtain ⟨h1, h2⟩ := outRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  refine ⟨?_, by rw [norm_fib_outPoint]; exact h2⟩
  obtain ⟨hh, hh'⟩ := re_mem (outPoint p)
  unfold outerFun
  rw [norm_fib_outPoint]
  nlinarith [mul_nonneg (show 0 ≤ 1 - (circ (outPoint p)).re by linarith)
    (show 0 ≤ outRadius (halfLineCoord p.1) ^ 2 - 1 / 4 by nlinarith)]

/-- The collar of the outgoing end. -/
def outCollar (p : EuclideanHalfSpace 1 × Space) : Trace := toTrace (outPoint p)

theorem val_outCollar (p : EuclideanHalfSpace 1 × Space) : (outCollar p : Ambient) = outPoint p :=
  val_toTrace (outPoint_mem p)

/-- The collar of `S² × S¹` is smooth in the ambient manifold. -/
theorem contMDiff_outPoint : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) ∞ outPoint := by
  intro p
  have h := Manifold.halfLineCoord_nonneg p.1
  have hr : ContDiffAt ℝ ∞ outRadius (halfLineCoord p.1) :=
    contDiffAt_const.add (contDiffAt_const.div (contDiffAt_const.mul
      (contDiffAt_const.add contDiffAt_id)) (by positivity))
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 1) ∞
      fun p : EuclideanHalfSpace 1 × Space => p.2.2 :=
    contMDiff_snd.comp (SphereCircleModel.contMDiff_toProd.comp contMDiff_snd)
  have h2 : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞
      fun p : EuclideanHalfSpace 1 × Space => p.2.1.1 :=
    SphereCircleModel.contMDiff_coe_fst.comp contMDiff_snd
  exact (ambientDiffeo.contMDiff _).comp p ((h1 p).prodMk
    ((hr.contMDiffAt.comp p (UnknotTrace.contMDiff_halfLineCoord_fst p)).smul (h2 p)))

/-- The outgoing collar is smooth. -/
theorem contMDiff_outCollar : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ outCollar := fun p =>
  contMDiffAt_toTrace outPoint_mem (contMDiff_outPoint p)

/-- The point of the half-line and the point of `S² × S¹`, recovered from a point of the
collar. -/
def outInv (q : E3 × ℂ) : ℝ × (E3 × ℂ) := (1 / (4 * (‖q.1‖ - 3 / 4)) - 1, (‖q.1‖⁻¹ • q.1, q.2))

theorem outInv_outPoint (p : EuclideanHalfSpace 1 × Space) :
    outInv (fib (outPoint p), circ (outPoint p)) = (halfLineCoord p.1, factorsVec p.2) := by
  have ht := Manifold.halfLineCoord_nonneg p.1
  have h1 : (0 : ℝ) < 1 + halfLineCoord p.1 := by linarith
  have hr := (outRadius_mem ht).1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [outInv, norm_fib_outPoint, outRadius]
    field_simp
    ring
  · simp only [outInv, norm_fib_outPoint]
    rw [fib_outPoint, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    rfl
  · exact circ_outPoint p

/-- The cutting function vanishes on the bottom of the outgoing collar. -/
theorem cut_outCollar_zero (y : Space) : cut (outCollar (halfLineMk 0, y)) = 0 := by
  rw [val_outCollar, cut, norm_fib_outPoint]
  simp [outRadius]
  norm_num

/-- The outgoing collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_outCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ outCollar := by
  refine isLocalDiffeomorph_of_injective contMDiff_outCollar (fun p => ?_) cut_outCollar_zero
  have hr := outRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  have hy : ‖fib (outPoint p)‖ ≠ 0 := by
    rw [norm_fib_outPoint]
    linarith [hr.1]
  have hn : DifferentiableAt ℝ (fun q : E3 × ℂ => ‖q.1‖) (fib (outPoint p), circ (outPoint p)) :=
    ((contDiffAt_norm ℝ (norm_ne_zero_iff.1 hy) (n := 1)).differentiableAt one_ne_zero).comp
      (fib (outPoint p), circ (outPoint p)) differentiableAt_fst
  have hP : DifferentiableAt ℝ outInv (fib (outPoint p), circ (outPoint p)) := by
    unfold outInv
    simp only [one_div]
    refine ((((hn.sub_const _).const_mul 4).inv ?_).sub_const 1).prodMk
      (((hn.inv hy).smul differentiableAt_fst).prodMk differentiableAt_snd)
    show 4 * (‖fib (outPoint p)‖ - 3 / 4) ≠ 0
    rw [norm_fib_outPoint]
    linarith [hr.1]
  refine injective_mfderiv_of_val (L := fun q => outInv (fib q, circ q))
    ((contMDiff_outCollar p).mdifferentiableAt (by simp)) ?_ (fun q => ?_)
    (injective_mfderiv_halfLine_prod (mdifferentiableAt_factorsVec _)
      (injective_mfderiv_factorsVec _))
  · rw [val_outCollar]
    exact MDifferentiableAt.comp (g := outInv) (f := fun q => (fib q, circ q)) _
      hP.mdifferentiableAt
      ((contMDiff_fib.prodMk_space contMDiff_circ _).mdifferentiableAt (by simp))
  · rw [val_outCollar, outInv_outPoint]

/-- The outgoing collar is injective. -/
theorem injective_outCollar : Function.Injective outCollar := fun p q h => by
  have h' : outPoint p = outPoint q := by rw [← val_outCollar, h, val_outCollar]
  have e := (outInv_outPoint p).symm.trans
    ((congrArg (fun w => outInv (fib w, circ w)) h').trans (outInv_outPoint q))
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  exact Prod.ext (Manifold.halfLine_ext e1) (Prod.ext (Subtype.ext (Prod.ext_iff.1 e2).1)
    (Circle.ext (Prod.ext_iff.1 e2).2))

/-! ### The two collars together -/

/-- The two collars do not meet. -/
theorem disjoint_range_collars : Disjoint (range inCollar) (range outCollar) := by
  rw [Set.disjoint_left]
  rintro w ⟨p, rfl⟩ ⟨q, h⟩
  have h1 : outPoint q = chart pos (inVec p) := by rw [← val_outCollar, h, val_inCollar]
  have h2 := congrArg (fun w => ‖fib w‖) h1
  simp only [norm_fib_outPoint, fib_chart] at h2
  have hsum := norm_sq_eq (inVec p)
  rw [norm_inVec] at hsum
  have hr := inRadius_mem (Manifold.halfLineCoord_nonneg p.1)
  have hr' := outRadius_mem (Manifold.halfLineCoord_nonneg q.1)
  nlinarith [norm_nonneg (split (inVec p)).2, sq_nonneg (split (inVec p)).1, hr.1, hr.2, hr'.1]

/-- The boundary is the bottom of the two collars. -/
theorem boundary_eq_collars : (𝓡∂ 4).boundary Trace =
    inCollar '' {p | p.1.1 0 = 0} ∪ outCollar '' {p | p.1.1 0 = 0} := by
  ext w
  refine ⟨fun hw => ?_, ?_⟩
  · rcases mul_eq_zero.1 ((isBoundaryPoint_iff w).1 hw) with hg | hb
    · left
      have hcy := chart_chartInv pos (one_sub_re_ne_zero_of_outerFun_nonpos hg.le)
      rw [← hcy, outerFun_chart_pos] at hg
      have hS : ‖chartInv pos w.1‖ ^ 2 = 1 / 4 := by
        rcases mul_eq_zero.1 hg with h | h
        · exact absurd h (by positivity)
        · linarith
      have hn : ‖chartInv pos w.1‖ = 1 / 2 := by nlinarith [norm_nonneg (chartInv pos w.1)]
      refine ⟨(halfLineMk 0, ⟨(2 : ℝ) • chartInv pos w.1, ?_⟩), by simp [halfLineMk], ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, hn]
        norm_num
      · apply Subtype.ext
        rw [val_inCollar, inVec]
        simp only [Manifold.halfLineCoord_mk_of_nonneg le_rfl, smul_smul]
        rw [show inRadius 0 * 2 = 1 by norm_num [inRadius], one_smul, hcy]
    · right
      have hb1 : ‖fib w.1‖ = 1 := by nlinarith [norm_nonneg (fib w.1)]
      refine ⟨(halfLineMk 0, (⟨fib w.1, mem_sphere_zero_iff_norm.2 hb1⟩,
        (ambientDiffeo.symm w.1).1)), by simp [halfLineMk], Subtype.ext ?_⟩
      rw [val_outCollar, outPoint]
      simp only [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      rw [show outRadius 0 = 1 by norm_num [outRadius], one_smul]
      exact ambientDiffeo.apply_symm_apply _
  · rintro (⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, x⟩, ht, rfl⟩)
    all_goals
      obtain rfl : t = halfLineMk 0 := Manifold.halfLine_ext (by
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; exact ht)
    · exact (isBoundaryPoint_iff _).2 (cut_inCollar_zero x)
    · exact (isBoundaryPoint_iff _).2 (cut_outCollar_zero x)

end FloerAnalysis.OneHandleTrace
