/-
The linearised equation of a triangle read at the rotated points.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedRep
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotationChange
import Canon.Lemmas.FloerAnalysis.Orientation.OrbitShift
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Coordinates
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationChart
import Canon.Lemmas.HeegaardFloer.CauchyRiemann

/-!
# The linearised equation of a rotated triangle

A family rotated by the automorphism of the disk is read at the rotated points.  Along a
holomorphic triangle the representative read there, with the conjugate of the derivative on the
term of order zero, again has the linearised equation as its operator: the derivative of the
structure anticommutes with the structure, so the conjugate factor comes out in front of all three
terms.

## Main results

* `FloerTheory.RectangleSigns.isRotatedFamily_rotateFamily`: the rotated family is read at the
  rotated points.
* `FloerTheory.RectangleSigns.isTriangleLinearization_rotatedRep`: the rotated representative has
  the linearised equation as its operator.
-/

open Set Filter HeegaardFloer
open FloerAnalysis (cornerCoord cornerDeriv planeMul planeMul_apply complexStrip holoMap
  EndomorphismFamily TriangleClass familyInChart puncturedTriangle triangleModuli rotateFamily
  vertexShiftFun)
open FarFloer.Signs (rotateSection rotateSection_apply rotateSection_three rotationFactor
  mapsTo_cornerCoord cornerCoord_iterate_three triangleFieldOperator triangleWeight_pos)
open FarFloer.ContactIndependence (triangleStrip triangleSections triangleWeight scaleBy
  frameStructure triangleOperator IsOverTriangle IsTriangleLinearization
  mem_triangleStrip_of_mem_interior contDiffAt_frameInChart_triangle)
open scoped Manifold ContDiff Topology ComplexConjugate
open Complex (equivRealProdCLM)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The automorphism of the disk is the rotation of the coordinates of the strip. -/
theorem stripPoint_cornerCoord {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    stripPoint (cornerCoord p) = vertexShiftFun (stripPoint p) := by
  rw [FloerAnalysis.Orientation.stripPoint_eq_stripMap,
    FloerAnalysis.Orientation.stripPoint_eq_stripMap]
  exact (FloerAnalysis.vertexShiftFun_trianglePoint hp).symm

/-- The rotation keeps the open strip. -/
theorem cornerCoord_mem_interior {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    cornerCoord p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  have h : equivRealProdCLM.symm p ∈ complexStrip := by
    simpa [complexStrip, Complex.equivRealProdCLM_symm_apply] using hp.1
  refine ⟨?_, mem_univ _⟩
  simpa [cornerCoord, holoMap, Complex.equivRealProdCLM_apply, complexStrip] using
    FloerAnalysis.mapsTo_cornerMap (c := 0) h

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **The rotated family is read at the rotated points.** -/
theorem isRotatedFamily_rotateFamily (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    IsRotatedFamily K (rotateFamily K) := fun _ hp =>
  congrArg K (stripPoint_cornerCoord hp).symm

/-- A family is the twice rotated one read at the rotated points. -/
theorem isRotatedFamily_rotateFamily_rotateFamily
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    IsRotatedFamily (rotateFamily (rotateFamily K)) K := fun p hp => by
  have h := mapsTo_cornerCoord hp
  show K (stripPoint p) = K (vertexShiftFun (vertexShiftFun (stripPoint (cornerCoord p))))
  rw [← stripPoint_cornerCoord h, ← stripPoint_cornerCoord (mapsTo_cornerCoord h),
    cornerCoord_iterate_three hp]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : StripRep d X}
  {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- The derivative of the coefficients of a complex structure anticommutes with it. -/
theorem fderiv_familyInChart_anticomm {z : ℂ}
    (hsq : ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q), K z q (K z q w) = -w) (q : X)
    (a b : Fin d → ℂ) :
    fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K q (z, e))
        (extChartAt 𝓘(ℝ, Fin d → ℂ) q q) a (show Fin d → ℂ from K z q b) =
      -(show Fin d → ℂ from K z q
        (fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K q (z, e))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) q q) a b)) := by
  set F := fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K q (z, e)
  set e₀ := extChartAt 𝓘(ℝ, Fin d → ℂ) q q
  have hF : ∀ e, F e = PathCoefficients.coefficients (fun _ => K z) q (0, e) := fun e =>
    congrFun (FloerAnalysis.pathInChart_eq_coefficients (fun _ => K z) q) (0, e)
  have h0 : F e₀ = K z q := (hF e₀).trans (PathCoefficients.coefficients_self _ 0 q)
  by_cases hd : DifferentiableAt ℝ F e₀
  · have hev : (fun e => (F e).comp (F e)) =ᶠ[𝓝 e₀]
        fun _ => -ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
      filter_upwards [(isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)] with e he
      refine ContinuousLinearMap.ext fun w => ?_
      rw [ContinuousLinearMap.comp_apply, hF e]
      exact FloerAnalysis.TorusChart.coefficients_sq (J := fun _ => K z) hsq he w
    have h := (hd.hasFDerivAt.clm_comp hd.hasFDerivAt).unique
      ((hasFDerivAt_const _ e₀).congr_of_eventuallyEq hev)
    have h' := congrArg (fun D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => D a b) h
    simp only [h0, add_apply, ContinuousLinearMap.comp_apply, zero_apply] at h'
    exact eq_neg_of_add_eq_zero_right h'
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact (neg_eq_zero.2 (map_zero (K z q))).symm

/-- Inside the triangle a holomorphic triangle is smooth in every chart around its point. -/
theorem differentiableAt_extChartAt_map {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p))
    {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    DifferentiableAt ℝ (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map p)) q := by
  obtain ⟨-, -, hs, -⟩ := hu
  have hre : (equivRealProdCLM.symm q).re ∈ Ioo (0 : ℝ) 1 := by
    simpa [Complex.equivRealProdCLM_symm_apply] using hq.1
  have hball := FloerAnalysis.StripDisc.stripMap_mem_ball hre
  have hg := hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le)
  have hev : r.map =ᶠ[𝓝 q] diskExtension u ∘ stripMap ∘ equivRealProdCLM.symm := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hq] with p hp
    rw [hmap p (mem_triangleStrip_of_mem_interior hp),
      FloerAnalysis.Orientation.stripPoint_eq_stripMap, Function.comp_apply, Function.comp_apply,
      Complex.equivRealProdCLM_symm_apply]
  have h : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map q :=
    (((hs.contMDiffAt (Metric.isOpen_ball.mem_nhds hball)).mdifferentiableAt (by simp)).comp q
      ((hg.differentiableAt.restrictScalars ℝ).comp q
        equivRealProdCLM.symm.differentiableAt).mdifferentiableAt).congr_of_eventuallyEq hev
  exact mdifferentiableAt_iff_differentiableAt.1
    (MDifferentiableAt.comp q
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (mem_chart_source _ (r.map q))) h)

/-- The Cauchy-Riemann equation of a triangle in the chart at its point. -/
theorem fderiv_extChartAt_map_snd
    {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p))
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K z q (K z q w) = -w)
    {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    fderiv ℝ (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map p)) q (0, 1) =
      (show Fin d → ℂ from K (stripPoint q) (r.map q)
        (fderiv ℝ (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map p)) q (1, 0))) := by
  obtain ⟨-, -, hs, he⟩ := hu
  set L : ℝ × ℝ →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap with hLdef
  have hL : ∀ p : ℝ × ℝ, stripPoint p = stripMap (L p) := fun p => by
    rw [FloerAnalysis.Orientation.stripPoint_eq_stripMap]
    exact congrArg stripMap (Complex.equivRealProdCLM_symm_apply p).symm
  have hre : (L q).re ∈ Ioo (0 : ℝ) 1 := by
    simpa [hLdef, Complex.equivRealProdCLM_symm_apply] using hq.1
  have hball := FloerAnalysis.StripDisc.stripMap_mem_ball hre
  have hpt : stripMap (L q) ∈ puncturedTriangle := by
    rw [← hL, FloerAnalysis.Orientation.stripPoint_eq_stripMap]
    exact FloerAnalysis.trianglePoint_mem (mem_triangleStrip_of_mem_interior hq)
  set h := diskExtension u ∘ stripMap
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) (stripMap (L q)) :=
    (hs.contMDiffAt (Metric.isOpen_ball.mem_nhds hball)).mdifferentiableAt (by simp)
  have hg := hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le)
  have hI := mfderiv_comp_I_eq (hsq _ hpt _) hf hg (he _ hball)
  have hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) h (L q) :=
    hf.comp (L q) (hg.differentiableAt.restrictScalars ℝ).mdifferentiableAt
  have hx : r.map q = h (L q) := by
    rw [hmap q (mem_triangleStrip_of_mem_interior hq), hL]
    rfl
  have hev : (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map p)) =ᶠ[𝓝 q]
      fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (h (L q)) (h (L p)) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hq] with p hp
    rw [hx, hmap p (mem_triangleStrip_of_mem_interior hp), hL]
    rfl
  rw [hev.fderiv_eq, hL q, hx]
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hc : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (h (L q))) (h (L q)) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hid : ∀ w : Fin d → ℂ, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (h (L q))) (h (L q)) w = w := fun w => by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _),
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source _ _)]
    exact (tangentBundleCore 𝓘(ℝ, Fin d → ℂ) X).coordChange_self _ _ (mem_chart_source _ _) w
  have hch : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (h (L q)) ∘ h) (L q) := hc.comp (L q) hh
  have key : ∀ w : ℝ × ℝ,
      fderiv ℝ (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (h (L q)) (h (L p))) q w =
        (show Fin d → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) h (L q) (L w)) := fun w => by
    have h1 := (mdifferentiableAt_iff_differentiableAt.1 hch).hasFDerivAt.comp q L.hasFDerivAt
    refine (ContinuousLinearMap.ext_iff.1 h1.fderiv w).trans ?_
    show fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) (h (L q)) ∘ h) (L q) (L w) = _
    rw [← mfderiv_eq_fderiv, mfderiv_comp (L q) hc hh]
    exact hid _
  have e1 : L (1, 0) = 1 := by simp [hLdef, Complex.equivRealProdCLM_symm_apply]
  have e2 : L (0, 1) = Complex.I := by simp [hLdef, Complex.equivRealProdCLM_symm_apply]
  rw [key, key, e1, e2]
  exact hI

/-- **The linearised equation at the rotated points.**  The representative of a holomorphic
triangle read at the rotated points, with the family read there, has the linearised equation as
its operator. -/
theorem isTriangleLinearization_rotatedRep (hKK' : IsRotatedFamily K K')
    (hr : IsOverTriangle r K ψ) {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p))
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K z q (K z q w) = -w)
    (hlin : IsTriangleLinearization r K) : IsTriangleLinearization (rotatedRep r K) K' := by
  intro ξ hξ p hp
  have hpt := mem_triangleStrip_of_mem_interior hp
  have hq := cornerCoord_mem_interior hp
  have hqt := mem_triangleStrip_of_mem_interior hq
  have hpunct : ∀ x ∈ triangleStrip, stripPoint x ∈ puncturedTriangle := fun x hx => by
    rw [FloerAnalysis.Orientation.stripPoint_eq_stripMap]
    exact FloerAnalysis.trianglePoint_mem hx
  have hFC : ∀ x ∈ triangleStrip, ∀ w, r.frame x (r.coframe x w) = w := fun x hx w =>
    ContinuousLinearMap.ext_iff.1 (hr.2.1 x hx).1 w
  have hAsq : ∀ x ∈ triangleStrip, frameStructure r K x * frameStructure r K x = -1 :=
    fun x hx => ContinuousLinearMap.ext fun w => by
      show r.coframe x (K (stripPoint x) (r.map x) (r.frame x (r.coframe x
        (K (stripPoint x) (r.map x) (r.frame x w))))) = -w
      erw [hFC x hx, hsq _ (hpunct x hx), map_neg]
      exact congrArg Neg.neg (ContinuousLinearMap.ext_iff.1 (hr.2.1 x hx).2 w)
  set η := rotateSection d (rotateSection d ξ)
  have hη : η ∈ triangleSections d :=
    FarFloer.Signs.rotateSection_mem (FarFloer.Signs.rotateSection_mem hξ)
  have hrot : rotateSection d η = ξ := rotateSection_three hξ.1.1
  set q := cornerCoord p
  have hξp : ξ p = η q := by rw [← hrot, rotateSection_apply _ hpt]
  have hop : triangleOperator (rotatedRep r K) K' ξ p =
      scaleBy (rotationFactor p) (frameStructure r K q) (triangleOperator r K η q) := by
    have h := triangleFieldOperator_rotate (A := frameStructure r K) (B := r.potential)
      (A' := frameStructure (rotatedRep r K) K') (B' := (rotatedRep r K).potential)
      (fun x hx => hKK'.frameStructure_eq r hx) (fun x _ => rfl) hAsq hη
    rw [hrot] at h
    exact (congrFun h p).trans (structureTarget_apply _ hpt)
  set J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := K (stripPoint q) (r.map q)
  have hJsq : ∀ w, J (J w) = -w := hsq _ (hpunct q hqt) _
  have hframe : ∀ (c : ℂ) (w : Fin d → ℂ), r.frame q (scaleBy c (frameStructure r K q) w) =
      scaleBy c J (r.frame q w) := fun c w => by
    show r.frame q (c.re • w + c.im • r.coframe q (J (r.frame q w))) =
      c.re • r.frame q w + c.im • J (r.frame q w)
    rw [map_add, map_smul, map_smul, hFC q hqt]
  -- the functions differentiated in the two equations
  set G := fun x => r.frameInChart (r.map q) x (η x)
  set U := fun x => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map x)
  have hS : triangleStrip ∈ 𝓝 p := Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun _ h => mem_triangleStrip_of_mem_interior h
  have hcc : HasFDerivAt cornerCoord (planeMul (cornerDeriv 0 (equivRealProdCLM.symm p))) p :=
    (FarFloer.Signs.hasFDerivWithinAt_cornerCoord hpt).hasFDerivAt
      (Filter.mem_of_superset hS fun _ h => h.1)
  obtain ⟨hfr, -⟩ := contDiffAt_frameInChart_triangle hr hq
    (mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map q))
  have hGd : DifferentiableAt ℝ G q := (hfr.differentiableAt (by simp)).clm_apply
    ((hη.1.2.1.contDiffAt (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
      fun _ h => mem_triangleStrip_of_mem_interior h)).differentiableAt (by simp))
  have hUd : DifferentiableAt ℝ U q :=
    differentiableAt_extChartAt_map hu hmap hq
  have hG' : fderiv ℝ (fun x => (rotatedRep r K).frameInChart (r.map q) x (ξ x)) p =
      (fderiv ℝ G q).comp (planeMul (cornerDeriv 0 (equivRealProdCLM.symm p))) := by
    have hev : (fun x => (rotatedRep r K).frameInChart (r.map q) x (ξ x)) =ᶠ[𝓝 p]
        fun x => G (cornerCoord x) := by
      filter_upwards [hS] with x hx
      rw [← hrot, rotateSection_apply _ hx]
      rfl
    rw [hev.fderiv_eq]
    exact (hGd.hasFDerivAt.comp p hcc).fderiv
  have hU' : fderiv ℝ (fun x => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q)
      ((rotatedRep r K).map x)) p =
      (fderiv ℝ U q).comp (planeMul (cornerDeriv 0 (equivRealProdCLM.symm p))) := by
    show fderiv ℝ (U ∘ cornerCoord) p = _
    exact (hUd.hasFDerivAt.comp p hcc).fderiv
  have hJ' : K' (stripPoint p) = K (stripPoint q) := hKK' p hpt
  have hDJ : (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K' (r.map q) (stripPoint p, e)) =
      fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K (r.map q) (stripPoint q, e) := funext fun e => by
    simp only [familyInChart, hJ']
  show r.frame q (triangleOperator (rotatedRep r K) K' ξ p) = triangleWeight p •
    (fderiv ℝ (fun x => (rotatedRep r K).frameInChart (r.map q) x (ξ x)) p (1, 0) +
      (show Fin d → ℂ from K' (stripPoint p) (r.map q)
        (fderiv ℝ (fun x => (rotatedRep r K).frameInChart (r.map q) x (ξ x)) p (0, 1))) +
      fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K' (r.map q) (stripPoint p, e))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map q)) (r.frame q (ξ p))
        (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) ((rotatedRep r K).map x)) p
          (0, 1)))
  rw [hop, hframe, hlin η hη q hq, hG', hU', hJ', hDJ, hξp]
  have hcr := fderiv_extChartAt_map_snd hu hmap hsq hq
  have hanti := fderiv_familyInChart_anticomm (hsq _ (hpunct q hqt)) (r.map q) (r.frame q (η q))
  have e : ∀ (D : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) (a b : ℝ), D (a, b) = a • D (1, 0) + b • D (0, 1) :=
    fun D a b => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
  set k := cornerDeriv 0 (equivRealProdCLM.symm p)
  set Gs := fderiv ℝ G q (1, 0)
  set Gt := fderiv ℝ G q (0, 1)
  set Us := fderiv ℝ U q (1, 0)
  set Ut := fderiv ℝ U q (0, 1)
  set D := fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K (r.map q) (stripPoint q, e))
    (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map q)) (r.frame q (η q))
  have hUs : Us = -J Ut := by
    have h : Ut = J Us := hcr
    rw [h, hJsq, neg_neg]
  have hDJt : D (J Ut) = -J (D Ut) := hanti Ut
  have hrf : rotationFactor p =
      ((triangleWeight p / triangleWeight q : ℝ) : ℂ) * conj k := rfl
  have hw : triangleWeight q ≠ 0 := (triangleWeight_pos hqt.2).ne'
  show scaleBy (rotationFactor p) J (triangleWeight q • (Gs + J Gt + D Ut)) = triangleWeight p •
    ((fderiv ℝ G q).comp (planeMul k) (1, 0) + J ((fderiv ℝ G q).comp (planeMul k) (0, 1)) +
      D ((fderiv ℝ U q).comp (planeMul k) (0, 1)))
  simp only [ContinuousLinearMap.comp_apply, planeMul_apply, one_mul, zero_mul, sub_zero,
    zero_sub, zero_add, add_zero, e (fderiv ℝ G q) k.re k.im, e (fderiv ℝ G q) (-k.im) k.re,
    e (fderiv ℝ U q) (-k.im) k.re]
  show _ = triangleWeight p • ((k.re • Gs + k.im • Gt) + J ((-k.im) • Gs + k.re • Gt) +
    D ((-k.im) • Us + k.re • Ut))
  rw [hrf, hUs]
  simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    map_neg, hJsq, hDJt, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero, smul_add, smul_neg,
    neg_smul, smul_smul, neg_neg]
  match_scalars <;> field_simp

end FloerTheory.RectangleSigns

end
