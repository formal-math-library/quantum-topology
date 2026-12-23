/-
A disk with a small sphere spliced in is a sphere sum.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereFamily
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Sphere
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Splice

/-!
# Small spheres spliced in are sphere sums

Let `r'` be `r` with a sphere spliced in at a small scale, where the clutching function of the
sphere is the polynomial with the simple roots `a k`.  The field that changes the frame outside the
disc, and is that of the sphere with first vector multiplied by the polynomial inside, carries the
operator of `r` to that of `r'` and is invertible off the points with coordinates `a k`.  So `r'`
is a sphere sum of `r`.

## Main definitions

* `HeegaardFloer.SphereSplicing.sumField`: the field.
* `HeegaardFloer.SphereSplicing.firstCoordinate`: the coordinate on its cokernel.

## Main results

* `HeegaardFloer.SphereSplicing.IsSplice.isSphereSum`: a splicing is a sphere sum.
* `HeegaardFloer.SphereSplicing.isZeroMap_of_isSphereSum`: what the field of a sphere sum does to
  decaying sections.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {c : ℝ × ℝ} {ε : ℝ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {φ φ' : WhitneyClass Tα Tβ x y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X}

/-- The change of frame is smooth where the maps agree. -/
theorem contDiffWithinAt_frameChange (hr : r.IsOver φ) (hr' : r'.IsOver φ') {q : ℝ × ℝ}
    (hq : q ∈ strip) (hm : ∀ᶠ x in 𝓝[strip] q, r'.map x = r.map x) :
    ContDiffWithinAt ℝ ∞ (frameChange r r' 0) strip q := by
  have hz : r'.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map q)).source := mem_extChartAt_source _
  have hz' : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map q)).source := by
    rw [← hm.self_of_nhdsWithin hq]
    exact hz
  obtain ⟨h', hev⟩ := contDiffWithinAt_frameInChart hr' hq hz
  obtain ⟨h, -⟩ := contDiffWithinAt_frameInChart hr hq hz'
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr'.2.1 q hq) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun x => Ring.inverse (r'.frameInChart (r'.map q) x)) strip q :=
    (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse
      (r'.frameInChart (r'.map q) q)).comp_contDiffWithinAt q h'
  have key : ∀ᶠ x in 𝓝[strip] q, frameChange r r' 0 x =
      Ring.inverse (r'.frameInChart (r'.map q) x) * r.frameInChart (r'.map q) x := by
    filter_upwards [hev, hm, self_mem_nhdsWithin] with x hx hmx hxs
    simpa using frameChange_eq_chart (r := r) (c := 0) hr' hxs (by simpa using hmx) hx
  exact (hi.clm_comp h).congr_of_eventuallyEq key (key.self_of_nhdsWithin hq)

/-! ### The field -/

/-- The field that exhibits the sphere sum: the change of frame outside the disc; inside, that of
the frame with first vector multiplied by `P`. -/
def sumField [NeZero d] (r r' : StripRep d X) (P : ℂ → ℂ) (c : ℝ × ℝ) (ρ ε : ℝ)
    (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  open Classical in
  if StripRep.distFrom c q < ρ then N q * firstScale d (P (zoom c ε q)) else frameChange r r' 0 q

variable [NeZero d] {S : C(OnePoint ℂ, X)} {P : ℂ → ℂ} {ρ R : ℝ}
  {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The field inside the disc. -/
theorem sumField_of_lt {q : ℝ × ℝ} (hq : StripRep.distFrom c q < ρ) :
    sumField r r' P c ρ ε N q = N q * firstScale d (P (zoom c ε q)) := if_pos hq

namespace IsSplice

variable (h : IsSplice J r r' S P c ρ R ε N)
include h

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Outside the small disc the field changes the frame. -/
theorem sumField_of_le {q : ℝ × ℝ} (hq : R * ε ≤ StripRep.distFrom c q) :
    sumField r r' P c ρ ε N q = frameChange r r' 0 q := by
  by_cases hlt : StripRep.distFrom c q < ρ
  · rw [sumField_of_lt hlt]
    ext v : 1
    simpa [frameChange] using h.clutching q hq hlt v
  · exact if_neg hlt

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Outside the small disc the maps agree. -/
theorem map_eq (hc : IsNode J r c ρ) (hε : 0 < ε) {q : ℝ × ℝ} (hqs : q ∈ strip)
    (hq : R * ε ≤ StripRep.distFrom c q) : r'.map q = r.map q := by
  rcases lt_or_ge (StripRep.distFrom c q) ρ with hlt | hge
  · rw [h.map_near q hlt, hc.map_eq q hlt.le, h.sphere_eq]
    rwa [norm_zoom c q hε, le_div_iff₀ hε]
  · exact h.map_far q hqs hge

/-- The field is smooth. -/
theorem contDiffOn_sumField (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hc : IsNode J r c ρ)
    (hε : 0 < ε) (hR : R * ε < ρ) (hP : ContDiff ℝ ∞ P) :
    ContDiffOn ℝ ∞ (sumField r r' P c ρ ε N) strip := by
  intro q hq
  rcases lt_or_ge (StripRep.distFrom c q) ρ with hlt | hge
  · have hopen := (isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hlt
    have h1 : ContDiffAt ℝ ∞ (fun x => N x * firstScale d (P (zoom c ε x))) q :=
      (h.contDiffOn.contDiffAt hopen).clm_comp
        (contDiff_firstScale (hP.comp (contDiff_zoom c ε))).contDiffAt
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hopen] with x hx using sumField_of_lt hx
  · have hlt : R * ε < StripRep.distFrom c q := hR.trans_le hge
    have hopen := (isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds hlt
    refine (contDiffWithinAt_frameChange hr hr' hq ?_).congr_of_eventuallyEq ?_
      (h.sumField_of_le hlt.le)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with x hxs hx
      exact h.map_eq hc hε hxs (le_of_lt hx)
    · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset hopen fun x hx =>
        h.sumField_of_le (le_of_lt hx))

end IsSplice

/-- The coordinate on the cokernel at the point with coordinate `z`: the first one in the frame of
the sphere. -/
def firstCoordinate (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) 0).comp (Ring.inverse (N q))

omit [NeZero d] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The value of the operator depends on the germ. -/
theorem operator_congr {ξ ξ' : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (hq : q ∈ strip)
    (h : ξ =ᶠ[𝓝[strip] q] ξ') : r.operator J ξ q = r.operator J ξ' q := by
  have e := h.self_of_nhdsWithin hq
  simp only [StripRep.operator, if_pos hq, h.fderivWithin_eq e, e]

omit [NeZero d] in
/-- The value of the sphere's operator depends on the germ. -/
theorem sphereOperator_congr {η η' : ℂ → Fin d → ℂ} {z : ℂ} (h : η =ᶠ[𝓝 z] η') :
    sphereOperator η z = sphereOperator η' z := by
  simp only [sphereOperator, h.fderiv_eq]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The operator of the spliced disk on sections that are smooth near the point. -/
theorem IsSplice.operator_eq (h : IsSplice J r r' S P c ρ R ε N) (hc : IsNode J r c ρ)
    {η : ℂ → Fin d → ℂ} {U : Set ℂ} (hU : IsOpen U) (hη : ContDiffOn ℝ ∞ η U) {q : ℝ × ℝ}
    (hq : StripRep.distFrom c q < ρ) (hqU : zoom c ε q ∈ U) :
    r'.operator J (fun x => N x (η (zoom c ε x))) q =
      ε⁻¹ • N q (sphereOperator η (zoom c ε q)) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU _ hqU
  let χ : ContDiffBump (zoom c ε q) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hsmooth : ContDiff ℝ ∞ fun z => χ z • η z := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ U
    · exact χ.contDiff.contDiffAt.smul (hη.contDiffAt (hU.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      have hz' : δ / 2 < dist z (zoom c ε q) := by
        by_contra hle
        exact hz (hsub (Metric.mem_ball.2 ((not_lt.1 hle).trans_lt (by linarith))))
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        hz'] with y hy
      rw [χ.zero_of_le_dist (show δ / 2 ≤ dist y _ from le_of_lt hy), zero_smul]
  have hev : (fun z => χ z • η z) =ᶠ[𝓝 (zoom c ε q)] η := by
    filter_upwards [χ.eventuallyEq_one] with z hz
    rw [hz, Pi.one_apply, one_smul]
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self (hc.interior q hq.le).1, mem_univ _⟩
  rw [← sphereOperator_congr hev, ← h.operator_near _ hsmooth q hq]
  refine operator_congr hqs (mem_nhdsWithin_of_mem_nhds ?_)
  filter_upwards [(contDiff_zoom c ε).continuous.continuousAt.eventually hev] with x hx
  rw [hx]

omit [NeZero d] in
/-- The sphere's operator in the coordinates of the strip. -/
theorem sphereOperator_comp_unzoom {ξ : ℝ × ℝ → Fin d → ℂ} {z : ℂ}
    (hξ : DifferentiableAt ℝ ξ (unzoom c ε z)) :
    sphereOperator (fun w => ξ (unzoom c ε w)) z =
      ε • (fderiv ℝ ξ (unzoom c ε z) (1, 0) + Complex.I • fderiv ℝ ξ (unzoom c ε z) (0, 1)) := by
  have hu : HasFDerivAt (unzoom c ε) (ε • (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) z :=
    (((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt (x := z)).const_smul ε).const_add c
  have h := (hξ.hasFDerivAt.comp z hu).fderiv
  have h' : fderiv ℝ (fun w => ξ (unzoom c ε w)) z = _ := h
  have e1 : ε • Complex.equivRealProdCLM (1 : ℂ) = ε • ((1 : ℝ), (0 : ℝ)) := by simp
  have e2 : ε • Complex.equivRealProdCLM Complex.I = ε • ((0 : ℝ), (1 : ℝ)) := by simp
  simp only [sphereOperator, h', ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearEquiv.coe_coe, e1, e2, map_smul, smul_add]
  rw [smul_comm]

/-- The sphere's operator commutes with the multiplication of the first coordinate by a
holomorphic function. -/
theorem sphereOperator_firstScale {ζ : ℂ → Fin d → ℂ} {z : ℂ} (hζ : DifferentiableAt ℝ ζ z)
    (hP : DifferentiableAt ℂ P z) :
    sphereOperator (fun w => firstScale d (P w) (ζ w)) z =
      firstScale d (P z) (sphereOperator ζ z) := by
  have hP' : HasFDerivAt P ((fderiv ℂ P z).restrictScalars ℝ) z := hP.hasFDerivAt.restrictScalars ℝ
  have hF : HasFDerivAt (fun w => firstScale d (P w))
      ((firstEntry d).comp ((fderiv ℂ P z).restrictScalars ℝ)) z := by
    have := ((firstEntry d).hasFDerivAt.comp z (hP'.sub_const 1)).const_add
      (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    exact this
  have h := (hF.clm_apply hζ.hasFDerivAt).fderiv
  have hI : fderiv ℂ P z Complex.I = Complex.I * fderiv ℂ P z 1 := by
    conv_lhs => rw [← mul_one Complex.I, ← smul_eq_mul, map_smul, smul_eq_mul]
  simp only [sphereOperator, h]
  funext k
  simp [firstScale_apply, firstEntry_apply_val, hI]
  split_ifs
  · ring_nf
    simp
  · simp

omit [NeZero d] in
/-- Distinct coordinates belong to distinct points. -/
theorem injective_unzoom (hε : ε ≠ 0) : Function.Injective (unzoom c ε) :=
  Function.LeftInverse.injective fun z => zoom_unzoom c hε z

omit [NeZero d] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a node the operator is that of the plane. -/
theorem IsNode.operator_eq (hc : IsNode J r c ρ) (ξ : ℝ × ℝ → Fin d → ℂ) {q : ℝ × ℝ}
    (hq : StripRep.distFrom c q < ρ) :
    r.operator J ξ q = fderiv ℝ ξ q (1, 0) + Complex.I • fderiv ℝ ξ q (0, 1) := by
  have hi := hc.interior q hq.le
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hi.1, mem_univ _⟩
  have hn : strip ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hi)
    fun x hx => ⟨Ioo_subset_Icc_self hx.1, mem_univ _⟩
  simp only [StripRep.operator, if_pos hqs, fderivWithin_of_mem_nhds hn, hc.potential_eq q hq.le]
  rw [hc.complexFrame q hq.le]
  simp

/-- The multiplication of the first coordinate on a vector with no other. -/
theorem firstScale_single (z w : ℂ) :
    firstScale d z (Pi.single 0 w) = Pi.single 0 (z * w) := by
  funext j
  rw [firstScale_apply]
  split_ifs with hj
  · rw [show j = 0 from Fin.val_eq_zero_iff.1 hj, Pi.single_eq_same, Pi.single_eq_same]
  · have : j ≠ 0 := fun e => hj (by simp [e])
    rw [Pi.single_eq_of_ne this, Pi.single_eq_of_ne this]

/-- The polynomial with the simple roots `a k` has a nonzero derivative there. -/
theorem hasDerivAt_prod_sub {n : ℕ} {a : Fin n → ℂ} (ha : Function.Injective a) (k : Fin n) :
    ∃ w ≠ 0, HasDerivAt (fun z => ∏ j, (z - a j)) w (a k) := by
  refine ⟨∏ j ∈ Finset.univ.erase k, (a k - a j), Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun e => (Finset.mem_erase.1 hj).1 (ha e).symm, ?_⟩
  have hd : DifferentiableAt ℂ (fun z => ∏ j ∈ Finset.univ.erase k, (z - a j)) (a k) := by fun_prop
  have h := ((hasDerivAt_id (a k)).sub_const (a k)).mul hd.hasDerivAt
  simp only [id_eq, sub_self, zero_mul, add_zero, one_mul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  exact (Finset.mul_prod_erase Finset.univ (fun j => z - a j) (Finset.mem_univ k)).symm

/-- **A small sphere spliced in is a sphere sum.** -/
theorem IsSplice.isSphereSum (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (hc : IsNode J r c ρ) {n : ℕ} {a : Fin n → ℂ}
    (h : IsSplice J r r' S (fun z => ∏ k, (z - a k)) c ρ R ε N) (ha : Function.Injective a)
    (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε) (hR : R * ε < ρ) :
    r.IsSphereSum J r' (sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N)
      (fun k => unzoom c ε (a k)) (fun k => firstCoordinate N (unzoom c ε (a k))) :=
  have hp : ∀ k, StripRep.distFrom c (unzoom c ε (a k)) < ρ := fun k => by
    rw [distFrom_unzoom c hε]
    nlinarith [haR k]
  have hM : ∀ k, sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N (unzoom c ε (a k)) =
      N (unzoom c ε (a k)) * firstScale d 0 := fun k => by
    rw [sumField_of_lt (hp k), zoom_unzoom c hε.ne',
      Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (a k))]
  have hf : ∀ q v, frameChange r r' 0 q v = r'.coframe q (r.frame q v) := fun q v => by
    simp [frameChange]
  {
  almostComplex := hJ.1
  isFramed := ⟨⟨hr.2.1, hr.2.2.1⟩, hr'.2.1, hr'.2.2.1⟩
  exists_sphere := by
    obtain ⟨S', hS'⟩ := exists_isSpliced hc.pos hc.interior (contMDiffOn_map hr).continuousOn
      (contMDiffOn_map hr').continuousOn h.map_far
    refine ⟨S', c, ρ, hS', fun k => ?_, fun q hq hqρ => ⟨h.map_far q hq hqρ, ?_⟩⟩
    · exact hp k
    · rw [h.sumField_of_le (hR.le.trans hqρ)]
      simp [frameChange]
  injective := (injective_unzoom hε.ne').comp ha
  contDiffOn := h.contDiffOn_sumField hr hr' hc hε hR (by fun_prop)
  map_complexStructure q hq w := by
    rcases lt_or_ge (StripRep.distFrom c q) ρ with hlt | hge
    · rw [hc.complexFrame q hlt.le, sumField_of_lt hlt]
      show N q (firstScale d _ (Complex.I • w)) = _
      rw [commute_mulI_iff.1 (commute_firstScale_mulI _)]
      exact (h.complexFrame q hlt _).symm
    · rw [h.sumField_of_le (hR.le.trans hge)]
      have e := h.map_far q hq hge
      have h1 : ∀ v, r.frame q (r.coframe q v) = v := fun v => DFunLike.congr_fun (hr.2.1 q hq).1 v
      have h2 : ∀ v, r'.frame q (r'.coframe q v) = v := fun v =>
        DFunLike.congr_fun (hr'.2.1 q hq).1 v
      rw [hf, hf]
      exact ((congrArg (r'.coframe q) (h1 (GLUB.flatPath J q.1 (r.map q) (r.frame q w)))).trans
        (congrArg (fun y => r'.coframe q (GLUB.flatPath J q.1 y (r.frame q w))) e.symm)).trans
        (congrArg (fun v => r'.coframe q (GLUB.flatPath J q.1 (r'.map q) v))
          (h2 (r.frame q w)).symm)
  bijective q hq hqp := by
    rcases lt_or_ge (StripRep.distFrom c q) ρ with hlt | hge
    · rw [sumField_of_lt hlt]
      refine (h.bijective q hlt).comp (ContinuousLinearMap.isUnit_iff_bijective.1
        (isUnit_firstScale (Finset.prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 fun e => ?_)))
      exact hqp ⟨k, show unzoom c ε (a k) = q by rw [← e, unzoom_zoom c hε.ne']⟩
    · rw [h.sumField_of_le (hR.le.trans hge)]
      have hu : IsUnit (r'.coframe q) :=
        ⟨⟨r'.coframe q, r'.frame q, (hr'.2.1 q hq).2, (hr'.2.1 q hq).1⟩, rfl⟩
      rw [show frameChange r r' 0 q = r'.coframe q * r.frame q from ContinuousLinearMap.ext (hf q)]
      exact ContinuousLinearMap.isUnit_iff_bijective.1 (hu.mul (isUnit_frame hr hq))
  surjective k z := by
    have hu := ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective _ (hp k))
    refine ⟨N (unzoom c ε (a k)) (Pi.single 0 z), ?_⟩
    show Ring.inverse (N _) (N _ _) 0 = z
    rw [show Ring.inverse (N (unzoom c ε (a k))) (N (unzoom c ε (a k)) (Pi.single 0 z)) =
      Pi.single 0 z from DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) _, Pi.single_eq_same]
  eq_zero_iff k w := by
    have hu := ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective _ (hp k))
    rw [hM k]
    constructor
    · intro h0
      refine ⟨Ring.inverse (N (unzoom c ε (a k))) w, ?_⟩
      show N _ (firstScale d 0 _) = w
      rw [show firstScale d 0 (Ring.inverse (N (unzoom c ε (a k))) w) =
        Ring.inverse (N (unzoom c ε (a k))) w from funext fun j => ?_]
      · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) w
      · rw [firstScale_apply]
        split_ifs with hj
        · rw [zero_mul, show j = 0 from Fin.val_eq_zero_iff.1 hj]
          exact h0.symm
        · rfl
    · rintro ⟨u, rfl⟩
      show Ring.inverse (N _) (N _ (firstScale d 0 u)) 0 = 0
      rw [show Ring.inverse (N (unzoom c ε (a k))) (N (unzoom c ε (a k)) (firstScale d 0 u)) =
        firstScale d 0 u from DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) _, firstScale_apply]
      simp
  simpleZero k := by
    have hu := ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective _ (hp k))
    have hi := hc.interior _ (hp k).le
    have hn : strip ∈ 𝓝 (unzoom c ε (a k)) := mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hi) fun x hx => ⟨Ioo_subset_Icc_self hx.1, mem_univ _⟩
    obtain ⟨w, hw0, hw⟩ := hasDerivAt_prod_sub ha k
    have hopen := (isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds (hp k)
    have hN := (h.contDiffOn.contDiffAt hopen).differentiableAt (by simp)
    have hz : HasFDerivAt (zoom c ε) ((ε : ℂ)⁻¹ • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))
        (unzoom c ε (a k)) := by
      refine (((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.sub_const
        (Complex.equivRealProd.symm c)).const_smul (ε : ℂ)⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun x => ?_)
      show (Complex.equivRealProd.symm x - Complex.equivRealProd.symm c) / (ε : ℂ) =
        (ε : ℂ)⁻¹ • (Complex.equivRealProd.symm x - Complex.equivRealProd.symm c)
      rw [div_eq_inv_mul, smul_eq_mul]
    have hw' := hw.complexToReal_fderiv
    rw [← zoom_unzoom c hε.ne' (a k)] at hw'
    have hD := hN.hasFDerivAt.clm_apply
      ((ContinuousLinearMap.single ℝ (fun _ : Fin d => ℂ) 0).hasFDerivAt.comp _ (hw'.comp _ hz))
    have hMd := ((h.contDiffOn_sumField hr hr' hc hε hR (by fun_prop)).contDiffAt hn
      ).differentiableAt (by simp)
    have key : ∀ v : ℝ × ℝ, fderivWithin ℝ (sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N) strip
        (unzoom c ε (a k)) v (Pi.single 0 1) = N (unzoom c ε (a k))
          (Pi.single 0 (w * ((ε : ℂ)⁻¹ * Complex.equivRealProdCLM.symm v))) := fun v => by
      have h1 := (hMd.hasFDerivAt.clm_apply
        (hasFDerivAt_const (Pi.single 0 1 : Fin d → ℂ) (unzoom c ε (a k)))).fderiv
      have h2 : (fun x => sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N x (Pi.single 0 1))
          =ᶠ[𝓝 (unzoom c ε (a k))] fun x => N x ((ContinuousLinearMap.single ℝ
            (fun _ : Fin d => ℂ) 0 ∘ (fun z => ∏ j, (z - a j)) ∘ zoom c ε) x) := by
        filter_upwards [hopen] with x hx
        rw [sumField_of_lt hx]
        show N x (firstScale d _ _) = _
        rw [firstScale_single, mul_one]
        rfl
      have h3 := DFunLike.congr_fun (h1.symm.trans (h2.fderiv_eq.trans hD.fderiv)) v
      have h00 : ∏ x, (a k - a x) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
      rw [fderivWithin_of_mem_nhds hn]
      simpa [zoom_unzoom c hε.ne', h00] using h3
    have hv : ∀ z : ℂ, firstCoordinate N (unzoom c ε (a k)) (N (unzoom c ε (a k))
        (Pi.single 0 z)) = z := fun z => by
      show Ring.inverse (N _) (N _ _) 0 = z
      rw [show Ring.inverse (N (unzoom c ε (a k))) (N (unzoom c ε (a k)) (Pi.single 0 z)) =
        Pi.single 0 z from DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) _, Pi.single_eq_same]
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have e1 : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = 1 := by
      apply Complex.ext <;> simp
    have e2 : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I := by
      apply Complex.ext <;> simp
    refine ⟨Pi.single 0 1, ?_, ?_, ?_⟩
    · rw [hM k]
      show N _ (firstScale d 0 _) = 0
      rw [firstScale_single, zero_mul, Pi.single_zero, map_zero]
    · rw [key, hv, e1]
      simp [hw0, hε']
    · rw [key, key, hv, hv, e1, e2]
      ring
  apply_complexStructure k w := by
    have hu := ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective _ (hp k))
    have hv : ∀ u, firstCoordinate N (unzoom c ε (a k)) (N (unzoom c ε (a k)) u) = u 0 := fun u =>
      congrFun (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) u) 0
    obtain ⟨u, rfl⟩ := (h.bijective _ (hp k)).2 w
    rw [hv]
    exact (congrArg _ (h.complexFrame _ (hp k) u)).trans (hv _)
  operator_comp ξ hξ := by
    funext q
    by_cases hq : q ∈ strip
    swap
    · simp only [StripRep.operator, if_neg hq, map_zero]
    rcases lt_or_ge (StripRep.distFrom c q) ρ with hlt | hge
    · have hI : IsOpen (unzoom c ε ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ)) :=
        (isOpen_Ioo.prod isOpen_univ).preimage (contDiff_unzoom c ε).continuous
      have hξ' : ContDiffOn ℝ ∞ ξ (Ioo (0 : ℝ) 1 ×ˢ univ) :=
        hξ.1.2.1.mono fun x hx => ⟨Ioo_subset_Icc_self hx.1, mem_univ _⟩
      have hi := hc.interior q hlt.le
      have hqU : zoom c ε q ∈ unzoom c ε ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ) := by
        rwa [mem_preimage, unzoom_zoom c hε.ne']
      have hη : ContDiffOn ℝ ∞ (fun z => firstScale d (∏ k, (z - a k)) (ξ (unzoom c ε z)))
          (unzoom c ε ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ)) :=
        (contDiff_firstScale (by fun_prop)).contDiffOn.clm_apply
          (hξ'.comp (contDiff_unzoom c ε).contDiffOn fun _ h => h)
      have hd : DifferentiableAt ℝ ξ (unzoom c ε (zoom c ε q)) := by
        rw [unzoom_zoom c hε.ne']
        exact (hξ'.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hi)).differentiableAt
          (by simp)
      have hopen := (isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hlt
      rw [sumField_of_lt hlt, hc.operator_eq ξ hlt, operator_congr hq
        (ξ' := fun x => N x (firstScale d (∏ k, (zoom c ε x - a k)) (ξ (unzoom c ε (zoom c ε x))))),
        h.operator_eq hc hI hη hlt hqU, sphereOperator_firstScale (P := fun z => ∏ k, (z - a k))
          (ζ := fun z => ξ (unzoom c ε z))
          (hd.comp _ ((contDiff_unzoom c ε).differentiable (by simp) _)) (by fun_prop),
        sphereOperator_comp_unzoom hd, unzoom_zoom c hε.ne', map_smul, map_smul,
        inv_smul_smul₀ hε.ne']
      · rfl
      · refine mem_nhdsWithin_of_mem_nhds ?_
        filter_upwards [hopen] with x hx
        rw [sumField_of_lt hx, unzoom_zoom c hε.ne']
        rfl
    · have hlt : R * ε < StripRep.distFrom c q := hR.trans_le hge
      rw [h.sumField_of_le hlt.le]
      refine (operator_congr hq (mem_nhdsWithin_of_mem_nhds ?_)).trans
        ((h.operator_far ξ hξ q hq hlt).trans (by simp [StripRep.reframe, frameChange]))
      filter_upwards [(isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds hlt]
        with x hx
      rw [h.sumField_of_le (le_of_lt hx)]
      simp [StripRep.reframe, frameChange]
  }

omit [NeZero d] in
/-- The field of a sphere sum carries decaying sections to decaying sections. -/
theorem isZeroMap_of_isSphereSum {n : ℕ} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (h : r.IsSphereSum J r' M p v) : IsZeroMap (r.operator J) (r'.operator J) M p v := by
  obtain ⟨χ, hχ⟩ := exists_spliceCutoff h
  have hb := hχ.hasBoundedDeriv h hr hr'
  exact ⟨h.contDiffOn, fun f hf => clm_apply_mem_stripTargets hb hf, fun u hu =>
    ⟨clm_apply_mem_stripTargets hb hu.1, fun t => ⟨hχ.map_real hr hr' (Or.inl rfl) t (hu.2 t).1,
      hχ.map_real hr hr' (Or.inr rfl) t (hu.2 t).2⟩⟩, h.injective, hχ.interior, h.bijective,
    h.surjective, h.eq_zero_iff, h.operator_comp⟩

end HeegaardFloer.SphereSplicing
