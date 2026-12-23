/-
A disk is a sphere sum of the disk with a sphere of negative Chern number spliced in.
-/
import Canon.Lemmas.HeegaardFloer.SphereSplicing.ScaledFrame
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereSum

/-!
# Small spheres of negative Chern number

Let `r'` be `r` with a sphere spliced in at a small scale, where the clutching function of the
sphere is the inverse of the polynomial with the simple roots `a k`.  Then `r` is a sphere sum of
`r'`: the field that changes the frame outside the disc, and inside reads a vector in the frame of
the sphere and multiplies its first coordinate by the polynomial, carries the operator of `r'` to
that of `r` and is invertible off the points with coordinates `a k`.

## Main definitions

* `HeegaardFloer.SphereSplicing.lowerField`: the field.

## Main results

* `HeegaardFloer.SphereSplicing.IsSplice.isSphereSum_lower`: `r` is a sphere sum of `r'`.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d n : ℕ} [NeZero d] {X : Type*} {r r' : StripRep d X} {a : Fin n → ℂ} {c : ℝ × ℝ}
  {ρ R ε : ℝ} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The field that exhibits `r` as a sphere sum of `r'`: the change of frame outside the disc;
inside, the coordinates in the frame of the sphere, the first one multiplied by the polynomial. -/
def lowerField (r r' : StripRep d X) (a : Fin n → ℂ) (c : ℝ × ℝ) (ρ ε : ℝ)
    (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  open Classical in
  if StripRep.distFrom c q < ρ then
    firstScale d (∏ k, (zoom c ε q - a k)) * Ring.inverse (N q)
  else frameChange r' r 0 q

/-- The field inside the disc. -/
theorem lowerField_of_lt {q : ℝ × ℝ} (hq : StripRep.distFrom c q < ρ) :
    lowerField r r' a c ρ ε N q =
      firstScale d (∏ k, (zoom c ε q - a k)) * Ring.inverse (N q) := if_pos hq

variable [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ : Set X} {x y : X} {φ φ' : WhitneyClass Tα Tβ x y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : C(OnePoint ℂ, X)}

namespace IsSplice

variable (h : IsSplice J r r' S (fun z => (∏ k, (z - a k))⁻¹) c ρ R ε N)
include h

/-- Outside the small disc the field changes the frame. -/
theorem lowerField_of_le (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hc : IsNode J r c ρ)
    (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε) {q : ℝ × ℝ} (hq : R * ε ≤ StripRep.distFrom c q) :
    lowerField r r' a c ρ ε N q = frameChange r' r 0 q := by
  by_cases hlt : StripRep.distFrom c q < ρ
  · have hi := hc.interior q hlt.le
    have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hi.1, mem_univ _⟩
    have hz : R ≤ ‖zoom c ε q‖ := by rwa [norm_zoom c q hε, le_div_iff₀ hε]
    have hP : ∏ k, (zoom c ε q - a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ e =>
      (haR k).not_ge (sub_eq_zero.1 e ▸ hz)
    rw [lowerField_of_lt hlt]
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := (h.bijective q hlt).2 v
    have h1 : Ring.inverse (N q) (N q u) = u := DFunLike.congr_fun (Ring.inverse_mul_cancel _
      (ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hlt))) u
    have h2 := h.clutching q hq hlt (firstScale d (∏ k, (zoom c ε q - a k)) u)
    have h3 : firstScale d (∏ k, (zoom c ε q - a k))⁻¹
        (firstScale d (∏ k, (zoom c ε q - a k)) u) = u := by
      have h := DFunLike.congr_fun (firstScale_mul (d := d) (∏ k, (zoom c ε q - a k))⁻¹
        (∏ k, (zoom c ε q - a k))) u
      rwa [inv_mul_cancel₀ hP, firstScale_one] at h
    rw [h3] at h2
    show firstScale d _ (Ring.inverse (N q) (N q u)) = r.coframe q (r'.frame (q.1, q.2 - 0) (N q u))
    have h4 (v) : r'.frame q (r'.coframe q v) = v := DFunLike.congr_fun (hr'.2.1 q hqs).1 v
    have h5 (v) : r.coframe q (r.frame q v) = v := DFunLike.congr_fun (hr.2.1 q hqs).2 v
    rw [h1, sub_zero, h2, h4, h5]
  · exact if_neg hlt

/-- The field is smooth. -/
theorem contDiffOn_lowerField (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hc : IsNode J r c ρ)
    (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε) (hR : R * ε < ρ) :
    ContDiffOn ℝ ∞ (lowerField r r' a c ρ ε N) strip := by
  intro q hq
  rcases lt_or_ge (StripRep.distFrom c q) ρ with hlt | hge
  · have hopen := (isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hlt
    obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hlt)
    have h1 : ContDiffAt ℝ ∞ (fun x => Ring.inverse (N x)) q :=
      (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (N q)).comp q
        (h.contDiffOn.contDiffAt hopen)
    have h2 : ContDiff ℝ ∞ fun x => firstScale d (∏ k, (zoom c ε x - a k)) :=
      contDiff_firstScale (contDiff_prod fun k _ => (contDiff_zoom c ε).sub contDiff_const)
    refine ((h2.contDiffAt.clm_comp h1).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hopen] with x hx using lowerField_of_lt hx
  · have hlt : R * ε < StripRep.distFrom c q := hR.trans_le hge
    have hopen := (isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds hlt
    refine (contDiffWithinAt_frameChange hr' hr hq ?_).congr_of_eventuallyEq ?_
      (h.lowerField_of_le hr hr' hc haR hε hlt.le)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with x hxs hx
      exact (h.map_eq hc hε hxs (le_of_lt hx)).symm
    · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset hopen fun x hx =>
        h.lowerField_of_le hr hr' hc haR hε (le_of_lt hx))

/-- The field carries decaying sections to decaying sections. -/
theorem lowerField_mem_stripSections (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hc : IsNode J r c ρ)
    (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε) (hR : R * ε < ρ) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ stripSections d) :
    (fun q => lowerField r r' a c ρ ε N q (ξ q)) ∈ stripSections d := by
  obtain ⟨χ, hχ, h1⟩ := exists_discCutoff hc.pos hc.interior
  have hs : IsSpliceCutoff χ r' r (lowerField r r' a c ρ ε N) (Fin.elim0 : Fin 0 → ℝ × ℝ) :=
    ⟨hχ, fun k => k.elim0, fun k => k.elim0, fun q hq hne => by
      have hge : ρ ≤ StripRep.distFrom c q := le_of_not_ge fun h => hne (h1 q h)
      exact ⟨(h.map_far q hq hge).symm, h.lowerField_of_le hr hr' hc haR hε (hR.le.trans hge)⟩⟩
  obtain ⟨L, -, hL⟩ := hs.exists_endLimit hr' hr hr'.2.2.2.2.2.2 hr.2.2.2.2.2.2
  obtain ⟨L', -, hL'⟩ := hs.exists_endLimit hr' hr hr'.2.2.2.2.2.1 hr.2.2.2.2.2.1
  exact ⟨clm_apply_mem_stripTargets (hasBoundedDeriv_of_endLimits
    (h.contDiffOn_lowerField hr hr' hc haR hε hR) hL hL') hξ.1, fun t =>
      ⟨hs.map_real hr' hr (Or.inl rfl) t (hξ.2 t).1, hs.map_real hr' hr (Or.inr rfl) t (hξ.2 t).2⟩⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The zeros of the field are simple. -/
private theorem exists_simpleZero (hc : IsNode J r c ρ) (ha : Function.Injective a) (hε : 0 < ε)
    {k : Fin n} (hp : StripRep.distFrom c (unzoom c ε (a k)) < ρ) :
    ∃ w, lowerField r r' a c ρ ε N (unzoom c ε (a k)) w = 0 ∧ ∃ z : ℂ, z ≠ 0 ∧ ∀ u : ℝ × ℝ,
      fderivWithin ℝ (lowerField r r' a c ρ ε N) strip (unzoom c ε (a k)) u w 0 =
        (u.1 + Complex.I * u.2) * z := by
  have hz (x : ℝ × ℝ) : zoom c ε x = planeCoord c x / ε :=
    congrArg (· / (ε : ℂ)) (Complex.ext (by simp [planeCoord]) (by simp [planeCoord]))
  have hzk : planeCoord c (unzoom c ε (a k)) / ε = a k := by rw [← hz, zoom_unzoom c hε.ne']
  have hn : strip ∈ 𝓝 (unzoom c ε (a k)) := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (hc.interior _ hp.le)) fun x hx => ⟨Ioo_subset_Icc_self hx.1, mem_univ _⟩
  have hopen := (isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hp
  obtain ⟨w, hw0, hw⟩ := hasDerivAt_prod_sub ha k
  have hfd : HasDerivAt (fun z : ℂ => ∏ j, (z / ε - a j)) (w * (1 / ε))
      (planeCoord c (unzoom c ε (a k))) :=
    HasDerivAt.comp_of_eq (h := fun z : ℂ => z / ε) (h₂ := fun z => ∏ j, (z - a j)) _ hw
      ((hasDerivAt_id _).div_const _) hzk.symm
  obtain ⟨h1, h2⟩ := inverse_fderiv_apply_of_eq_zero (C := N) (C' := fun _ => 1)
    (M := lowerField r r' a c ρ ε N)
    ((h.contDiffOn.contDiffAt hopen).differentiableAt (by simp)) (differentiableAt_const _)
    (ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective _ hp)) isUnit_one hfd.differentiableAt
    (Finset.prod_eq_zero (Finset.mem_univ k) (sub_eq_zero.2 hzk)) (by
      filter_upwards [hopen] with x hx
      rw [lowerField_of_lt hx, one_mul, hz])
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  refine ⟨_, h1, _, mul_ne_zero hw0 (one_div_ne_zero hε'), fun u => ?_⟩
  rw [fderivWithin_of_mem_nhds hn, ← hfd.deriv, ← h2, Ring.inverse_one]
  rfl

/-- Inside the disc the field carries the one operator to the other. -/
private theorem operator_lower (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hc : IsNode J r c ρ)
    (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε) (hR : R * ε < ρ) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ stripSections d) {q : ℝ × ℝ} (hq : StripRep.distFrom c q < ρ) :
    r.operator J (fun q => lowerField r r' a c ρ ε N q (ξ q)) q =
      lowerField r r' a c ρ ε N q (r'.operator J ξ q) := by
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self (hc.interior q hq.le).1, mem_univ _⟩
  have hopen : IsOpen {q | StripRep.distFrom c q < ρ} :=
    isOpen_lt (continuous_distFrom c) continuous_const
  have hdisc : {q | StripRep.distFrom c q < ρ} ⊆ strip := fun x hx =>
    ⟨Ioo_subset_Icc_self (hc.interior x (le_of_lt hx)).1, mem_univ _⟩
  have hu (x) (hx : StripRep.distFrom c x < ρ) : IsUnit (N x) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective x hx)
  -- the section in the frame of the sphere
  let η (z : ℂ) : Fin d → ℂ := Ring.inverse (N (unzoom c ε z)) (ξ (unzoom c ε z))
  have hη : ContDiffOn ℝ ∞ η (unzoom c ε ⁻¹' {q | StripRep.distFrom c q < ρ}) := by
    have h1 : ContDiffOn ℝ ∞ (fun x => Ring.inverse (N x)) {q | StripRep.distFrom c q < ρ} :=
      fun x hx => by
        obtain ⟨u, hu⟩ := hu x hx
        exact (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse
          (N x)).comp_contDiffWithinAt x (h.contDiffOn x hx)
    exact (h1.clm_apply (hξ.1.2.1.mono hdisc)).comp (contDiff_unzoom c ε).contDiffOn fun _ h => h
  have hU := hopen.preimage (contDiff_unzoom c ε).continuous
  have hqU : zoom c ε q ∈ unzoom c ε ⁻¹' {q | StripRep.distFrom c q < ρ} := by
    rwa [mem_preimage, unzoom_zoom c hε.ne']
  have e1 : r'.operator J ξ q = ε⁻¹ • N q (sphereOperator η (zoom c ε q)) := by
    rw [← h.operator_eq hc hU hη hq hqU]
    refine operator_congr hqs (mem_nhdsWithin_of_mem_nhds ?_)
    filter_upwards [hopen.mem_nhds hq] with x hx
    show ξ x = N x (Ring.inverse (N (unzoom c ε (zoom c ε x))) (ξ (unzoom c ε (zoom c ε x))))
    rw [unzoom_zoom c hε.ne']
    exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu x hx)) (ξ x)).symm
  have e2 : sphereOperator (fun z => lowerField r r' a c ρ ε N (unzoom c ε z) (ξ (unzoom c ε z)))
      (zoom c ε q) = firstScale d (∏ k, (zoom c ε q - a k)) (sphereOperator η (zoom c ε q)) := by
    rw [← sphereOperator_firstScale (P := fun z => ∏ k, (z - a k))
      ((hη.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)) (by fun_prop)]
    refine sphereOperator_congr ?_
    filter_upwards [hU.mem_nhds hqU] with z hz
    rw [lowerField_of_lt hz, zoom_unzoom c hε.ne']
    rfl
  rw [sphereOperator_comp_unzoom (ξ := fun q => lowerField r r' a c ρ ε N q (ξ q)),
    unzoom_zoom c hε.ne'] at e2
  · rw [hc.operator_eq _ hq, e1, map_smul, ← inv_smul_smul₀ hε.ne' (_ + _), e2, lowerField_of_lt hq]
    refine congrArg (ε⁻¹ • firstScale d _ ·) ?_
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu q hq)) _).symm
  · rw [unzoom_zoom c hε.ne']
    exact (((h.contDiffOn_lowerField hr hr' hc haR hε hR).clm_apply hξ.1.2.1).contDiffAt
      (mem_of_superset (hopen.mem_nhds hq) hdisc)).differentiableAt (by simp)

/-- **A disk is a sphere sum of the disk with a small sphere of negative Chern number spliced
in.** -/
theorem isSphereSum_lower (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (hc : IsNode J r c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R)
    (hε : 0 < ε) (hR : R * ε < ρ) :
    r'.IsSphereSum J r (lowerField r r' a c ρ ε N) (fun k => unzoom c ε (a k))
      fun _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) 0 :=
  have hp : ∀ k, StripRep.distFrom c (unzoom c ε (a k)) < ρ := fun k => by
    rw [distFrom_unzoom c hε]
    nlinarith [haR k]
  have hf : ∀ q v, frameChange r' r 0 q v = r.coframe q (r'.frame q v) := fun q v => by
    simp [frameChange]
  have hu : ∀ q, StripRep.distFrom c q < ρ → IsUnit (N q) := fun q hq =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hq)
  have hM : ∀ k, lowerField r r' a c ρ ε N (unzoom c ε (a k)) =
      1 * firstScale d 0 * Ring.inverse (N (unzoom c ε (a k))) := fun k => by
    rw [lowerField_of_lt (hp k), zoom_unzoom c hε.ne',
      Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (a k)), one_mul]
  {
  almostComplex := hJ.1
  isFramed := ⟨⟨hr'.2.1, hr'.2.2.1⟩, hr.2.1, hr.2.2.1⟩
  exists_sphere := by
    obtain ⟨S', hS'⟩ := exists_isSpliced hc.pos hc.interior (contMDiffOn_map hr').continuousOn
      (contMDiffOn_map hr).continuousOn fun q hq hqρ => (h.map_far q hq hqρ).symm
    refine ⟨S', c, ρ, hS', hp, fun q hq hqρ => ⟨(h.map_far q hq hqρ).symm, ?_⟩⟩
    rw [h.lowerField_of_le hr hr' hc haR hε (hR.le.trans hqρ)]
    simp [frameChange]
  injective := (injective_unzoom hε.ne').comp ha
  contDiffOn := h.contDiffOn_lowerField hr hr' hc haR hε hR
  map_complexStructure q hq w := by
    rcases lt_or_ge (StripRep.distFrom c q) ρ with hlt | hge
    · obtain ⟨u, rfl⟩ := (h.bijective q hlt).2 w
      have h1 (u) : Ring.inverse (N q) (N q u) = u :=
        DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu q hlt)) u
      rw [hc.complexFrame q hlt.le, lowerField_of_lt hlt]
      refine (congrArg _ (h.complexFrame q hlt u)).trans ?_
      show firstScale d _ (Ring.inverse (N q) (N q _)) =
        Complex.I • firstScale d _ (Ring.inverse (N q) (N q u))
      rw [h1, h1, commute_mulI_iff.1 (commute_firstScale_mulI _)]
    · rw [h.lowerField_of_le hr hr' hc haR hε (hR.le.trans hge)]
      have e := (h.map_far q hq hge).symm
      have h1 : ∀ v, r'.frame q (r'.coframe q v) = v := fun v =>
        DFunLike.congr_fun (hr'.2.1 q hq).1 v
      have h2 : ∀ v, r.frame q (r.coframe q v) = v := fun v => DFunLike.congr_fun (hr.2.1 q hq).1 v
      rw [hf, hf]
      exact ((congrArg (r.coframe q) (h1 (GLUB.flatPath J q.1 (r'.map q) (r'.frame q w)))).trans
        (congrArg (fun y => r.coframe q (GLUB.flatPath J q.1 y (r'.frame q w))) e.symm)).trans
        (congrArg (fun v => r.coframe q (GLUB.flatPath J q.1 (r.map q) v))
          (h2 (r'.frame q w)).symm)
  bijective q hq hqp := by
    rcases lt_or_ge (StripRep.distFrom c q) ρ with hlt | hge
    · rw [lowerField_of_lt hlt]
      refine ContinuousLinearMap.isUnit_iff_bijective.1 ((isUnit_firstScale
        (Finset.prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 fun e => ?_)).mul
          (hu q hlt).ringInverse)
      exact hqp ⟨k, show unzoom c ε (a k) = q by rw [← e, unzoom_zoom c hε.ne']⟩
    · rw [h.lowerField_of_le hr hr' hc haR hε (hR.le.trans hge)]
      have hu : IsUnit (r.coframe q) :=
        ⟨⟨r.coframe q, r.frame q, (hr.2.1 q hq).2, (hr.2.1 q hq).1⟩, rfl⟩
      rw [show frameChange r' r 0 q = r.coframe q * r'.frame q from ContinuousLinearMap.ext (hf q)]
      exact ContinuousLinearMap.isUnit_iff_bijective.1 (hu.mul (isUnit_frame hr' hq))
  surjective k z := ⟨Pi.single 0 z, by simp⟩
  eq_zero_iff k w := by
    rw [hM k, ← apply_eq_zero_iff_mem_range (hu _ (hp k)) isUnit_one, Ring.inverse_one]
    rfl
  simpleZero k := by
    obtain ⟨w, h1, z, hz, h2⟩ := h.exists_simpleZero hc ha hε (hp k)
    refine ⟨w, h1, (h2 (1, 0)).trans_ne (by simpa using hz), (h2 (0, 1)).trans ?_⟩
    refine Eq.trans ?_ (congrArg (Complex.I * ·) (h2 (1, 0)).symm)
    simp
  apply_complexStructure k w := by
    rw [hc.complexFrame _ (hp k).le]
    rfl
  operator_comp ξ hξ := by
    funext q
    by_cases hq : q ∈ strip
    swap
    · simp only [StripRep.operator, if_neg hq, map_zero]
    rcases lt_or_ge (StripRep.distFrom c q) ρ with hlt | hge
    · exact h.operator_lower hr hr' hc haR hε hR hξ hlt
    · have hlt : R * ε < StripRep.distFrom c q := hR.trans_le hge
      have h1 (q) (hq : q ∈ strip) (v) : r'.frame q (r'.coframe q v) = v :=
        DFunLike.congr_fun (hr'.2.1 q hq).1 v
      have h2 (q) (hq : q ∈ strip) (v) : r'.coframe q (r'.frame q v) = v :=
        DFunLike.congr_fun (hr'.2.1 q hq).2 v
      have h3 (q) (hq : q ∈ strip) (v) : r.frame q (r.coframe q v) = v :=
        DFunLike.congr_fun (hr.2.1 q hq).1 v
      have h4 (q) (hq : q ∈ strip) (v) : r.coframe q (r.frame q v) = v :=
        DFunLike.congr_fun (hr.2.1 q hq).2 v
      have h5 := h.operator_far _ (h.lowerField_mem_stripSections hr hr' hc haR hε hR hξ) q hq hlt
      have h6 : r.reframe r' 0 (fun q => lowerField r r' a c ρ ε N q (ξ q)) =ᶠ[𝓝[strip] q] ξ := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds hlt)] with x hx hxR
        simp only [StripRep.reframe, sub_zero]
        rw [h.lowerField_of_le hr hr' hc haR hε (le_of_lt hxR), hf, h3 x hx, h2 x hx]
      rw [operator_congr hq h6] at h5
      rw [h5, h.lowerField_of_le hr hr' hc haR hε hlt.le, hf]
      simp only [StripRep.reframe, sub_zero]
      rw [h1 q hq, h4 q hq]
  }

end IsSplice

end HeegaardFloer.SphereSplicing
