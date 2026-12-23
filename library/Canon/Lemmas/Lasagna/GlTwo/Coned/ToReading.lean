/-
The reading of a diagram through a frame and twists.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Setup
import Canon.Lemmas.Lasagna.GlTwo.Reading.Basic
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Support
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Readings through frames

A setup for a frame and twists gives a reading of the diagram once the twists fit the links seen
at the places of the inner balls and the output link misses the image of the pole.  Its cone points
are the places, an inner sphere is seen through the twist undone and the direction map of the
frame, and the outer sphere as in the view.

## Main definitions and results

* `ConeSetup.coneMap_of_le`: round a place the map is the sphere seen after the last stage.
* `ConeSetup.toReading`: the reading.
* `Lasagna.GlTwo.exists_reading`: frames and fitting twists give readings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem norm_spaceTime_symm_le (w : R3 × ℝ) : ‖spaceTime.symm w‖ ≤ 2 * ‖w‖ := by
  have h : ‖spaceTime.symm w‖ ^ 2 = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
    rw [Knot.norm_sq_eq_sum_four, Knot.norm_sq_eq_sum_three, spaceTime_symm_apply,
      Real.norm_eq_abs, sq_abs]
    simp
  nlinarith [norm_fst_le w, norm_snd_le w, norm_nonneg w.1, norm_nonneg w.2,
    norm_nonneg (spaceTime.symm w), norm_nonneg w]

theorem upPoint_injective : Injective upPoint := fun y y' h => by
  have e := congrArg (fun u : S3 => spaceTime (u : E4)) h
  simp only [coe_upPoint, map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk,
    smul_eq_mul, mul_one, Prod.mk.injEq] at e
  rw [e.2] at e
  exact Knot.mirrorMap.injective
    (smul_right_injective R3 (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') e.1)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem sphereMap_mem_carrier_iff (i : ι) (x : S3) :
    (D.ball i).sphereMap x ∈ D.surface.carrier ↔ x ∈ (L i).carrier := by
  refine ⟨fun h => ?_, fun h => ((D.crosses' i).1.superset ⟨x, h, rfl⟩).1⟩
  obtain ⟨x', hx', e⟩ := (D.crosses' i).1.subset ⟨h, x, rfl⟩
  obtain ⟨U, -, hUc, -, hinj, -, -⟩ := (D.ball i).exists_open'
  rwa [← Subtype.ext (hinj (hUc (sphere_subset_closedBall x'.2))
    (hUc (sphere_subset_closedBall x.2)) e)]

theorem coe_mem_carrier_iff (D : Lasagna.Diagram L T) (x : S3) :
    (x : E4) ∈ D.surface.carrier ↔ x ∈ T.carrier := by
  refine ⟨fun h => ?_, fun h => (D.crosses_standard'.1.superset ⟨x, h, rfl⟩).1⟩
  obtain ⟨x', hx', e⟩ := D.crosses_standard'.1.subset ⟨h, x, rfl⟩
  rwa [← Subtype.ext (show (x' : E4) = x from e)]

namespace ConeSetup

variable {F : BallFrame P D} {Tw : ι → Twist P} (X : ConeSetup F Tw)

/-- Round a place the map is the inner sphere after the last stage of the twist undone. -/
theorem coneMap_of_le {i : ι} {q : P × (R3 × ℝ)} (h : 2 * ‖offset F i q‖ ≤ X.radius i q.1)
    (hq : q.2 ≠ F.place i q.1) {ξ : S3} (hξ : ‖offset F i q‖⁻¹ • offset F i q = ξ) :
    X.coneMap q = (D.ball i).sphereMap
      (F.coneDir i q.1 (((Tw i).toDiffeo q.1 1).symm ξ)) := by
  have hpos := (X.isRadius' i).pos q.1
  have hr : 0 < ‖offset F i q‖ := norm_pos_iff.2 (offset_ne_zero hq)
  have hnear : X.IsNear i q := by
    show ‖offset F i q‖ < X.radius i q.1
    linarith
  set η : S3 := ((Tw i).toDiffeo q.1 1).symm ξ
  have e : offset F i q = ‖offset F i q‖ • (ξ : E4) := by
    rw [← hξ, smul_inv_smul₀ hr.ne']
  have hs : X.straightMap i q = ‖offset F i q‖ • F.coneLinear i q.1 (η : E4) := by
    have he : spin (Tw i) (X.radius i) (q.1, offset F i q) = ‖offset F i q‖ • (η : E4) := by
      conv_lhs => rw [e]
      exact spin_of_le hpos hr h ξ
    rw [straightMap, he, (X.isRadius' i).straight_of_le (by
      rwa [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 η.2, mul_one]), map_smul,
      F.linearPart_chartMap, ← F.coneLinear_coe]
    rfl
  have hd : ‖X.straightMap i q‖⁻¹ • X.straightMap i q =
      (dirDiffeo (F.coneLinear i q.1) η : E4) := by
    show _ = ‖F.coneLinear i q.1 (η : E4)‖⁻¹ • F.coneLinear i q.1 (η : E4)
    rw [hs, norm_smul, norm_norm, mul_inv, smul_smul, mul_comm ‖offset F i q‖⁻¹, mul_assoc,
      inv_mul_cancel₀ hr.ne', mul_one]
  rw [X.coneMap_of_near hnear, hd]
  exact F.chart_sphere' i q.1 _

/-- The radius of the balls in which the surface is a cone. -/
def ballRadius (p : P) : ℝ :=
  haveI := Fintype.ofFinite ι
  (4 * (1 + ∑ i, ((X.radius i p)⁻¹ + (-(F.place i p).2)⁻¹)))⁻¹

theorem ballRadius_spec (p : P) :
    0 < X.ballRadius p ∧
      ∀ i, 4 * X.ballRadius p ≤ X.radius i p ∧ 4 * X.ballRadius p ≤ -(F.place i p).2 := by
  let := Fintype.ofFinite ι
  have h : ∀ i, 0 < (X.radius i p)⁻¹ ∧ 0 < (-(F.place i p).2)⁻¹ := fun i =>
    ⟨inv_pos.2 ((X.isRadius' i).pos p), inv_pos.2 (neg_pos.2 (F.place_spec i p).1)⟩
  set s := ∑ i, ((X.radius i p)⁻¹ + (-(F.place i p).2)⁻¹)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => (add_pos (h i).1 (h i).2).le
  have e : 4 * X.ballRadius p = (1 + s)⁻¹ := by
    show 4 * (4 * (1 + s))⁻¹ = _
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ four_ne_zero, one_mul]
  refine ⟨show 0 < (4 * (1 + s))⁻¹ by positivity, fun i => ?_⟩
  have hi : (X.radius i p)⁻¹ + (-(F.place i p).2)⁻¹ ≤ s :=
    Finset.single_le_sum (f := fun i => (X.radius i p)⁻¹ + (-(F.place i p).2)⁻¹)
      (fun i _ => (add_pos (h i).1 (h i).2).le) (Finset.mem_univ i)
  rw [e]
  exact ⟨inv_le_of_inv_le₀ ((X.isRadius' i).pos p) (by linarith [(h i).2]),
    inv_le_of_inv_le₀ (neg_pos.2 (F.place_spec i p).1) (by linarith [(h i).1])⟩

theorem continuous_ballRadius : Continuous X.ballRadius := by
  let := Fintype.ofFinite ι
  refine (continuous_const.mul (continuous_const.add
    (continuous_finsetSum _ fun i _ => ?_))).inv₀ fun p => (inv_pos.1 (X.ballRadius_spec p).1).ne'
  exact ((X.isRadius' i).contDiff.continuous.inv₀ fun p => ((X.isRadius' i).pos p).ne').add
    ((F.contDiff_placeOf i).continuous.snd.neg.inv₀ fun p =>
      (neg_pos.2 (F.place_spec i p).1).ne')

theorem two_mul_offset_le {i : ι} {q : P × (R3 × ℝ)}
    (h : dist q.2 (F.place i q.1) < X.ballRadius q.1) :
    2 * ‖offset F i q‖ ≤ X.radius i q.1 := by
  have h1 : ‖offset F i q‖ ≤ 2 * ‖q.2 - F.place i q.1‖ := norm_spaceTime_symm_le _
  rw [dist_eq_norm] at h
  linarith [((X.ballRadius_spec q.1).2 i).1]

theorem isNear_of_dist_lt {i : ι} {q : P × (R3 × ℝ)}
    (h : dist q.2 (F.place i q.1) < X.ballRadius q.1) : X.IsNear i q := by
  have h1 := X.two_mul_offset_le h
  show ‖offset F i q‖ < X.radius i q.1
  linarith [(X.isRadius' i).pos q.1, norm_nonneg (offset F i q)]

theorem ballRadius_le_dist (p : P) {i j : ι} (hij : i ≠ j) :
    X.ballRadius p ≤ dist (F.place i p) (F.place j p) := by
  refine not_lt.1 fun h => hij ?_
  refine X.eq_of_isNear (q := (p, F.place i p)) ?_ (X.isNear_of_dist_lt (q := (p, F.place i p)) h)
  exact X.isNear_of_dist_lt (q := (p, F.place i p)) (by simpa using (X.ballRadius_spec p).1)

theorem isOff_of_dist_lt {i : ι} {q : P × (R3 × ℝ)}
    (h : dist q.2 (F.place i q.1) < X.ballRadius q.1) (hne : q.2 ≠ F.place i q.1) :
    IsOff F q := fun j e => by
  rcases eq_or_ne j i with rfl | hji
  · exact hne e
  · rw [e] at h
    exact absurd h (not_lt.2 (X.ballRadius_le_dist q.1 hji))

omit X in
theorem inv_norm_smul_offset {i : ι} {q : P × (R3 × ℝ)} (h : (F.place i q.1).2 < q.2.2) :
    ‖offset F i q‖⁻¹ • offset F i q =
      (upPoint (Knot.mirrorMap (slopeFrom (F.place i q.1) q.2)) : E4) :=
  inv_norm_smul_spaceTime_symm (q.2.1 - (F.place i q.1).1) (sub_pos.2 h)

omit [Finite ι] X in
theorem gamma_symm_skyPoint {i : ι} {p : P} {s : R3} (hs : ‖Knot.mirrorMap s‖ ≤ 1) :
    ((Tw i).toDiffeo p 1).symm (upPoint (Knot.mirrorMap s)) =
      ((Tw i).gamma p).symm (skyPoint s) :=
  (Tw i).toDiffeo_symm_upPoint p hs

variable (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
include hfit

/-- Round a place the surface is the cone on the link, and its slopes are below `1`. -/
theorem mem_cone_iff {i : ι} {q : P × (R3 × ℝ)}
    (h : dist q.2 (F.place i q.1) < X.ballRadius q.1) :
    (IsOff F q ∧ X.coneMap q ∈ D.surface.carrier ↔ (F.place i q.1).2 < q.2.2 ∧
      F.coneDir i q.1 (((Tw i).gamma q.1).symm (skyPoint (slopeFrom (F.place i q.1) q.2))) ∈
        (L i).carrier) ∧
    (IsOff F q → X.coneMap q ∈ D.surface.carrier →
      ‖Knot.mirrorMap (slopeFrom (F.place i q.1) q.2)‖ < 1) := by
  set c := F.place i q.1
  have key : IsOff F q → X.coneMap q ∈ D.surface.carrier → c.2 < q.2.2 ∧
      ‖Knot.mirrorMap (slopeFrom c q.2)‖ < 1 ∧
      F.coneDir i q.1 (((Tw i).gamma q.1).symm (skyPoint (slopeFrom c q.2))) ∈
        (L i).carrier := fun hq hS => by
    have hr : 0 < ‖offset F i q‖ := norm_pos_iff.2 (offset_ne_zero (hq i))
    set ξ : S3 := ⟨‖offset F i q‖⁻¹ • offset F i q, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])⟩
    rw [X.coneMap_of_le (X.two_mul_offset_le h) (hq i) (ξ := ξ) rfl,
      sphereMap_mem_carrier_iff] at hS
    obtain ⟨y, hy, e, e'⟩ := (hfit i q.1).toDiffeo_apply hS
    rw [Diffeomorph.apply_symm_apply] at e'
    have ht : 0 < q.2.2 - c.2 := by
      have h3 := upPoint_apply_three_pos y
      rw [← e'] at h3
      simp only [ξ, offset, spaceTime_symm_apply] at h3
      simp at h3
      exact pos_of_mul_pos_right h3 (inv_nonneg.2 (norm_nonneg _))
    have e2 : y = Knot.mirrorMap (slopeFrom c q.2) :=
      upPoint_injective (e'.symm.trans (Subtype.ext (inv_norm_smul_offset (sub_pos.1 ht))))
    refine ⟨sub_pos.1 ht, e2 ▸ hy, ?_⟩
    rw [show skyPoint (slopeFrom c q.2) = Knot.stereoInv y by rw [e2]; rfl, e,
      Diffeomorph.symm_apply_apply]
    exact hS
  refine ⟨⟨fun ⟨hq, hS⟩ => ⟨(key hq hS).1, (key hq hS).2.2⟩, fun ⟨ht, hL⟩ => ?_⟩,
    fun hq hS => (key hq hS).2.1⟩
  have hne : q.2 ≠ c := fun e => by rw [e] at ht; exact lt_irrefl _ ht
  refine ⟨X.isOff_of_dist_lt h hne, ?_⟩
  obtain ⟨y, hy, e, -⟩ := (hfit i q.1).toDiffeo_apply hL
  rw [Diffeomorph.apply_symm_apply] at e
  rw [Knot.stereoInv_injective e] at hy
  rw [X.coneMap_of_le (X.two_mul_offset_le h) hne (inv_norm_smul_offset ht),
    sphereMap_mem_carrier_iff, gamma_symm_skyPoint hy.le]
  exact hL

/-- Near a point of the cone the map is the inner sphere seen from the place. -/
theorem eventually_coneMap_eq {i : ι} {p : P} {z : R3 × ℝ}
    (h : dist z (F.place i p) < X.ballRadius p) (hq : IsOff F (p, z))
    (hS : X.coneMap (p, z) ∈ D.surface.carrier) :
    ∀ᶠ q in 𝓝 (p, z), X.coneMap q = (D.ball i).sphereMap
      (F.coneDir i q.1 (((Tw i).gamma q.1).symm (skyPoint (slopeFrom (F.place i q.1) q.2)))) := by
  obtain ⟨hiff, hlt⟩ := X.mem_cone_iff hfit (q := (p, z)) h
  have ht := (hiff.1 ⟨hq, hS⟩).1
  have hc : Continuous fun q : P × (R3 × ℝ) => F.place i q.1 :=
    (F.contDiff_placeOf i).continuous.comp continuous_fst
  have h1 : ∀ᶠ q in 𝓝 (p, z), dist q.2 (F.place i q.1) < X.ballRadius q.1 :=
    (continuous_snd.dist hc).continuousAt.eventually_lt
      (X.continuous_ballRadius.comp continuous_fst).continuousAt h
  have h2 : ∀ᶠ q in 𝓝 (p, z), (F.place i q.1).2 < q.2.2 :=
    hc.snd.continuousAt.eventually_lt continuous_snd.snd.continuousAt ht
  have hsl : ContinuousAt (fun q : P × (R3 × ℝ) => slopeFrom (F.place i q.1) q.2) (p, z) :=
    ((continuous_snd.snd.sub hc.snd).continuousAt.inv₀ (sub_pos.2 ht).ne').smul
      (continuous_snd.fst.sub hc.fst).continuousAt
  have h3 : ∀ᶠ q in 𝓝 (p, z), ‖Knot.mirrorMap (slopeFrom (F.place i q.1) q.2)‖ < 1 :=
    (Knot.mirrorMap.continuous.continuousAt.comp hsl).norm.eventually_lt_const (hlt hq hS)
  filter_upwards [h1, h2, h3] with q h1 h2 h3
  have hne : q.2 ≠ F.place i q.1 := fun e => by rw [e] at h2; exact lt_irrefl _ h2
  rw [X.coneMap_of_le (X.two_mul_offset_le h1) hne (inv_norm_smul_offset h2),
    gamma_symm_skyPoint h3.le]

omit hfit

/-- At nonnegative times the map is the view. -/
theorem coneMap_of_nonneg {q : P × (R3 × ℝ)} (hq : 0 ≤ q.2.2) :
    IsOff F q ∧ X.coneMap q = (F.view.output q.1 (skyPoint q.2.1) : E4) := by
  have hy : ∀ i, (q.1, F.view.toFun q) ∉ collarDom F X.width i := fun i hi =>
    (X.isWidth'.norm_lt hi).ne (F.view.norm_eq_one q.1 hq)
  refine ⟨fun i e => ?_, ?_⟩
  · have := (F.place_spec i q.1).1
    rw [← e] at this
    linarith
  · rw [X.coneMap_of_far fun i hi => hy i (X.view_of_near hi).1,
      X.isWidth'.collapse_of_far fun hmem => by
        obtain ⟨i, hi, -⟩ := mem_iUnion.1 hmem
        exact hy i hi]
    exact F.view.top' q.1 q.2 hq

/-- A point whose view is outside the collars goes to its view. -/
theorem coneMap_of_notMem {q : P × (R3 × ℝ)}
    (h : (q.1, F.view.toFun q) ∉ innerCollar F X.width) : X.coneMap q = F.view.toFun q := by
  rw [X.coneMap_of_far fun i hi => h (mem_iUnion.2 ⟨i, (X.view_of_near hi).1, by
    linarith [(X.view_of_near hi).2.1, X.isWidth'.pos q.1]⟩), X.isWidth'.collapse_of_far h]

/-- Far away the map misses the surface. -/
theorem exists_notMem_carrier (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier) (p₀ : P) :
    ∃ U ∈ 𝓝 p₀, ∃ R, ∀ p ∈ U, ∀ z : R3 × ℝ, R ≤ ‖z.1‖ ∨ z.2 ≤ -R →
      X.coneMap (p, z) ∉ D.surface.carrier := by
  set y₀ : E4 := (F.view.output p₀ Pole.pole : E4)
  set s : Set (P × E4) := (innerCollar F X.width)ᶜ ∩ Prod.snd ⁻¹' D.surface.carrierᶜ
  have hs : IsOpen s := X.isWidth'.isClosed_innerCollar.isOpen_compl.inter
    ((Surface.isCompact_points D.surface).isClosed.isOpen_compl.preimage continuous_snd)
  have hmem : (p₀, y₀) ∈ s := ⟨fun h => by
    obtain ⟨i, hi, -⟩ := mem_iUnion.1 h
    exact (X.isWidth'.norm_lt hi).ne (mem_sphere_zero_iff_norm.1 (F.view.output p₀ Pole.pole).2),
    fun h => hpole p₀ ((coe_mem_carrier_iff D _).1 h)⟩
  obtain ⟨U₁, hU₁, W, hW, hsub⟩ := mem_nhds_prod_iff.1 (hs.mem_nhds hmem)
  obtain ⟨U₂, hU₂, R, hR⟩ := F.view.far' p₀ W hW
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, R, fun p hp z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hsub (a := (p, F.view.toFun (p, z))) ⟨hp.1, hR p hp.2 z hz⟩
  rw [X.coneMap_of_notMem (q := (p, z)) h1]
  exact h2

variable (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier)
include hfit hpole

/-- **The reading of a setup.** -/
def toReading : Reading P D where
  dom := {q | IsOff F q}
  isOpen_dom' := by
    simp only [IsOff, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isClosed_eq continuous_snd
      ((F.contDiff_placeOf i).continuous.comp continuous_fst)).isOpen_compl
  toFun := X.coneMap
  contDiffOn' q hq := (X.contDiffAt_coneMap hq).contDiffWithinAt
  mem_region' q hq := X.coneMap_mem hq
  transversal' q hq hS U g hg hU y := by
    obtain ⟨v, hv⟩ := X.surjective_coneMap (p := q.1) (z := q.2) hq hg hU hS y
    refine ⟨v, ?_⟩
    have h := ((X.contDiffAt_coneMap hq).differentiableAt (by simp)).hasFDerivAt.comp q.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    rw [show fderiv ℝ (fun u => X.coneMap (q.1, u)) q.2 = _ from h.fderiv] at hv
    exact hv
  centre i p := F.place i p
  centre_contDiff' := F.contDiff_placeOf
  eta := X.ballRadius
  eta_continuous' := X.continuous_ballRadius
  eta_pos' p := (X.ballRadius_spec p).1
  separated' p _ _ h := X.ballRadius_le_dist p h
  centre_add_neg' p i := by
    linarith [((X.ballRadius_spec p).2 i).2, (X.ballRadius_spec p).1]
  tilt _ := 1
  tilt_contDiff' := contDiff_const
  tilt_pos' _ := one_pos
  ne_centre' q hq _ i := hq i
  isClosed' := by
    have ho : IsOpen ({q | IsOff F q} ∩ X.coneMap ⁻¹' D.surface.carrierᶜ) :=
      ContinuousOn.isOpen_inter_preimage
        (fun q hq => (X.contDiffAt_coneMap hq).continuousAt.continuousWithinAt)
        (by
          simp only [IsOff, ofPred_forall]
          exact isOpen_iInter_of_finite fun i => (isClosed_eq continuous_snd
            ((F.contDiff_placeOf i).continuous.comp continuous_fst)).isOpen_compl)
        (Surface.isCompact_points D.surface).isClosed.isOpen_compl
    convert ho.isClosed_compl using 1
    ext q
    simp only [IsOff, mem_union, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage,
      not_and_or, not_not, not_forall]
    by_cases h : ∃ i, q.2 = F.place i q.1
    · simp [h]
    · have h' : ∀ i, q.2 ≠ F.place i q.1 := not_exists.1 h
      simp [h']
  bounded' p₀ := by
    obtain ⟨U, hU, R, h⟩ := X.exists_notMem_carrier hpole p₀
    exact ⟨U, hU, ⟨-R, fun p hp t ht x _ => h p hp (x, t) (Or.inr ht)⟩, fun R' => ⟨R,
      fun p hp t _ x _ hS => le_of_not_ge fun hx => h p hp (x, t) (Or.inl hx) hS⟩⟩
  above' p i z hq hS hd := by
    obtain ⟨hiff, hlt⟩ := X.mem_cone_iff hfit (q := (p, z)) hd
    have ht : 0 < z.2 - (F.place i p).2 := sub_pos.2 (hiff.1 ⟨hq, hS⟩).1
    have hs := hlt hq hS
    rw [norm_mirrorMap, slopeFrom, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
      inv_mul_lt_iff₀ ht, mul_one] at hs
    rw [one_mul, Prod.dist_eq, dist_eq_norm, dist_eq_norm, Real.norm_of_nonneg ht.le]
    exact max_le hs.le le_rfl
  input i p := ((Tw i).gamma p).symm.trans (F.coneDir i p)
  input_preserves' i p :=
    ((Tw i).preserves_gamma p).diffeomorph_symm.diffeomorph_trans (F.preserves_coneDir i p)
  input_contMDiff' i := ContMDiff.comp (g := fun q : P × S3 => F.coneDir i q.1 q.2)
    (f := fun q : P × S3 => (q.1, ((Tw i).gamma q.1).symm q.2)) (F.contMDiff_coneDir i)
    (contMDiff_fst.prodMk (Tw i).contMDiff_gamma_symm)
  input_symm_contMDiff' i := ContMDiff.comp (g := fun q : P × S3 => (Tw i).gamma q.1 q.2)
    (f := fun q : P × S3 => (q.1, (F.coneDir i q.1).symm q.2)) (Tw i).contMDiff_gamma
    (contMDiff_fst.prodMk (F.contMDiff_coneDir_symm i))
  mem_germ' p i z hd := (X.mem_cone_iff hfit (q := (p, z)) hd).1
  germ' p i z hd hq hS := X.eventually_coneMap_eq hfit hd hq hS
  output := F.view.output
  output_preserves' := F.view.output_preserves'
  output_contMDiff' := F.view.output_contMDiff'
  output_symm_contMDiff' := F.view.output_symm_contMDiff'
  mem_top' p z hz := by
    obtain ⟨h1, h2⟩ := X.coneMap_of_nonneg (q := (p, z)) hz
    rw [mem_ofPred_eq, and_iff_right h1, h2]
    exact coe_mem_carrier_iff D _
  top' p z hz _ _ :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_snd.snd).mem_nhds hz)
      fun q hq => (X.coneMap_of_nonneg (le_of_lt hq)).2

end ConeSetup

/-- **Frames and fitting twists give readings.** -/
theorem exists_reading [FiniteDimensional ℝ P] (F : BallFrame P D) (Tw : ι → Twist P)
    (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
    (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier) :
    ∃ Ψ : Reading P D, Ψ.centre = F.place ∧
      (∀ i p, Ψ.input i p = ((Tw i).gamma p).symm.trans (F.coneDir i p)) ∧
      Ψ.output = F.view.output := by
  obtain ⟨X⟩ := exists_coneSetup F Tw
  exact ⟨X.toReading hfit hpole, rfl, fun _ _ => rfl, rfl⟩

end Lasagna.GlTwo

end
