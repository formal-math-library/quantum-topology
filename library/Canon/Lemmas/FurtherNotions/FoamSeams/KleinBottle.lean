/-
A Klein bottle in space-time.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.InstantonFloer.Webs.FoamSphere
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.FoamSeams.Planes

/-!
# A Klein bottle in space-time

A circle of radius `1/8` is carried around a circle of radius `1/4` and turned by half a turn on the
way, in the plane at right angles to the one of the large circle.  The surface that it sweeps out is
smooth and closed.  A frame of tangent vectors that is carried along the large circle comes back
with the opposite orientation.

## Main results

* `FurtherNotions.FoamSeams.kleinSet`: the Klein bottle.
* `FurtherNotions.FoamSeams.hasLocalModel_kleinSet`: it is a smooth surface.
* `FurtherNotions.FoamSeams.exists_reversing_frame`: a loop that reverses orientation.
-/

open Set Filter Topology InstantonWeb
open InstantonWeb.FoamSphere (vec vec_zero vec_one vec_two event_ext)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.FoamSeams

/-- The first complex coordinate of an event, with `(1/2, 0)` at the origin. -/
def firstCoord (q : SpaceTime) : ℂ := ⟨q.1 - 1 / 2, q.2 0⟩

/-- The second complex coordinate of an event. -/
def secondCoord (q : SpaceTime) : ℂ := ⟨q.2 1, q.2 2⟩

/-- The event with the given complex coordinates. -/
def ofCoords (z w : ℂ) : SpaceTime := (z.re + 1 / 2, vec z.im w.re w.im)

@[simp] theorem firstCoord_ofCoords (z w : ℂ) : firstCoord (ofCoords z w) = z :=
  Complex.ext (by simp [firstCoord, ofCoords]) rfl

@[simp] theorem secondCoord_ofCoords (z w : ℂ) : secondCoord (ofCoords z w) = w := rfl

@[simp] theorem ofCoords_coords (q : SpaceTime) : ofCoords (firstCoord q) (secondCoord q) = q :=
  event_ext (by simp [firstCoord, ofCoords]) rfl rfl rfl

theorem continuous_firstCoord : Continuous firstCoord := by
  have h : Continuous fun q : SpaceTime => q.2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_snd
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_fst.sub continuous_const).prodMk h)

theorem continuous_secondCoord : Continuous secondCoord := by
  have h (i : Fin 3) : Continuous fun q : SpaceTime => q.2 i :=
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h 1).prodMk (h 2))

/-- The Klein bottle: the second coordinate is a multiple of a square root of the first one, so that
it is turned by half a turn when the first one turns once. -/
def kleinSet : Set SpaceTime :=
  {q | (‖firstCoord q‖ - 1 / 4) ^ 2 + ‖secondCoord q‖ ^ 2 = 1 / 64 ∧
    secondCoord q ^ 2 * ‖firstCoord q‖ = ‖secondCoord q‖ ^ 2 * firstCoord q}

/-- The large circle stays away from its centre and from the ends of the slab. -/
theorem norm_firstCoord_mem {q : SpaceTime} (hq : q ∈ kleinSet) :
    ‖firstCoord q‖ ∈ Icc (1 / 8 : ℝ) (3 / 8) := by
  have h := hq.1
  constructor <;> nlinarith [sq_nonneg ‖secondCoord q‖]

theorem time_mem_Icc {q : SpaceTime} (hq : q ∈ kleinSet) : q.1 ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
  have h := (Complex.abs_re_le_norm (firstCoord q)).trans (norm_firstCoord_mem hq).2
  rw [abs_le] at h
  change -(3 / 8) ≤ q.1 - 1 / 2 ∧ q.1 - 1 / 2 ≤ 3 / 8 at h
  constructor <;> linarith [h.1, h.2]

/-- The Klein bottle is compact. -/
theorem isCompact_kleinSet : IsCompact kleinSet := by
  have h1 := continuous_firstCoord
  have h2 := continuous_secondCoord
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))) ?_
  refine (Metric.isBounded_closedBall (x := (0 : SpaceTime)) (r := 1)).subset fun q hq => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  obtain ⟨a, b⟩ := time_mem_Icc hq
  refine max_le (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith) ?_
  have h3 : ‖q.2‖ ^ 2 = (firstCoord q).im ^ 2 + ‖secondCoord q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
    simp [firstCoord, secondCoord]
    ring
  have h4 : (firstCoord q).im ^ 2 ≤ ‖firstCoord q‖ ^ 2 :=
    sq_le_sq.2 (by rw [abs_norm]; exact Complex.abs_im_le_norm _)
  have h5 := (norm_firstCoord_mem hq).2
  have h6 := hq.1
  nlinarith [norm_nonneg q.2, norm_nonneg (firstCoord q), sq_nonneg (‖firstCoord q‖ - 1 / 4)]

/-! ### Coordinates around the bottle -/

/-- The first complex coordinate of the tube about the large circle: `q.1` is the angle along the
circle and `(q.2 0, q.2 1)` are polar coordinates across it. -/
def tubeFirst (u : SpaceTime) : ℂ :=
  ((1 / 4 + u.2 1 * Real.cos (u.2 0) : ℝ) : ℂ) * Complex.exp ((u.1 : ℝ) * Complex.I)

/-- The second complex coordinate of the tube, turned by half the angle. -/
def tubeSecond (u : SpaceTime) : ℂ :=
  (((u.2 1 * Real.sin (u.2 0) : ℝ) : ℂ) + (u.2 2 : ℝ) * Complex.I) *
    Complex.exp ((u.1 / 2 : ℝ) * Complex.I)

/-- The tube about the large circle. -/
def tube (u : SpaceTime) : SpaceTime := ofCoords (tubeFirst u) (tubeSecond u)

theorem norm_tubeFirst {u : SpaceTime} (hu : |u.2 1| < 1 / 4) :
    ‖tubeFirst u‖ = 1 / 4 + u.2 1 * Real.cos (u.2 0) := by
  rw [tubeFirst, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg]
  have h := abs_mul (u.2 1) (Real.cos (u.2 0))
  have h1 := Real.abs_cos_le_one (u.2 0)
  have h2 := neg_abs_le (u.2 1 * Real.cos (u.2 0))
  have h3 := mul_le_of_le_one_right (abs_nonneg (u.2 1)) h1
  linarith

theorem norm_sq_tubeSecond (u : SpaceTime) :
    ‖tubeSecond u‖ ^ 2 = (u.2 1 * Real.sin (u.2 0)) ^ 2 + u.2 2 ^ 2 := by
  rw [tubeSecond, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.sq_norm,
    Complex.normSq_add_mul_I]

/-- In the coordinates of the tube the bottle is given by two equations. -/
theorem tube_mem_kleinSet_iff {u : SpaceTime} (h0 : 0 < u.2 1) (h1 : u.2 1 < 1 / 4) :
    tube u ∈ kleinSet ↔ u.2 1 = 1 / 8 ∧ u.2 2 = 0 := by
  have hn := norm_tubeFirst (u := u) (by rwa [abs_of_pos h0])
  have hR : 0 < 1 / 4 + u.2 1 * Real.cos (u.2 0) := by
    have := Real.neg_one_le_cos (u.2 0)
    nlinarith
  have hcs := Real.cos_sq_add_sin_sq (u.2 0)
  have he : Complex.exp ((u.1 / 2 : ℝ) * Complex.I) ^ 2 = Complex.exp ((u.1 : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hE : Complex.exp ((u.1 : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [kleinSet, mem_ofPred_eq, tube, firstCoord_ofCoords, secondCoord_ofCoords, hn,
    norm_sq_tubeSecond]
  have h2 : tubeSecond u ^ 2 * ((1 / 4 + u.2 1 * Real.cos (u.2 0) : ℝ) : ℂ) =
      (((u.2 1 * Real.sin (u.2 0)) ^ 2 + u.2 2 ^ 2 : ℝ) : ℂ) * tubeFirst u ↔ u.2 2 = 0 := by
    rw [tubeSecond, tubeFirst, mul_pow, he]
    constructor
    · intro h
      have hR' : ((1 / 4 + u.2 1 * Real.cos (u.2 0) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
      have h3 : (((u.2 1 * Real.sin (u.2 0) : ℝ) : ℂ) + (u.2 2 : ℝ) * Complex.I) ^ 2 =
          (((u.2 1 * Real.sin (u.2 0)) ^ 2 + u.2 2 ^ 2 : ℝ) : ℂ) := by
        refine mul_right_cancel₀ (mul_ne_zero hE hR') ?_
        linear_combination h
      have h4 := congrArg Complex.re h3
      simp [sq] at h4
      nlinarith [sq_nonneg (u.2 2)]
    · intro h
      rw [h]
      push_cast
      ring
  have h3 : ((‖tubeSecond u‖ : ℝ) : ℂ) ^ 2 =
      (((u.2 1 * Real.sin (u.2 0)) ^ 2 + u.2 2 ^ 2 : ℝ) : ℂ) := by
    rw [← norm_sq_tubeSecond]
    push_cast
    rfl
  rw [h3, h2]
  refine and_congr_left fun hw => ?_
  rw [hw]
  constructor
  · intro h
    have : (u.2 1 - 1 / 8) * (u.2 1 + 1 / 8) = 0 := by linear_combination h - u.2 1 ^ 2 * hcs
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · intro h
    rw [h]
    linear_combination (1 / 64) * hcs

/-- A coordinate of the place of an event, as a linear form. -/
def coord (i : Fin 3) : SpaceTime →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ Space)

/-- The event with the given complex coordinates, as a linear map. -/
def ofCoordsLinear : ℂ × ℂ →L[ℝ] SpaceTime :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p.1.re, vec p.1.im p.2.re p.2.im)
      map_add' := fun p q => event_ext (by simp) (by simp) (by simp) (by simp)
      map_smul' := fun c p => event_ext (by simp) (by simp) (by simp) (by simp) }

theorem ofCoords_eq (z w : ℂ) : ofCoords z w = ofCoordsLinear (z, w) + (1 / 2, 0) :=
  event_ext rfl (by simp [ofCoords, ofCoordsLinear]) (by simp [ofCoords, ofCoordsLinear])
    (by simp [ofCoords, ofCoordsLinear])

theorem ofCoordsLinear_injective : Function.Injective ofCoordsLinear := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h0 : p.1.re = 0 := congrArg Prod.fst hp
  have h1 : p.1.im = 0 := congrArg (fun q : SpaceTime => q.2 0) hp
  have h2 : p.2.re = 0 := congrArg (fun q : SpaceTime => q.2 1) hp
  have h3 : p.2.im = 0 := congrArg (fun q : SpaceTime => q.2 2) hp
  exact Prod.ext (Complex.ext h0 h1) (Complex.ext h2 h3)

/-- The tube is a local diffeomorphism where the small circle is not a point. -/
theorem isLocalDiffeomorphAt_tube {u : SpaceTime} (h0 : 0 < u.2 1) (h1 : u.2 1 < 1 / 4) :
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ tube u := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : SpaceTime => q.2 i := fun i => (coord i).contDiff
  have hsm : ContDiff ℝ ∞ fun u : SpaceTime => (tubeFirst u, tubeSecond u) := by
    have e (f : SpaceTime → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun u => ((f u : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp hf
    refine ContDiff.prodMk ?_ ?_
    · exact (e _ (contDiff_const.add ((hc 1).mul (Real.contDiff_cos.comp (hc 0))))).mul
        ((e _ contDiff_fst).mul contDiff_const).cexp
    · exact ((e _ ((hc 1).mul (Real.contDiff_sin.comp (hc 0)))).add
        ((e _ (hc 2)).mul contDiff_const)).mul
          ((e _ (contDiff_fst.div_const 2)).mul contDiff_const).cexp
  have hd (i : Fin 3) : HasFDerivAt (fun q : SpaceTime => q.2 i) (coord i) u :=
    (coord i).hasFDerivAt
  have e {f : SpaceTime → ℝ} {f' : SpaceTime →L[ℝ] ℝ} (hf : HasFDerivAt f f' u) :
      HasFDerivAt (fun u => ((f u : ℝ) : ℂ)) (Complex.ofRealCLM.comp f') u :=
    Complex.ofRealCLM.hasFDerivAt.comp u hf
  have d1 := (e ((((hd 1).mul (hd 0).cos)).const_add (1 / 4))).mul
    ((e (hasFDerivAt_fst (𝕜 := ℝ) (p := u))).mul_const Complex.I).cexp
  have d2 := ((e ((hd 1).mul (hd 0).sin)).add ((e (hd 2)).mul_const Complex.I)).mul
    ((e ((hasFDerivAt_fst (𝕜 := ℝ) (p := u)).mul_const (2 : ℝ)⁻¹)).mul_const Complex.I).cexp
  have d3 := (ofCoordsLinear.hasFDerivAt.comp u (d1.prodMk d2)).add_const ((1 / 2 : ℝ), (0 : Space))
  have ht : tube = fun u => ofCoordsLinear (tubeFirst u, tubeSecond u) + (1 / 2, 0) :=
    funext fun u => ofCoords_eq _ _
  rw [ht]
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun y => ((ofCoordsLinear.contDiff.comp hsm).add contDiff_const).contDiffAt)
    d3 ?_
  have key {L : SpaceTime →L[ℝ] SpaceTime} (hL : Function.Injective L) : Function.Bijective L :=
    ⟨hL, LinearMap.injective_iff_surjective.1 hL⟩
  refine key ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have hv' := ofCoordsLinear_injective (hv.trans (map_zero _).symm)
  have e1 := congrArg Prod.fst hv'
  have e2 := congrArg Prod.snd hv'
  simp [coord] at e1 e2
  set r := u.2 1 with hr
  set φ := u.2 0 with hφ
  -- real and imaginary parts, after the turn is undone
  have parts {E : ℂ} (hE : E ≠ 0) {a b : ℝ} (h : E * ((a : ℂ) + b * Complex.I) = 0) :
      a = 0 ∧ b = 0 := by
    have h' := (mul_eq_zero.1 h).resolve_left hE
    exact ⟨by simpa using congrArg Complex.re h', by simpa using congrArg Complex.im h'⟩
  have f1 := parts (Complex.exp_ne_zero (u.1 * Complex.I))
    (a := Real.cos φ * v.2 1 - r * Real.sin φ * v.2 0) (b := (1 / 4 + r * Real.cos φ) * v.1) (by
      push_cast
      linear_combination e1)
  have hR : 0 < 1 / 4 + r * Real.cos φ := by
    have := Real.neg_one_le_cos φ
    nlinarith
  have hv1 : v.1 = 0 := (mul_eq_zero.1 f1.2).resolve_left hR.ne'
  have f2 := parts (Complex.exp_ne_zero (u.1 * 2⁻¹ * Complex.I))
    (a := Real.sin φ * v.2 1 + r * Real.cos φ * v.2 0) (b := v.2 2) (by
      rw [hv1] at e2
      push_cast at e2 ⊢
      linear_combination e2)
  have hcs := Real.cos_sq_add_sin_sq φ
  have hv2 : v.2 1 = 0 := by
    linear_combination Real.cos φ * f1.1 + Real.sin φ * f2.1 - v.2 1 * hcs
  have hv3 : v.2 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : r * v.2 0 = 0)).resolve_left h0.ne'
    linear_combination Real.cos φ * f2.1 - Real.sin φ * f1.1 - r * v.2 0 * hcs
  exact event_ext hv1 hv3 hv2 f2.2

/-- Each point of the bottle is one of the tube, on the small circle. -/
theorem exists_tube_eq {q : SpaceTime} (hq : q ∈ kleinSet) :
    ∃ u : SpaceTime, tube u = q ∧ u.2 1 = 1 / 8 ∧ u.2 2 = 0 := by
  obtain ⟨h1, h2⟩ := hq
  set z := firstCoord q with hz
  set w := secondCoord q with hw
  have hR : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) (norm_firstCoord_mem ⟨h1, h2⟩).1
  have hE := Complex.norm_mul_exp_arg_mul_I z
  set E := Complex.exp ((Complex.arg z / 2 : ℝ) * Complex.I) with hEdef
  have hE2 : E ^ 2 = Complex.exp (Complex.arg z * Complex.I) := by
    rw [hEdef, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  -- the second coordinate is a real multiple of the square root
  have h3 : w ^ 2 = (‖w‖ * E) ^ 2 := by
    refine mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') ?_
    rw [h2, mul_pow, hE2]
    linear_combination -(‖w‖ : ℂ) ^ 2 * hE
  obtain ⟨s, hs, hsw⟩ : ∃ s : ℝ, s ^ 2 = ‖w‖ ^ 2 ∧ w = s * E := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · exact ⟨‖w‖, rfl, h⟩
    · exact ⟨-‖w‖, neg_sq _, h.trans (by push_cast; ring)⟩
  let ζ : ℂ := ⟨‖z‖ - 1 / 4, s⟩
  have hζ : ‖ζ‖ = 1 / 8 := by
    have : ‖ζ‖ ^ 2 = (1 / 8) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (‖z‖ - 1 / 4) * (‖z‖ - 1 / 4) + s * s = _
      linear_combination h1 + hs
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 this
  have hc : 1 / 8 * Real.cos ζ.arg = ‖z‖ - 1 / 4 := hζ ▸ Complex.norm_mul_cos_arg ζ
  have hs' : 1 / 8 * Real.sin ζ.arg = s := hζ ▸ Complex.norm_mul_sin_arg ζ
  refine ⟨(z.arg, vec ζ.arg (1 / 8) 0), ?_, rfl, rfl⟩
  have e1 : tubeFirst (z.arg, vec ζ.arg (1 / 8) 0) = z := by
    rw [tubeFirst, vec_zero, vec_one, hc, ← hE]
    simp
  have e2 : tubeSecond (z.arg, vec ζ.arg (1 / 8) 0) = w := by
    rw [tubeSecond, vec_zero, vec_one, vec_two, hs', hsw]
    simp [hEdef]
  rw [tube, e1, e2, hz, hw, ofCoords_coords]

/-- **The Klein bottle is a smooth surface.** -/
theorem hasLocalModel_kleinSet {q : SpaceTime} (hq : q ∈ kleinSet) :
    HasLocalModel kleinSet q facetModel := by
  obtain ⟨u, rfl, h1, h2⟩ := exists_tube_eq hq
  refine hasLocalModel_of_isLocalDiffeomorphAt
    (isLocalDiffeomorphAt_tube (by rw [h1]; norm_num) (by rw [h1]; norm_num))
    (ContinuousLinearEquiv.refl ℝ SpaceTime) ?_
  have hc : Continuous fun z : SpaceTime => z.2 1 := (coord 1).continuous
  have h3 : ∀ᶠ z : SpaceTime in 𝓝 u, 0 < z.2 1 := hc.continuousAt.eventually_const_lt (by
    change 0 < u.2 1
    rw [h1]
    norm_num)
  have h4 : ∀ᶠ z : SpaceTime in 𝓝 u, z.2 1 < 1 / 4 := hc.continuousAt.eventually_lt_const (by
    change u.2 1 < 1 / 4
    rw [h1]
    norm_num)
  filter_upwards [h3, h4] with z h3 h4
  rw [tube_mem_kleinSet_iff h3 h4]
  simp [facetModel, h1, h2, sub_eq_zero]

end FurtherNotions.FoamSeams
