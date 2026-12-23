import Canon.Lemmas.FactorizationHomology.PlaneModelMap
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a strip with two legs

The strip `0 < y < 1` with two broad legs that hang down to `y = -2` is carried onto the upper half
plane, each vertical line onto one of its lines.

## Main definitions

* `FurtherTheory.FatGraph.Pants.height`: the height in the half plane.
* `FurtherTheory.FatGraph.Pants.straighten`: the map, which reverses the orientation.
-/

open Set Function Topology FactorizationHomology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.FatGraph.Pants

/-- A smooth function that is positive over the two legs and `1` over their middle thirds. -/
def leg (x : ℝ) : ℝ :=
  Real.smoothTransition ((49 / 16 - (x - 2) ^ 2) * ((x - 2) ^ 2 - 1 / 16))

theorem leg_nonneg (x : ℝ) : 0 ≤ leg x := Real.smoothTransition.nonneg _

theorem leg_pos_iff {x : ℝ} :
    0 < leg x ↔ x ∈ Ioo (1 / 4 : ℝ) (7 / 4) ∨ x ∈ Ioo (9 / 4 : ℝ) (15 / 4) := by
  rw [(leg_nonneg x).lt_iff_ne', leg, Ne, Real.smoothTransition.zero_iff_nonpos, not_le]
  constructor
  · intro h
    rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases le_total x 2 with hx | hx
      · exact Or.inl ⟨by nlinarith, by nlinarith⟩
      · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    · nlinarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact mul_pos (by nlinarith) (by nlinarith)

theorem leg_eq_one {x : ℝ} (h : x ∈ Icc (3 / 4 : ℝ) (5 / 4) ∨ x ∈ Icc (11 / 4 : ℝ) (13 / 4)) :
    leg x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : 9 / 16 ≤ (x - 2) ^ 2 ∧ (x - 2) ^ 2 ≤ 25 / 16 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1.1) (sub_nonneg.2 h1.2)]

/-- The height of the point at `y` on a line over which the function of the legs is `a`. -/
def height (a y : ℝ) : ℝ :=
  (3 * y + √(9 * y ^ 2 + 8 * (1 - y) * (2 + y) * a)) / (4 * (1 - y))

variable {a y : ℝ}

theorem discr_pos (ha : 0 ≤ a) (h2 : -2 < y) (h1 : y < 1) (h : 0 < y ∨ 0 < a) :
    0 < 9 * y ^ 2 + 8 * (1 - y) * (2 + y) * a := by
  have hp : 0 < (1 - y) * (2 + y) := mul_pos (by linarith) (by linarith)
  rcases h with h | h
  · nlinarith [mul_nonneg hp.le ha]
  · nlinarith [mul_pos hp h, sq_nonneg y]

/-- The height is the positive root of a quadratic equation. -/
theorem height_eq_iff (ha : 0 ≤ a) (h2 : -2 < y) (h1 : y < 1) (h : 0 < y ∨ 0 < a) {g : ℝ} :
    height a y = g ↔ 0 < g ∧ 2 * (1 - y) * g ^ 2 = 3 * y * g + (2 + y) * a := by
  have hd := discr_pos ha h2 h1 h
  set s := √(9 * y ^ 2 + 8 * (1 - y) * (2 + y) * a) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  have hs2 : s ^ 2 = 9 * y ^ 2 + 8 * (1 - y) * (2 + y) * a := Real.sq_sqrt hd.le
  have h1' : 0 < 1 - y := by linarith
  have hp : 0 < 3 * y + s := by
    rcases h with h | h
    · positivity
    · have : 0 < (1 - y) * (2 + y) * a := mul_pos (mul_pos h1' (by linarith)) h
      nlinarith
  rw [height, ← hs, div_eq_iff (by positivity)]
  constructor
  · intro e
    refine ⟨by nlinarith, ?_⟩
    have : (4 * (1 - y)) * (2 * (1 - y) * g ^ 2 - 3 * y * g - (2 + y) * a) = 0 := by
      linear_combination (-(g * (4 * (1 - y))) / 2 - (3 * y + s) / 2 + 3 * y) * e + hs2 / 2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · rintro ⟨hg, e⟩
    have : (3 * y + s - g * (4 * (1 - y))) * (s - 3 * y + g * (4 * (1 - y))) = 0 := by
      linear_combination hs2 - 8 * (1 - y) * e
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exfalso
      have h3 : 0 ≤ (2 + y) * a := mul_nonneg (by linarith) ha
      nlinarith

/-- It grows with `y`. -/
theorem exists_hasDerivAt_height (ha : 0 ≤ a) (h2 : -2 < y) (h1 : y < 1) (h : 0 < y ∨ 0 < a) :
    ∃ b, 0 < b ∧ HasDerivAt (height a) b y := by
  have hd := discr_pos ha h2 h1 h
  set s := √(9 * y ^ 2 + 8 * (1 - y) * (2 + y) * a) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  have hs2 : s ^ 2 = 9 * y ^ 2 + 8 * (1 - y) * (2 + y) * a := Real.sq_sqrt hd.le
  have h1' : 0 < 1 - y := by linarith
  have e1 : HasDerivAt (fun y : ℝ => 9 * y ^ 2 + 8 * (1 - y) * (2 + y) * a)
      (18 * y - 8 * (1 + 2 * y) * a) y := by
    refine ((((hasDerivAt_id y).pow 2).const_mul 9).add (((((hasDerivAt_id y).const_sub 1).const_mul
      8).mul ((hasDerivAt_id y).const_add 2)).mul_const a)).congr_deriv ?_
    simp
    ring
  have e2 := (((hasDerivAt_id y).const_mul 3).add (e1.sqrt hd.ne')).div
    (((hasDerivAt_id y).const_sub 1).const_mul 4) (by simpa using h1'.ne')
  refine ⟨_, div_pos ?_ (pow_pos (by simpa using h1') 2), e2⟩
  have e3 : (3 * 1 + (18 * y - 8 * (1 + 2 * y) * a) / (2 * s)) * (4 * (1 - y)) -
      (3 * y + s) * (4 * -1) = (12 * (s + 3 * y) + 48 * (1 - y) * a) / s := by
    field_simp
    linear_combination 8 * hs2
  simp only [id, ← hs, Pi.add_apply]
  rw [e3]
  refine div_pos ?_ hs0
  rcases h with h | h
  · positivity
  · have h3 : 0 < (1 - y) * (2 + y) * a := mul_pos (mul_pos h1' (by linarith)) h
    have h4 : 0 < s + 3 * y := by nlinarith
    positivity

/-- The strip with its legs. -/
def legs : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | -2 < q 1 ∧ q 1 < 1 ∧ (0 < q 1 ∨ 0 < leg (q 0))}

/-- The map of the strip with its legs onto the half plane above the line at `-1 / 2`. -/
def straighten (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[3 - q 0, height (leg (q 0)) (q 1) - 1 / 2]

variable {q : EuclideanSpace ℝ (Fin 2)}

theorem contDiff_leg : ContDiff ℝ ∞ leg :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem contDiffAt_straighten (hq : q ∈ legs) : ContDiffAt ℝ ∞ straighten q := by
  have hc : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => q i) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hl : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => leg (q 0)) q :=
    contDiff_leg.contDiffAt.comp q (hc 0)
  have hd := discr_pos (leg_nonneg (q 0)) hq.1 hq.2.1 hq.2.2
  have h1 : 4 * (1 - q 1) ≠ 0 := by linarith [hq.2.1]
  rw [contDiffAt_piLp]
  intro i
  fin_cases i
  · exact contDiffAt_const.sub (hc 0)
  · refine ContDiffAt.sub (ContDiffAt.div ((contDiffAt_const.mul (hc 1)).add
      (ContDiffAt.sqrt ?_ hd.ne')) (contDiffAt_const.mul (contDiffAt_const.sub (hc 1))) h1)
        contDiffAt_const
    exact (contDiffAt_const.mul ((hc 1).pow 2)).add (((contDiffAt_const.mul
      (contDiffAt_const.sub (hc 1))).mul (contDiffAt_const.add (hc 1))).mul hl)

theorem det_fderiv_straighten (hq : q ∈ legs) : LinearMap.det (fderiv ℝ straighten q :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) < 0 := by
  have hd := ((contDiffAt_straighten hq).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨b, hb, hb'⟩ := exists_hasDerivAt_height (leg_nonneg (q 0)) hq.1 hq.2.1 hq.2.2
  set D := fderiv ℝ straighten q
  have h0 : ∀ v, D v 0 = -v 0 := fun v => by
    have e := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp q hd).unique
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_sub 3)
    exact DFunLike.congr_fun e v
  have h1 : D (EuclideanSpace.single 1 1) 1 = b := by
    have hl : HasDerivAt (fun t : ℝ => q + (t - q 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (q 1) := by
      simpa using (((hasDerivAt_id (q 1)).sub_const (q 1)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add q
    have e := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (q 1)
      (HasFDerivAt.comp_hasDerivAt (q 1) (by simpa using hd) hl))
    refine e.unique ((hb'.sub_const (1 / 2)).congr_of_eventuallyEq (.of_forall fun t => ?_))
    simp [straighten]
  have e : D = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      !![-1, 0; D (EuclideanSpace.single 0 1) 1, b] := by
    refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 :=
      PiLp.ext fun j => by fin_cases j <;> simp
    fin_cases i
    · refine (h0 v).trans ((PlaneMap.toEuclideanCLM_apply_zero _ v).trans ?_).symm
      simp
    · refine Eq.trans ?_ (PlaneMap.toEuclideanCLM_apply_one _ v).symm
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      simp [← h1, mul_comm]
  rw [e, PlaneMap.det_toEuclideanCLM, Matrix.det_fin_two]
  simpa using hb

theorem isOpen_legs : IsOpen legs := by
  have hc : ∀ i : Fin 2, Continuous fun q : EuclideanSpace ℝ (Fin 2) => q i := fun i => by fun_prop
  exact (isOpen_lt continuous_const (hc 1)).inter ((isOpen_lt (hc 1) continuous_const).inter
    ((isOpen_lt continuous_const (hc 1)).union
      (isOpen_lt continuous_const (contDiff_leg.continuous.comp (hc 0)))))

theorem isLocalDiffeomorphAt_straighten (hq : q ∈ legs) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ straighten q := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [isOpen_legs.mem_nhds hq] with p hp
    exact (contDiffAt_straighten hp).contMDiffAt
  · rw [mfderiv_eq_fderiv]
    exact ModelDisk.bijective_of_det_ne_zero _ (det_fderiv_straighten hq).ne

theorem preservesAt_straighten (hq : q ∈ legs) : (Manifold.Orientation.euclidean 2).PreservesAt
    (-Manifold.Orientation.euclidean 2) straighten q :=
  Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl mfderiv_eq_fderiv
    (det_fderiv_straighten hq)

theorem straighten_eq_iff (hq : q ∈ legs) {w : EuclideanSpace ℝ (Fin 2)} :
    straighten q = w ↔ w 0 = 3 - q 0 ∧ -1 / 2 < w 1 ∧ 2 * (1 - q 1) * (w 1 + 1 / 2) ^ 2 =
      3 * q 1 * (w 1 + 1 / 2) + (2 + q 1) * leg (q 0) := by
  have h : straighten q = w ↔ 3 - q 0 = w 0 ∧ height (leg (q 0)) (q 1) = w 1 + 1 / 2 := by
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    exact and_congr Iff.rfl sub_eq_iff_eq_add
  rw [h, height_eq_iff (leg_nonneg _) hq.1 hq.2.1 hq.2.2, eq_comm, ← neg_lt_iff_pos_add]
  norm_num

theorem injOn_straighten : InjOn straighten legs := fun q hq p hp h => by
  obtain ⟨h0, h1, h2⟩ := (straighten_eq_iff hq).1 h
  obtain ⟨h0', -, h2'⟩ := (straighten_eq_iff hp).1 rfl
  have e : q 0 = p 0 := by linarith
  rw [e] at h2
  have hl := leg_nonneg (p 0)
  set g := straighten p 1 + 1 / 2
  have hg : 0 < g := by simp only [g]; linarith
  have : (q 1 - p 1) * (2 * g ^ 2 + 3 * g + leg (p 0)) = 0 := by linear_combination h2' - h2
  have h' := (mul_eq_zero.1 this).resolve_right (by positivity)
  exact PiLp.ext fun i => by
    fin_cases i
    exacts [e, by simpa [sub_eq_zero] using h']

theorem exists_straighten_eq {w : EuclideanSpace ℝ (Fin 2)} (hw : -1 / 2 < w 1) :
    ∃ q ∈ legs, straighten q = w := by
  have hl := leg_nonneg (3 - w 0)
  set g := w 1 + 1 / 2 with hg0
  have hg : 0 < g := by linarith
  set a := leg (3 - w 0) with ha
  have hD : 0 < 2 * g ^ 2 + 3 * g + a := by positivity
  let q : EuclideanSpace ℝ (Fin 2) := !₂[3 - w 0, 2 * (g ^ 2 - a) / (2 * g ^ 2 + 3 * g + a)]
  have hq : q ∈ legs := by
    refine ⟨?_, ?_, ?_⟩
    · show -2 < 2 * (g ^ 2 - a) / (2 * g ^ 2 + 3 * g + a)
      rw [lt_div_iff₀ hD]
      nlinarith
    · show 2 * (g ^ 2 - a) / (2 * g ^ 2 + 3 * g + a) < 1
      rw [div_lt_one hD]
      nlinarith
    · rcases hl.eq_or_lt with h | h
      · refine Or.inl (div_pos ?_ hD)
        rw [← h, sub_zero]
        positivity
      · exact Or.inr h
  refine ⟨q, hq, (straighten_eq_iff hq).2 ⟨by simp [q], hw, ?_⟩⟩
  show 2 * (1 - 2 * (g ^ 2 - a) / (2 * g ^ 2 + 3 * g + a)) * g ^ 2 =
    3 * (2 * (g ^ 2 - a) / (2 * g ^ 2 + 3 * g + a)) * g +
      (2 + 2 * (g ^ 2 - a) / (2 * g ^ 2 + 3 * g + a)) * a
  field_simp
  ring

/-- The two holes, between the feet of each leg. -/
def holes : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | (q 0 ∈ Icc (3 / 4 : ℝ) (5 / 4) ∨ q 0 ∈ Icc (11 / 4 : ℝ) (13 / 4)) ∧ q 1 ∈ Icc (-1 : ℝ) 0}

/-- They go to two rectangles. -/
theorem mem_holes_iff (hq : q ∈ legs) : q ∈ holes ↔
    (straighten q 0 ∈ Icc (7 / 4 : ℝ) (9 / 4) ∨ straighten q 0 ∈ Icc (-1 / 4 : ℝ) (1 / 4)) ∧
      straighten q 1 ∈ Icc (-1 / 4 : ℝ) (1 / 2) := by
  obtain ⟨h0, h1, h2⟩ := (straighten_eq_iff hq).1 rfl
  have e : (q 0 ∈ Icc (3 / 4 : ℝ) (5 / 4) ∨ q 0 ∈ Icc (11 / 4 : ℝ) (13 / 4)) ↔
      (straighten q 0 ∈ Icc (7 / 4 : ℝ) (9 / 4) ∨ straighten q 0 ∈ Icc (-1 / 4 : ℝ) (1 / 4)) := by
    rw [h0]
    refine or_congr ?_ ?_ <;> constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  refine (and_congr_left' e).trans (and_congr_right fun h => ?_)
  rw [leg_eq_one (e.2 h)] at h2
  set g := straighten q 1 + 1 / 2 with hg
  have hg0 : 0 < g := by linarith
  have h3 : (g + 1) * (2 * (1 - q 1) * g - (2 + q 1)) = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
  have e1 : straighten q 1 = g - 1 / 2 := by rw [hg]; ring
  rw [e1]
  have hy := hq.2.1
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

end FurtherTheory.FatGraph.Pants
