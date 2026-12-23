/-
The framed torus bounds a solid torus.
-/
import Canon.FurtherTheorems.ToriDetect

/-!
# The framed torus bounds a solid torus

The framing of the torus `(S¹)^(k+1)` that is the one of the boundary of the unit disc on the first
circle and the one of a Lie group on the others extends over the solid torus `D² × (S¹)^k`. The
solid torus lies in the planes of the circles times the line of the second direction: over the
values up to `1` the first circle has the radius `1`, and from there to the value `2` it shrinks to
a point.

## Main definitions

* `FurtherTheorems.ToriDetect.solidTorus k`: the solid torus.
* `FurtherTheorems.ToriDetect.solidTriv`: its framing.

## Main results

* `FurtherTheorems.ToriDetect.exists_vertFace_eq_framedTorus`: the framed torus is the source of a
  2-morphism to the empty manifold.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open HigherBord HigherBord.Torus
open scoped ContDiff

namespace FurtherTheorems.ToriDetect

/-! ### The profile of the cap -/

/-- The square of the radius of the cap over the value `t`: it is `1` up to `t = 1`, decreases from
there and vanishes at `t = 2`. -/
def capRadius (t : ℝ) : ℝ := 1 - expNegInvGlue (t - 1) / expNegInvGlue 1

theorem contDiff_capRadius : ContDiff ℝ ∞ capRadius := by
  unfold capRadius
  fun_prop

theorem capRadius_of_le {t : ℝ} (h : t ≤ 1) : capRadius t = 1 := by
  rw [capRadius, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h), zero_div, sub_zero]

theorem capRadius_le (t : ℝ) : capRadius t ≤ 1 :=
  sub_le_self _ (div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

theorem hasDerivAt_capRadius (t : ℝ) :
    HasDerivAt capRadius (-((t - 1)⁻¹ ^ 2 * (1 - capRadius t))) t := by
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (t - 1)).comp_sub_const t 1
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  refine ((h.div_const (expNegInvGlue 1)).const_sub 1).congr_deriv ?_
  rw [capRadius, sub_sub_cancel, mul_div_assoc]

theorem deriv_capRadius_of_le {t : ℝ} (h : t ≤ 1) : deriv capRadius t = 0 := by
  rw [(hasDerivAt_capRadius t).deriv, capRadius_of_le h, sub_self, mul_zero, neg_zero]

theorem capRadius_neg {t : ℝ} (h : 2 < t) : capRadius t < 0 := by
  have h1 : ¬ t - 1 ≤ 0 := by linarith
  have h2 : (t - 1)⁻¹ < 1⁻¹ := inv_strictAnti₀ one_pos (by linarith)
  rw [capRadius, sub_neg, one_lt_div (expNegInvGlue.pos_of_pos one_pos), expNegInvGlue,
    expNegInvGlue, if_neg h1, if_neg (not_le.2 one_pos)]
  exact Real.exp_lt_exp.2 (neg_lt_neg h2)

/-- The cap is cut out by a regular equation. -/
theorem cap_regular {t : ℝ} (h : 0 ≤ capRadius t) : 0 < 2 * capRadius t - deriv capRadius t := by
  rw [(hasDerivAt_capRadius t).deriv]
  have h1 := capRadius_le t
  obtain h0 | h0 := h.eq_or_lt
  · have ht : t - 1 ≠ 0 := fun e => by
      rw [capRadius_of_le (sub_eq_zero.1 e).le] at h0
      exact zero_ne_one h0
    rw [← h0]
    have h2 : 0 < (t - 1)⁻¹ ^ 2 := by positivity
    linarith
  · have := mul_nonneg (sq_nonneg (t - 1)⁻¹) (sub_nonneg.2 h1)
    linarith

/-! ### The solid torus -/

variable {k : ℕ}

/-- The solid torus: over the values up to `1` it is the product of the circles, and over the values
from `1` to `2` the first circle shrinks to a point. -/
def solidTorus (k : ℕ) : Set (LineSpace fun _ : Fin (k + 1) => 1) :=
  {u | ∀ i, ∑ j, u.1 i j ^ 2 = (Fin.cons (capRadius u.2) fun _ => 1 : Fin (k + 1) → ℝ) i}

/-- The equations of the solid torus. -/
def solidEquation (u : LineSpace fun _ : Fin (k + 1) => 1) (i : Fin (k + 1)) : ℝ :=
  ∑ j, u.1 i j ^ 2 - (Fin.cons (capRadius u.2) fun _ => 1 : Fin (k + 1) → ℝ) i

theorem contDiff_solidEquation : ContDiff ℝ ∞ (solidEquation (k := k)) := by
  refine contDiff_pi.2 fun i => ContDiff.sub ?_ ?_
  · exact ContDiff.sum fun j _ => ((contDiff_apply_apply ℝ ℝ i j).comp contDiff_fst).pow 2
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact contDiff_capRadius.comp contDiff_snd
    · exact contDiff_const

theorem fderiv_solidEquation (u w : LineSpace fun _ : Fin (k + 1) => 1) (i : Fin (k + 1)) :
    fderiv ℝ solidEquation u w i = 2 * ∑ j, u.1 i j * w.1 i j -
      (Fin.cons (deriv capRadius u.2 * w.2) fun _ => 0 : Fin (k + 1) → ℝ) i := by
  have hl : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
  have h := hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (contDiff_solidEquation.differentiable (by simp) u).hasFDerivAt hl (by simp)) i
  refine h.unique (HasDerivAt.sub ?_ ?_)
  · rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => u.1 i j + t * w.1 i j) (w.1 i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.1 i j)).const_add (u.1 i j)
    refine (h1.pow 2).congr_deriv ?_
    simp
    ring
  · refine Fin.cases ?_ (fun i => ?_) i
    · have h2 : HasDerivAt (fun t : ℝ => u.2 + t * w.2) w.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2).const_add u.2
      exact HasDerivAt.comp_of_eq (h₂ := capRadius) (0 : ℝ)
        (contDiff_capRadius.differentiable (by simp) u.2).hasDerivAt h2 (by simp)
    · exact hasDerivAt_const _ _

/-- The solid torus is cut out by its equations. -/
theorem isLocalEquation_solidEquation {u : LineSpace fun _ : Fin (k + 1) => 1}
    (hu : u ∈ solidTorus k) : IsLocalEquation (solidTorus k) u solidEquation := by
  have h0 : 0 ≤ capRadius u.2 := by
    have h : ∑ j, u.1 0 j ^ 2 = capRadius u.2 := hu 0
    exact h ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨contDiff_solidEquation, fun y => ?_, univ, isOpen_univ, mem_univ _, ?_⟩
  · let c := y 0 / (2 * capRadius u.2 - deriv capRadius u.2)
    refine ⟨(fun i => (Fin.cons c fun i => y i.succ / 2 : Fin (k + 1) → ℝ) i • u.1 i, c),
      funext fun i => ?_⟩
    rw [fderiv_solidEquation]
    have hs : ∀ r : ℝ, ∑ j, u.1 i j * (r * u.1 i j) = r * ∑ j, u.1 i j ^ 2 := fun r => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, hs, hu i]
    refine Fin.cases ?_ (fun i => ?_) i
    · have hc : c * (2 * capRadius u.2 - deriv capRadius u.2) = y 0 :=
        div_mul_cancel₀ _ (cap_regular h0).ne'
      simp only [Fin.cons_zero]
      linarith
    · simp only [Fin.cons_succ]
      ring
  · ext v
    simp only [inter_univ, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => funext fun i => sub_eq_zero.2 (h i), fun h i => sub_eq_zero.1 (congrFun h i)⟩

/-- The solid torus is a submanifold. -/
theorem isSubmanifold_solidTorus : IsSubmanifold (1 + (k + 1)) (solidTorus k) :=
  fun u hu => ⟨k + 1, solidEquation, by
    simp [LineSpace, Module.finrank_pi_fintype]
    ring, isLocalEquation_solidEquation hu⟩

/-- The tangent vectors of the solid torus. -/
theorem mem_tangentSpace_solidTorus {u w : LineSpace fun _ : Fin (k + 1) => 1}
    (hu : u ∈ solidTorus k) : w ∈ tangentSpace (solidTorus k) u ↔
      ∀ i, 2 * ∑ j, u.1 i j * w.1 i j =
        (Fin.cons (deriv capRadius u.2 * w.2) fun _ => 0 : Fin (k + 1) → ℝ) i := by
  have : CompleteSpace (LineSpace fun _ : Fin (k + 1) => 1) := FiniteDimensional.complete ℝ _
  rw [tangentSpace_eq_ker (isLocalEquation_solidEquation hu) hu, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun h i => sub_eq_zero.1 ((fderiv_solidEquation u w i).symm.trans (congrFun h i)),
    fun h => funext fun i => (fderiv_solidEquation u w i).trans (sub_eq_zero.2 (h i))⟩

/-- The value of the framing of the solid torus at the point `u` on a vector: its component in the
plane of the first circle less that of `u` times its component along the line, and its speeds along
the other circles. -/
def solidSpeed (u : LineSpace fun _ : Fin (k + 1) => 1) :
    (LineSpace fun _ : Fin (k + 1) => 1) →ₗ[ℝ] ℂ × (Fin k → ℝ) where
  toFun w := (⟨w.1 0 0 - w.2 * u.1 0 0, w.1 0 1 - w.2 * u.1 0 1⟩,
    fun i => u.1 i.succ 0 * w.1 i.succ 1 - u.1 i.succ 1 * w.1 i.succ 0)
  map_add' v w := Prod.ext (Complex.ext (by simp; ring) (by simp; ring))
    (funext fun i => by simp; ring)
  map_smul' c w := Prod.ext (Complex.ext (by simp; ring) (by simp; ring))
    (funext fun i => by simp; ring)

/-- A vector of the plane that is both orthogonal and parallel to a unit vector is zero. -/
theorem eq_zero_of_dot_cross {a b c d : ℝ} (h : a ^ 2 + b ^ 2 = 1) (hd : a * c + b * d = 0)
    (hc : a * d - b * c = 0) : c = 0 ∧ d = 0 :=
  ⟨by linear_combination -c * h + a * hd - b * hc, by linear_combination -d * h + b * hd + a * hc⟩

/-- The framing of the solid torus. -/
def solidTriv (u : LineSpace fun _ : Fin (k + 1) => 1) (hu : u ∈ solidTorus k) :
    tangentSpace (solidTorus k) u ≃ₗ[ℝ] ℂ × (Fin k → ℝ) :=
  LinearEquiv.ofBijective ((solidSpeed u).comp (Submodule.subtype _)) (by
    have h0 : u.1 0 0 ^ 2 + u.1 0 1 ^ 2 = capRadius u.2 := by simpa [Fin.sum_univ_two] using hu 0
    have hr := cap_regular (h0 ▸ add_nonneg (sq_nonneg _) (sq_nonneg _) : 0 ≤ capRadius u.2)
    have hi : ∀ i : Fin k, u.1 i.succ 0 ^ 2 + u.1 i.succ 1 ^ 2 = 1 := fun i => by
      simpa [Fin.sum_univ_two] using hu i.succ
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun ⟨w, hw⟩ he => ?_
      have ht := (mem_tangentSpace_solidTorus hu).1 hw
      have h1 : 2 * (u.1 0 0 * w.1 0 0 + u.1 0 1 * w.1 0 1) = deriv capRadius u.2 * w.2 := by
        simpa [Fin.sum_univ_two] using ht 0
      have h2 : w.1 0 0 - w.2 * u.1 0 0 = 0 := congrArg (fun q : ℂ × (Fin k → ℝ) => q.1.re) he
      have h3 : w.1 0 1 - w.2 * u.1 0 1 = 0 := congrArg (fun q : ℂ × (Fin k → ℝ) => q.1.im) he
      have hs : w.2 = 0 := by
        refine (mul_eq_zero.1
          (?_ : w.2 * (2 * capRadius u.2 - deriv capRadius u.2) = 0)).resolve_right hr.ne'
        rw [← h0]
        linear_combination h1 - 2 * u.1 0 0 * h2 - 2 * u.1 0 1 * h3
      rw [hs, zero_mul, sub_zero] at h2 h3
      refine Subtype.ext (Prod.ext (funext fun i => ?_) hs)
      refine Fin.cases ?_ (fun i => ?_) i
      · exact funext (Fin.forall_fin_two.2 ⟨h2, h3⟩)
      · obtain ⟨h4, h5⟩ := eq_zero_of_dot_cross (hi i)
          (by simpa [Fin.sum_univ_two] using ht i.succ)
          (congrFun (congrArg Prod.snd he) i)
        exact funext (Fin.forall_fin_two.2 ⟨h4, h5⟩)
    · intro y
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (2 * capRadius u.2 - deriv capRadius u.2) =
        -(2 * (u.1 0 0 * y.1.re + u.1 0 1 * y.1.im)) := ⟨_, div_mul_cancel₀ _ hr.ne'⟩
      refine ⟨⟨(Fin.cons ![y.1.re + s * u.1 0 0, y.1.im + s * u.1 0 1] fun i =>
        ![-(y.2 i * u.1 i.succ 1), y.2 i * u.1 i.succ 0], s),
        (mem_tangentSpace_solidTorus hu).2 fun i => ?_⟩,
        Prod.ext (Complex.ext ?_ ?_) (funext fun i => ?_)⟩
      · refine (congrArg (2 * ·) (Fin.sum_univ_two _)).trans ?_
        refine Fin.cases ?_ (fun i => ?_) i
        · change 2 * (u.1 0 0 * (y.1.re + s * u.1 0 0) + u.1 0 1 * (y.1.im + s * u.1 0 1)) =
            deriv capRadius u.2 * s
          rw [← h0] at hs
          linear_combination hs
        · change 2 * (u.1 i.succ 0 * -(y.2 i * u.1 i.succ 1) +
            u.1 i.succ 1 * (y.2 i * u.1 i.succ 0)) = 0
          ring
      · change y.1.re + s * u.1 0 0 - s * u.1 0 0 = _
        ring
      · change y.1.im + s * u.1 0 1 - s * u.1 0 1 = _
        ring
      · change u.1 i.succ 0 * (y.2 i * u.1 i.succ 0) - u.1 i.succ 1 * -(y.2 i * u.1 i.succ 1) = _
        linear_combination y.2 i * hi i)

/-- The points of the solid torus have bounded coordinates and lie over values up to `2`. -/
theorem solidTorus_subset : solidTorus k ⊆
    {u | (∀ i j, u.1 i j ∈ Icc (-1 : ℝ) 1) ∧ u.2 ≤ 2} := fun u hu => by
  have h : ∀ i, ∑ j, u.1 i j ^ 2 ≤ 1 := fun i => by
    refine (hu i).trans_le (Fin.cases ?_ (fun i => ?_) i)
    exacts [capRadius_le _, le_rfl]
  refine ⟨fun i j => abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_), not_lt.1 fun h2 => ?_⟩
  · rw [← sq]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (u.1 i j)) (Finset.mem_univ j)).trans (h i)
  · exact (capRadius_neg h2).not_ge
      ((Finset.sum_nonneg fun j _ => sq_nonneg (u.1 0 j)).trans_eq (hu 0))

/-- The part of the solid torus over a bounded interval is compact. -/
theorem isCompact_solidTorus (a b : ℝ) :
    IsCompact (solidTorus k ∩ {u | u.2 ∈ Icc a b}) := by
  have hK : IsCompact ((Set.pi univ fun _ : Fin (k + 1) => Set.pi univ fun _ : Fin (1 + 1) =>
      Icc (-1 : ℝ) 1) ×ˢ Icc a b) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  refine hK.of_isClosed_subset (IsClosed.inter ?_ (isClosed_Icc.preimage continuous_snd))
    fun u hu => ⟨fun i _ j _ => (solidTorus_subset hu.1).1 i j, hu.2⟩
  have h : solidTorus k = solidEquation ⁻¹' {0} := by
    ext u
    exact ⟨fun h => funext fun i => sub_eq_zero.2 (h i), fun h i => sub_eq_zero.1 (congrFun h i)⟩
  rw [h]
  exact isClosed_singleton.preimage contDiff_solidEquation.continuous

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The solid torus with its framing carried to the point `x` by the frame `b`. -/
def solidModel (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    Model F E (1 + (k + 1)) ((k + 1) + (k + 1)) (1 + 1) (LineSpace fun _ : Fin (k + 1) => 1) where
  M := solidTorus k
  isSubmanifold := isSubmanifold_solidTorus
  map z := placement planeCoords z.1
  contDiff := (placement planeCoords).contDiff.comp contDiff_fst
  immersive v _ _ _ := by
    rw [ContinuousLinearMap.fderiv]
    exact placement_injective planeCoords_injective
  injOn _ _ := (placement_injective planeCoords_injective).injOn
  base _ := x
  continuous_base := continuous_const
  triv z := (solidTriv z.1.1 z.1.2).trans b.toLinearEquiv
  continuous_triv := by
    refine (FiberBundle.totalSpaceMk_isInducing F E x).continuous.comp (b.continuous.comp ?_)
    have hv : Continuous fun q : {w : (LineSpace fun _ : Fin (k + 1) => 1) ×
        (LineSpace fun _ : Fin (k + 1) => 1) // w.1 ∈ solidTorus k ∧
          w.2 ∈ tangentSpace (solidTorus k) w.1} × Icc (0 : ℝ) 1 => q.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have h : Continuous fun q : (LineSpace fun _ : Fin (k + 1) => 1) ×
        (LineSpace fun _ : Fin (k + 1) => 1) => solidSpeed q.1 q.2 :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (by fun_prop : Continuous fun q : (LineSpace fun _ : Fin (k + 1) => 1) ×
          (LineSpace fun _ : Fin (k + 1) => 1) => (q.2.1 0 0 - q.2.2 * q.1.1 0 0,
            q.2.1 0 1 - q.2.2 * q.1.1 0 1))).prodMk
        (by fun_prop : Continuous fun q : (LineSpace fun _ : Fin (k + 1) => 1) ×
          (LineSpace fun _ : Fin (k + 1) => 1) => fun i : Fin k =>
            q.1.1 i.succ 0 * q.2.1 i.succ 1 - q.1.1 i.succ 1 * q.2.1 i.succ 0)
    exact h.comp hv

omit [VectorBundle ℝ F E] in
/-- The derivative of the map of the model. -/
theorem fderiv_solidModel_map (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x)
    (v : LineSpace fun _ : Fin (k + 1) => 1) (p : ℝ) :
    fderiv ℝ (fun w => (solidModel (F := F) x b).map (w, p)) v = placement planeCoords :=
  (placement planeCoords).fderiv

/-- The intervals `[-2, -1]` and `[1, 2]` of the first direction and `[-1, 1]` and `[3, 4]` of the
second. -/
def solidCuts : Cuts 1 1 :=
  Cuts.mk (lieCuts 0) (IntSimplex.constPair 0 (-1) 1 3 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num))

omit [VectorBundle ℝ F E] in
/-- The solid torus fits these intervals. -/
theorem fits_solidModel (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    (solidModel (F := F) x b).Fits solidCuts fun _ => (0 : Icc (0 : ℝ) 1).1 := by
  have hmap : ∀ (v : LineSpace fun _ : Fin (k + 1) => 1) (p : ℝ),
      (solidModel (F := F) x b).map (v, p) = (planeCoords v.1, ![0, v.2]) :=
    fun v p => placement_apply planeCoords v
  refine ⟨⟨solidTorus k ∩ {u | u.2 ∈ Icc (-1) 4}, inter_subset_left, isCompact_solidTorus _ _,
    fun v hv s hs => ⟨hv, ?_⟩⟩, fun i j v hv s hs ha hb w => ?_⟩
  · have hs' := hs 1
    rw [hmap] at hs'
    exact ⟨hs'.1.le, hs'.2.le⟩
  · rw [hmap] at ha hb
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · exact absurd (show (0 : ℝ) ≤ -1 from hb) (by norm_num)
      · exact absurd (show (1 : ℝ) ≤ 0 from ha) (by norm_num)
    · obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · have h1 : v.2 ≤ 1 := hb
        refine ⟨(0, w 1), (mem_tangentSpace_solidTorus hv).2 fun i => ?_, fun i' hi' => ?_⟩
        · refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => mul_zero _)).trans ?_
          refine Fin.cases ?_ (fun i => rfl) i
          rw [Fin.cons_zero, deriv_capRadius_of_le h1, zero_mul]
        · obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
          rw [fderiv_solidModel_map, placement_apply]
          rfl
      · exact absurd (show (3 : ℝ) ≤ v.2 from ha) (by linarith [(solidTorus_subset hv).2])

/-- On the part that is a product of circles the framing of the solid torus is that of the torus. -/
theorem solidSpeed_lieVector {v : LineSpace fun _ : Fin (k + 1) => 1}
    (hv : v.1 ∈ sphereProd fun _ : Fin (k + 1) => 1) (w : (Fin (k + 1) → ℝ) × ℝ) :
    solidSpeed v (lieVector v w) = torusFraming (circlePoint v.1 hv 0) w := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change (⟨-(w.1 0 * v.1 0 1) - w.2 * v.1 0 0, w.1 0 * v.1 0 0 - w.2 * v.1 0 1⟩ : ℂ) =
      (⟨v.1 0 0, v.1 0 1⟩ : ℂ) * (w.1 0 * Complex.I - w.2)
    apply Complex.ext <;> simp <;> ring
  · have h : v.1 i.succ 0 ^ 2 + v.1 i.succ 1 ^ 2 = 1 := (Fin.sum_univ_two _).symm.trans (hv i.succ)
    change v.1 i.succ 0 * (w.1 i.succ * v.1 i.succ 0) -
      v.1 i.succ 1 * -(w.1 i.succ * v.1 i.succ 1) = w.1 i.succ
    linear_combination w.1 i.succ * h

/-- Over the values up to `1` the solid torus is the product of the circles. -/
theorem mem_solidTorus_iff {v : LineSpace fun _ : Fin (k + 1) => 1} (h : v.2 ≤ 1) :
    v ∈ solidTorus k ↔ v.1 ∈ sphereProd fun _ : Fin (k + 1) => 1 :=
  forall_congr' fun i => by
    rw [capRadius_of_le h]
    exact Fin.cases Iff.rfl (fun _ => Iff.rfl) i

/-- Over the values up to `1` the tangent vectors are those of the product of the circles and the
line. -/
theorem mem_tangentSpace_solidTorus_iff {v w : LineSpace fun _ : Fin (k + 1) => 1} (h : v.2 ≤ 1)
    (hv : v.1 ∈ sphereProd fun _ : Fin (k + 1) => 1) :
    w ∈ tangentSpace (solidTorus k) v ↔
      w ∈ tangentSpace (sphereProd (fun _ : Fin (k + 1) => 1) ×ˢ (univ : Set ℝ)) v := by
  rw [mem_tangentSpace_solidTorus ((mem_solidTorus_iff h).2 hv), mem_tangentSpace_sphereProd hv,
    deriv_capRadius_of_le h]
  refine forall_congr' fun i => ?_
  have hz : (Fin.cons (0 * w.2) fun _ => 0 : Fin (k + 1) → ℝ) i = 0 := by
    refine Fin.cases ?_ (fun _ => rfl) i
    rw [Fin.cons_zero, zero_mul]
  rw [hz, mul_eq_zero, or_iff_right two_ne_zero]

/-- Over the values between `-1` and `1` the graph of the solid torus is the framed torus. -/
theorem graph_solidModel (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    (solidModel (F := F) x b).graph lieCuts (fun _ => (0 : Icc (0 : ℝ) 1).1)
      (fun _ => (0 : Icc (0 : ℝ) 1).2) = (framedTorus F x b).1.2 0 := by
  have hbox : ∀ {v : LineSpace fun _ : Fin (k + 1) => 1} {σ : ExtSimplex 0},
      ((placement planeCoords v).2, σ) ∈ boxFamily lieCuts → v.2 ≤ 1 := fun h => (h 1).2.le
  have key : ∀ {v u : LineSpace fun _ : Fin (k + 1) => 1}
      (hv : v.1 ∈ sphereProd fun _ : Fin (k + 1) => 1)
      (hu : u ∈ tangentSpace (sphereProd (fun _ : Fin (k + 1) => 1) ×ˢ (univ : Set ℝ)) v),
      solidSpeed v u = torusFraming (circlePoint v.1 hv 0) (lieTriv v hv ⟨u, hu⟩) := fun hv hu => by
    rw [← solidSpeed_lieVector hv]
    exact congrArg (fun w => solidSpeed _ (Subtype.val w))
      ((lieTriv _ hv).symm_apply_apply ⟨_, hu⟩).symm
  refine Eq.trans ?_ (graph_torusModel (L := fun _ => planeCoords) (hL := contDiff_const)
    (hinj := fun _ => planeCoords_injective) (γ := fun _ => x) (hγ := continuous_const)
    (g := fun _ z => (torusFraming (z 0)).trans b.toLinearEquiv)
    (hg := (FiberBundle.totalSpaceMk_isInducing F E x).continuous.comp
      (b.continuous.comp (continuous_torusFraming.comp continuous_snd))) 0)
  ext q
  constructor
  · rintro ⟨⟨v, hv⟩, σ, ⟨u, hu⟩, hb, rfl⟩
    have hv' := (mem_solidTorus_iff (hbox hb)).1 hv
    have hu' := (mem_tangentSpace_solidTorus_iff (hbox hb) hv').1 hu
    exact ⟨⟨v, hv', mem_univ _⟩, σ, ⟨u, hu'⟩, hb,
      Prod.ext rfl (congrArg (fun c => TotalSpace.mk' F x (b c)) (key hv' hu'))⟩
  · rintro ⟨⟨v, hv⟩, σ, ⟨u, hu⟩, hb, rfl⟩
    exact ⟨⟨v, (mem_solidTorus_iff (hbox hb)).2 hv.1⟩, σ,
      ⟨u, (mem_tangentSpace_solidTorus_iff (hbox hb) hv.1).2 hu⟩, hb,
      Prod.ext rfl (congrArg (fun c => TotalSpace.mk' F x (b c)) (key hv.1 hu).symm)⟩

/-- The lower intervals are those of the framed torus. -/
theorem solidCuts_reindex : (fun i => (solidCuts i).reindex (((cellIndexFunctor 1 (1 + 1)).map
    (𝟙 (⦋1⦌ : SimplexCategory), SimplexCategory.δ (1 : Fin 2))) i).toOrderHom) = lieCuts := by
  refine funext (Fin.forall_fin_two.2
    ⟨rfl, IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)⟩)
  all_goals
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- **The framed torus bounds a solid torus.** -/
theorem exists_vertFace_eq_framedTorus (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    ∃ q : Cell (PBordStrGamma F E (1 + (k + 1)) (1 + 1)) 1 1 1,
      q.vertFace 1 = framedTorus F x b ∧ (q.vertFace 0).1.2 0 = ∅ := by
  refine ⟨(solidModel x b).cell solidCuts 0 (fits_solidModel x b), ?_, ?_⟩
  · rw [Cell.vertFace, Model.reindex_cell]
    refine Subtype.ext (Prod.ext solidCuts_reindex (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine Eq.trans ?_ (graph_solidModel x b)
    rw [← solidCuts_reindex]
    rfl
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨⟨v, hv⟩, σ, u, -, rfl⟩, hb⟩
    have h : (3 : ℝ) < v.2 := (hb 1).1
    linarith [(solidTorus_subset hv).2]

end FurtherTheorems.ToriDetect
