/-
Loops in the product of an interval and a punctured disc.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Topology.LogChange

/-!
# Loops in a punctured tube

The punctured tube over a convex set `S` of real numbers with radius `r` consists of the pairs
`(s, z)` with `s ∈ S` and `0 < ‖z‖ < r`. The exponential in the second coordinate maps a convex
set onto it, so a cocycle on the paths of the punctured tube is governed by its values on the
images of segments. Hence it sends every loop at a point to a power of its value on the circle
through that point, and the values on the circles through two points are conjugate by the value
on any path between them.

## Main definitions

* `FundamentalGroup.puncturedTube S r`: the punctured tube.
* `FundamentalGroup.tubeCircle q`: the circle through `q`, run once counterclockwise.

## Main results

* `VanKampen.IsCocycleOn.loop_mem_zpowers_tubeCircle`: every loop is a power of the circle.
* `VanKampen.IsCocycleOn.tubeCircle_eq_conj`: circles through two points are conjugate by every
  path between them.
-/

open Set unitInterval
open scoped Real

namespace FundamentalGroup

/-- The punctured tube of radius `r` over a set `S` of real numbers. -/
def puncturedTube (S : Set ℝ) (r : ℝ) : Set (ℝ × ℂ) :=
  {q | q.1 ∈ S ∧ q.2 ≠ 0 ∧ ‖q.2‖ < r}

/-- The circle through the point `q` about the axis, run once counterclockwise. -/
noncomputable def tubeCircle (q : ℝ × ℂ) : Path q q where
  toFun t := (q.1, Complex.exp (2 * π * (t : ℝ) * Complex.I) * q.2)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A point of the circle through `q`. -/
theorem tubeCircle_apply (q : ℝ × ℂ) (t : I) :
    tubeCircle q t = (q.1, Complex.exp (2 * π * (t : ℝ) * Complex.I) * q.2) :=
  rfl

/-- The circle through a point of the punctured tube stays in it. -/
theorem tubeCircle_mem {S : Set ℝ} {r : ℝ} {q : ℝ × ℂ} (hq : q ∈ puncturedTube S r) (t : I) :
    tubeCircle q t ∈ puncturedTube S r := by
  refine ⟨hq.1, mul_ne_zero (Complex.exp_ne_zero _) hq.2.1, ?_⟩
  change ‖Complex.exp (2 * π * (t : ℝ) * Complex.I) * q.2‖ < r
  rw [norm_mul, Complex.norm_exp]
  simpa using hq.2.2

end FundamentalGroup

namespace VanKampen

open FundamentalGroup

variable {H : Type*} [Group H] {Ω : Set (ℝ × ℂ)} {Φ : ∀ a b : ℝ × ℂ, Path a b → H}
  {S : Set ℝ} {r : ℝ}

/-- The exponential in the second coordinate. -/
noncomputable def tubeExp : C(ℝ × ℂ, ℝ × ℂ) :=
  ⟨fun x => (x.1, Complex.exp x.2), by fun_prop⟩

/-- The image under `tubeExp` of the segment from `x` to `y`. -/
noncomputable def tubeSeg (x y : ℝ × ℂ) : Path (tubeExp x) (tubeExp y) :=
  (Path.segment x y).map tubeExp.continuous

/-- A point of the image of a segment. -/
theorem tubeSeg_apply (x y : ℝ × ℂ) (t : I) :
    tubeSeg x y t = tubeExp (AffineMap.lineMap x y (t : ℝ)) :=
  congrArg tubeExp (Path.segment_apply x y t)

/-- The convex set that the exponential maps onto the punctured tube. -/
def tubeLog (S : Set ℝ) (r : ℝ) : Set (ℝ × ℂ) :=
  {x | x.1 ∈ S ∧ x.2.re < Real.log r}

/-- The set mapped onto the punctured tube is convex. -/
theorem convex_tubeLog (hS : Convex ℝ S) : Convex ℝ (tubeLog S r) :=
  hS.prod (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (Real.log r))

/-- The exponential maps `tubeLog S r` into the punctured tube. -/
theorem tubeExp_mem (hr : 0 < r) {x : ℝ × ℂ} (hx : x ∈ tubeLog S r) :
    tubeExp x ∈ puncturedTube S r := by
  refine ⟨hx.1, Complex.exp_ne_zero _, ?_⟩
  change ‖Complex.exp x.2‖ < r
  rw [Complex.norm_exp, ← Real.exp_log hr]
  exact Real.exp_lt_exp.2 hx.2

/-- The value of a cocycle on the image of a path of `tubeLog S r` depends only on the end
points. -/
theorem IsCocycleOn.map_tubeExp_eq (h : IsCocycleOn Ω Φ) (hS : Convex ℝ S) (hr : 0 < r)
    (hΩ : puncturedTube S r ⊆ Ω) {x y : ℝ × ℂ} (p : Path x y) (hp : ∀ t, p t ∈ tubeLog S r) :
    Φ _ _ (p.map tubeExp.continuous) = Φ _ _ (tubeSeg x y) := by
  have hx : x ∈ tubeLog S r := by simpa using hp 0
  have hy : y ∈ tubeLog S r := by simpa using hp 1
  have hseg : ∀ t, Path.segment x y t ∈ tubeLog S r := fun t => by
    rw [Path.segment_apply]
    exact (convex_tubeLog hS).lineMap_mem hx hy t.2
  have : ContractibleSpace (tubeLog S r) := (convex_tubeLog hS).contractibleSpace ⟨x, hx⟩
  let g : C(tubeLog S r, ℝ × ℂ) :=
    ⟨fun z => tubeExp z, tubeExp.continuous.comp continuous_subtype_val⟩
  refine ((congr_of_forall_eq Φ _ ((p.subtypeMk hp).map g.continuous) fun t => rfl).trans
    (h.map_eq g (fun z => hΩ (tubeExp_mem hr z.2)) _ ((Path.segment x y).subtypeMk hseg))).trans
    (congr_of_forall_eq Φ _ _ fun t => rfl)

/-- The values of a cocycle on images of segments are multiplicative. -/
theorem IsCocycleOn.tubeSeg_mul (h : IsCocycleOn Ω Φ) (hS : Convex ℝ S) (hr : 0 < r)
    (hΩ : puncturedTube S r ⊆ Ω) {x y z : ℝ × ℂ} (hx : x ∈ tubeLog S r) (hy : y ∈ tubeLog S r)
    (hz : z ∈ tubeLog S r) :
    Φ _ _ (tubeSeg x y) * Φ _ _ (tubeSeg y z) = Φ _ _ (tubeSeg x z) := by
  have hmem : ∀ {a b : ℝ × ℂ}, a ∈ tubeLog S r → b ∈ tubeLog S r →
      ∀ t, Path.segment a b t ∈ tubeLog S r := fun ha hb t => by
    rw [Path.segment_apply]
    exact (convex_tubeLog hS).lineMap_mem ha hb t.2
  have h1 : ∀ {a b : ℝ × ℂ}, a ∈ tubeLog S r → b ∈ tubeLog S r → ∀ t, tubeSeg a b t ∈ Ω :=
    fun ha hb t => hΩ (tubeExp_mem hr (hmem ha hb t))
  rw [← h.1 _ _ (h1 hx hy) (h1 hy hz),
    ← h.map_tubeExp_eq hS hr hΩ ((Path.segment x y).trans (Path.segment y z))
      (Path.trans_mem (hmem hx hy) (hmem hy hz))]
  refine congr_of_forall_eq Φ _ _ fun t => ?_
  simp only [tubeSeg, Path.map_trans]

omit [Group H] in
/-- The value on the image of a segment does not change when both ends move by the same multiple
of `2 π i`. -/
theorem apply_tubeSeg_add (Φ : ∀ a b : ℝ × ℂ, Path a b → H) (x y : ℝ × ℂ) (n : ℤ) :
    Φ _ _ (tubeSeg (x + (0, n * (2 * π * Complex.I))) (y + (0, n * (2 * π * Complex.I)))) =
      Φ _ _ (tubeSeg x y) := by
  refine congr_of_forall_eq Φ _ _ fun t => ?_
  have e : AffineMap.lineMap (x + (0, n * (2 * π * Complex.I)))
      (y + (0, n * (2 * π * Complex.I))) (t : ℝ) =
      AffineMap.lineMap x y (t : ℝ) + (0, n * (2 * π * Complex.I)) := by
    simp only [AffineMap.lineMap_apply_module]
    module
  rw [tubeSeg_apply, tubeSeg_apply, e]
  refine Prod.ext (add_zero _) ?_
  change Complex.exp (_ + n * (2 * π * Complex.I)) = _
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl

/-- Moving by a multiple of `2 π i` stays in `tubeLog S r`. -/
theorem add_mem_tubeLog {x : ℝ × ℂ} (hx : x ∈ tubeLog S r) (n : ℤ) :
    x + (0, n * (2 * π * Complex.I)) ∈ tubeLog S r := by
  refine ⟨by simpa using hx.1, ?_⟩
  simpa using hx.2

/-- The value on a segment covering `n` turns is the `n`-th power of the value on one turn. -/
theorem IsCocycleOn.tubeSeg_zpow (h : IsCocycleOn Ω Φ) (hS : Convex ℝ S) (hr : 0 < r)
    (hΩ : puncturedTube S r ⊆ Ω) {x : ℝ × ℂ} (hx : x ∈ tubeLog S r) (n : ℤ) :
    Φ _ _ (tubeSeg x (x + (0, n * (2 * π * Complex.I)))) =
      Φ _ _ (tubeSeg x (x + (0, 2 * π * Complex.I))) ^ n := by
  have h1 : x + (0, 2 * π * Complex.I) ∈ tubeLog S r := by simpa using add_mem_tubeLog hx 1
  have hstep : ∀ m : ℤ, Φ _ _ (tubeSeg x (x + (0, (m + 1 : ℤ) * (2 * π * Complex.I)))) =
      Φ _ _ (tubeSeg x (x + (0, m * (2 * π * Complex.I)))) *
        Φ _ _ (tubeSeg x (x + (0, 2 * π * Complex.I))) := by
    intro m
    have e : x + (0, ((m + 1 : ℤ) : ℂ) * (2 * π * Complex.I)) =
        x + (0, 2 * π * Complex.I) + (0, m * (2 * π * Complex.I)) := by
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
      ring
    rw [← h.tubeSeg_mul hS hr hΩ hx (add_mem_tubeLog hx m) (add_mem_tubeLog hx (m + 1))]
    congr 1
    rw [← apply_tubeSeg_add Φ x (x + (0, 2 * π * Complex.I)) m]
    exact congr_of_forall_eq Φ _ _ fun t => by rw [tubeSeg_apply, tubeSeg_apply, e]
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact h.of_forall_eq_const (c := tubeExp x) (hΩ (tubeExp_mem hr hx)) _ fun t => by
      rw [tubeSeg_apply]
      simp [show ((0, 0) : ℝ × ℂ) = 0 from rfl]
  | succ m ih => rw [hstep, ih, zpow_add_one]
  | pred m ih =>
    have h2 := hstep (-(m : ℤ) - 1)
    rw [sub_add_cancel, ih] at h2
    rw [zpow_sub_one, h2, mul_inv_cancel_right]

/-- A point of the punctured tube is the exponential of a point of `tubeLog S r`. -/
theorem exists_tubeLog {q : ℝ × ℂ} (hq : q ∈ puncturedTube S r) :
    ∃ x ∈ tubeLog S r, tubeExp x = q :=
  ⟨(q.1, Complex.log q.2), ⟨hq.1, by
    rw [Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 hq.2.1) hq.2.2⟩,
    Prod.ext rfl (Complex.exp_log hq.2.1)⟩

omit [Group H] in
/-- The circle through the exponential of `x` is the image of the segment over one turn. -/
theorem apply_tubeCircle (Φ : ∀ a b : ℝ × ℂ, Path a b → H) (x : ℝ × ℂ) :
    Φ _ _ (tubeCircle (tubeExp x)) = Φ _ _ (tubeSeg x (x + (0, 2 * π * Complex.I))) := by
  refine congr_of_forall_eq Φ _ _ fun t => ?_
  rw [tubeSeg_apply, tubeCircle_apply]
  refine Prod.ext ?_ ?_
  · simp [tubeExp, AffineMap.lineMap_apply_module', add_comm]
  · simp only [tubeExp, ContinuousMap.coe_mk, AffineMap.lineMap_apply_module', Prod.snd_add,
      Prod.smul_snd, add_sub_cancel_left, Complex.real_smul]
    rw [Complex.exp_add]
    congr 2
    ring

/-- A path of the punctured tube that starts at the exponential of `x` is the image of a path of
`tubeLog S r` that starts at `x`. -/
theorem exists_lift_tubeLog {x : ℝ × ℂ} {q : ℝ × ℂ} (p : Path (tubeExp x) q)
    (hp : ∀ t, p t ∈ puncturedTube S r) :
    ∃ (y : ℝ × ℂ) (l : Path x y), tubeExp y = q ∧ (∀ t, l t ∈ tubeLog S r) ∧
      ∀ t, tubeExp (l t) = p t := by
  have hc : Continuous fun t => (p t).2 := continuous_snd.comp p.continuous
  have h00 : Complex.exp x.2 = (p 0).2 := by
    rw [p.source]
    rfl
  obtain ⟨ℓ, hℓ, hexp, hℓ0⟩ := Complex.exists_continuous_log_path hc (fun t => (hp t).2.1) h00
  let l : Path x ((p 1).1, ℓ 1) :=
    { toFun := fun t => ((p t).1, ℓ t)
      continuous_toFun := (continuous_fst.comp p.continuous).prodMk hℓ
      source' := Prod.ext (by rw [p.source]; rfl) hℓ0
      target' := rfl }
  refine ⟨_, l, (show tubeExp ((p 1).1, ℓ 1) = p 1 from Prod.ext rfl (hexp 1)).trans p.target, fun t => ⟨(hp t).1, ?_⟩,
    fun t => Prod.ext rfl (hexp t)⟩
  change (ℓ t).re < Real.log r
  have hn : ‖(p t).2‖ = Real.exp (ℓ t).re := by rw [← hexp t, Complex.norm_exp]
  rw [← Real.log_exp (ℓ t).re, ← hn]
  exact Real.log_lt_log (norm_pos_iff.2 (hp t).2.1) (hp t).2.2

/-- **Loops of the punctured tube.** A cocycle sends every loop of the punctured tube to a power
of its value on the circle through the base point. -/
theorem IsCocycleOn.loop_mem_zpowers_tubeCircle (h : IsCocycleOn Ω Φ) (hS : Convex ℝ S)
    (hΩ : puncturedTube S r ⊆ Ω) {q : ℝ × ℂ} (p : Path q q)
    (hp : ∀ t, p t ∈ puncturedTube S r) :
    Φ _ _ p ∈ Subgroup.zpowers (Φ _ _ (tubeCircle q)) := by
  have hq : q ∈ puncturedTube S r := by simpa using hp 0
  have hr : 0 < r := (norm_nonneg _).trans_lt hq.2.2
  obtain ⟨x, hx, rfl⟩ := exists_tubeLog hq
  obtain ⟨y, l, hy, hl, hlp⟩ := exists_lift_tubeLog p hp
  obtain ⟨n, hn⟩ : ∃ n : ℤ, y.2 = x.2 + n * (2 * π * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.snd hy)
  have hy' : y = x + (0, n * (2 * π * Complex.I)) :=
    Prod.ext ((congrArg Prod.fst hy).trans (add_zero x.1).symm) hn
  subst hy'
  refine ⟨n, ?_⟩
  change Φ _ _ (tubeCircle (tubeExp x)) ^ n = Φ _ _ p
  rw [apply_tubeCircle Φ, ← h.tubeSeg_zpow hS hr hΩ hx,
    ← h.map_tubeExp_eq hS hr hΩ l hl]
  exact congr_of_forall_eq Φ _ _ hlp

/-- **Circles of the punctured tube.** The value of a cocycle on the circle through the start of
a path of the punctured tube is conjugate by the value on the path to the value on the circle
through its end. -/
theorem IsCocycleOn.tubeCircle_eq_conj (h : IsCocycleOn Ω Φ) (hS : Convex ℝ S)
    (hΩ : puncturedTube S r ⊆ Ω) {q q' : ℝ × ℂ} (p : Path q q')
    (hp : ∀ t, p t ∈ puncturedTube S r) :
    Φ _ _ (tubeCircle q) = Φ _ _ p * Φ _ _ (tubeCircle q') * (Φ _ _ p)⁻¹ := by
  have hq : q ∈ puncturedTube S r := by simpa using hp 0
  have hr : 0 < r := (norm_nonneg _).trans_lt hq.2.2
  obtain ⟨x, hx, rfl⟩ := exists_tubeLog hq
  obtain ⟨y, l, rfl, hl, hlp⟩ := exists_lift_tubeLog p hp
  have hy : y ∈ tubeLog S r := by simpa using hl 1
  have hx1 : x + (0, 2 * π * Complex.I) ∈ tubeLog S r := by simpa using add_mem_tubeLog hx 1
  have hy1 : y + (0, 2 * π * Complex.I) ∈ tubeLog S r := by simpa using add_mem_tubeLog hy 1
  have hp' : Φ _ _ p = Φ _ _ (tubeSeg x y) := by
    rw [← h.map_tubeExp_eq hS hr hΩ l hl]
    exact congr_of_forall_eq Φ _ _ fun t => (hlp t).symm
  have hp1 : Φ _ _ (tubeSeg (x + (0, 2 * π * Complex.I)) (y + (0, 2 * π * Complex.I))) =
      Φ _ _ (tubeSeg x y) := by
    refine (congr_of_forall_eq Φ _ _ fun t => ?_).trans (apply_tubeSeg_add Φ x y 1)
    simp [tubeSeg_apply]
  have h1 := h.tubeSeg_mul hS hr hΩ hx hx1 hy1
  have h2 := h.tubeSeg_mul hS hr hΩ hx hy hy1
  rw [hp1, ← h2] at h1
  rw [apply_tubeCircle Φ, apply_tubeCircle Φ, hp', ← h1, mul_inv_cancel_right]

end VanKampen
