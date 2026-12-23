import Canon.Topology.Knot.KhovanovRozansky.Cobordism
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Twists of space and the tangles they carry along

A twist turns the horizontal circles inside a vertical cylinder by angles that depend on their
radius and height, and moves nothing outside.  It is given by the tangents of the half angles, so
that everything is a rational function.  A tangle is carried along by every diffeomorphism of space
that fixes its boundary points and keeps the open ball; these are the models of Reidemeister moves
for the tests of movies.
-/

open Set Topology

noncomputable section

namespace KhovanovRozansky.Twist

variable {I : Type} [Fintype I] {p : I ↪ ℝ × ℝ} {s : I → ℤˣ} {hs : IsBalanced s}

/-! ### Rotations of the horizontal planes -/

/-- The rotation of the horizontal plane with `k` the tangent of half the angle. -/
def rot (k : ℝ) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (((v.1.1 * (1 - k ^ 2) - v.1.2 * (2 * k)) / (1 + k ^ 2),
    (v.1.1 * (2 * k) + v.1.2 * (1 - k ^ 2)) / (1 + k ^ 2)), v.2)

/-- A rotation keeps the distance from the axis. -/
theorem sq_rot (k : ℝ) (v : (ℝ × ℝ) × ℝ) :
    (rot k v).1.1 ^ 2 + (rot k v).1.2 ^ 2 = v.1.1 ^ 2 + v.1.2 ^ 2 := by
  have : (0 : ℝ) < 1 + k ^ 2 := by positivity
  simp only [rot]
  field_simp
  ring

/-- Opposite rotations undo each other. -/
theorem rot_neg_rot (k : ℝ) (v : (ℝ × ℝ) × ℝ) : rot (-k) (rot k v) = v := by
  have : (0 : ℝ) < 1 + k ^ 2 := by positivity
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [rot, neg_sq] <;> field_simp <;> ring

/-- The rotation by the zero angle is the identity. -/
theorem rot_zero (v : (ℝ × ℝ) × ℝ) : rot 0 v = v := by simp [rot]

/-- Rotations by a continuously differentiable angle. -/
theorem contDiff_rot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : X → ℝ}
    {f : X → (ℝ × ℝ) × ℝ} (hk : ContDiff ℝ 1 k) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 fun x => rot (k x) (f x) := by
  have hne : ∀ x, 1 + k x ^ 2 ≠ 0 := fun x => by positivity
  simp only [rot]
  exact (((by fun_prop : ContDiff ℝ 1 _).div (by fun_prop) hne).prodMk
    ((by fun_prop : ContDiff ℝ 1 _).div (by fun_prop) hne)).prodMk (by fun_prop)

/-- The square of the positive part is continuously differentiable. -/
theorem contDiff_sq_max : ContDiff ℝ 1 fun x : ℝ => max x 0 ^ 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max x 0) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [max_eq_right hx.le, mul_zero]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hx] with y hy
      rw [max_eq_right hy.le]
      norm_num
    · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, max_self, smul_zero, sub_zero]
      refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound' ?_)
        (Asymptotics.isLittleO_pow_id one_lt_two)
      refine Filter.Eventually.of_forall fun y => ?_
      rcases le_total y 0 with hy | hy
      · simp [max_eq_right hy, sq_nonneg]
      · simp [max_eq_left hy]
    · rw [max_eq_left hx.le]
      refine ((hasDerivAt_pow 2 x).congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [max_eq_left hy.le]
  refine contDiff_one_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [funext fun x => (hd x).deriv]
  fun_prop

/-! ### Twists -/

/-- The tangent of half the angle by which the point `v` is turned at the time `t`: it depends on
the height through `f` and vanishes outside the cylinder with the squared radius `r`. -/
def halfTan (f : ℝ → ℝ) (r t : ℝ) (v : (ℝ × ℝ) × ℝ) : ℝ :=
  t * (f v.2 * max (r - (v.1.1 ^ 2 + v.1.2 ^ 2)) 0 ^ 2)

/-- A rotation does not change the angle by which a point is turned. -/
theorem halfTan_rot (f : ℝ → ℝ) (r t k : ℝ) (v : (ℝ × ℝ) × ℝ) :
    halfTan f r t (rot k v) = halfTan f r t v := by
  simp only [halfTan, sq_rot]
  rfl

/-- Outside the cylinder nothing is turned. -/
theorem halfTan_eq_zero (f : ℝ → ℝ) {r : ℝ} (t : ℝ) {v : (ℝ × ℝ) × ℝ}
    (h : r ≤ v.1.1 ^ 2 + v.1.2 ^ 2) : halfTan f r t v = 0 := by
  simp [halfTan, max_eq_right (sub_nonpos.2 h)]

variable {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (r : ℝ)

include hf in
theorem contDiff_halfTan : ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => halfTan f r q.1 q.2 :=
  contDiff_fst.mul ((hf.comp (contDiff_snd.comp contDiff_snd)).mul
    (contDiff_sq_max.comp (f := fun q : ℝ × ((ℝ × ℝ) × ℝ) => r - (q.2.1.1 ^ 2 + q.2.1.2 ^ 2))
      (by fun_prop)))

include hf in
theorem contDiff_halfTan_at (t : ℝ) : ContDiff ℝ 1 (halfTan f r t) :=
  (contDiff_halfTan hf r).comp (f := fun v => (t, v)) (contDiff_const.prodMk contDiff_id)

/-- The twist at the time `t`. -/
def twist (t : ℝ) : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun v := rot (halfTan f r t v) v
  invFun v := rot (-halfTan f r t v) v
  left_inv v := by simp only [halfTan_rot, rot_neg_rot]
  right_inv v := by
    have h := rot_neg_rot (-halfTan f r t v) v
    rw [neg_neg] at h
    simpa only [halfTan_rot] using h
  continuous_toFun := (contDiff_rot (contDiff_halfTan_at hf r t) contDiff_id).continuous
  continuous_invFun := (contDiff_rot (contDiff_halfTan_at hf r t).neg contDiff_id).continuous

/-- The twist and its inverse are continuously differentiable in the time and the point. -/
theorem contDiff_twist : ContDiff ℝ 1 (fun q : ℝ × ((ℝ × ℝ) × ℝ) => twist hf r q.1 q.2) ∧
    ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => (twist hf r q.1).symm q.2 :=
  ⟨contDiff_rot (contDiff_halfTan hf r) contDiff_snd,
    contDiff_rot (contDiff_halfTan hf r).neg contDiff_snd⟩

/-- The twist at one time is a diffeomorphism. -/
theorem contDiff_twist_at (t : ℝ) :
    ContDiff ℝ 1 (twist hf r t) ∧ ContDiff ℝ 1 (twist hf r t).symm :=
  ⟨contDiff_rot (contDiff_halfTan_at hf r t) contDiff_id,
    contDiff_rot (contDiff_halfTan_at hf r t).neg contDiff_id⟩

/-- The twist moves nothing outside the cylinder. -/
theorem twist_of_le (t : ℝ) {v : (ℝ × ℝ) × ℝ} (h : r ≤ v.1.1 ^ 2 + v.1.2 ^ 2) :
    twist hf r t v = v := by
  show rot (halfTan f r t v) v = v
  rw [halfTan_eq_zero f t h, rot_zero]

/-! ### Tangles carried along -/

/-- A diffeomorphism does not stop a moving point. -/
theorem deriv_homeomorph_ne {H : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ}
    (hH : ContDiff ℝ 1 H ∧ ContDiff ℝ 1 H.symm) {γ : ℝ → (ℝ × ℝ) × ℝ} (hγ : ContDiff ℝ 1 γ) {u : ℝ}
    (h : deriv γ u ≠ 0) : deriv (fun u => H (γ u)) u ≠ 0 := by
  intro h0
  have hd : HasDerivAt (fun u => H (γ u)) 0 u :=
    h0 ▸ ((hH.1.comp hγ).differentiable one_ne_zero u).hasDerivAt
  have hd' := (hH.2.differentiable one_ne_zero (H (γ u))).hasFDerivAt.comp_hasDerivAt u hd
  rw [map_zero] at hd'
  refine h (hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).deriv
  exact (H.symm_apply_apply (γ u)).symm

/-- The tangle to which the twist carries `L` at the time `1`. -/
def twisted (L : BallTangle p s hs) {r : ℝ} (hr : r ≤ 1) : BallTangle p s hs where
  onCircle := L.onCircle
  N := L.N
  emb := twist hf r 1 ∘ L.emb
  isEmbedding := (twist hf r 1).isEmbedding.comp L.isEmbedding
  boundary i := by
    rw [Function.comp_apply, L.boundary]
    exact twist_of_le hf r 1 (hr.trans (L.onCircle i).ge)
  interior x hx := by
    show (rot _ _).1.1 ^ 2 + (rot _ _).1.2 ^ 2 + (rot _ (L.emb x)).2 ^ 2 < 1
    rw [sq_rot]
    exact L.interior x hx
  regular := by
    have hH := contDiff_twist_at hf r 1
    constructor <;> intro t
    · obtain ⟨γ, hγ, hne, he⟩ := L.regular.1 t
      exact ⟨fun u => twist hf r 1 (γ u), hH.1.comp hγ, fun u => deriv_homeomorph_ne hH hγ (hne u),
        fun u => congrArg _ (he u)⟩
    · obtain ⟨γ, hγ, hne, he⟩ := L.regular.2 t
      exact ⟨fun u => twist hf r 1 (γ u), hH.1.comp hγ, fun u => deriv_homeomorph_ne hH hγ (hne u),
        fun u => congrArg _ (he u)⟩

end KhovanovRozansky.Twist
