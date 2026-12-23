/-
Any two of the three axes of a mutation are exchanged by a change of coordinates.
-/
import Canon.Knot.ConwayMutation
import Canon.Lemmas.Khovanov.Mutation.MutationAlong
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Changing the axis of a mutation

A twist of the ball about the second axis, by an angle proportional to the height along that axis
on the unit sphere, commutes with the three half turns and carries the square `(0, ±1, ±1)/√2` to
the square `(±1, ±1, 0)/√2`.  With permutations of the coordinates it gives, for any two axes, a
diffeomorphism of `ℝ³` that keeps the norm and the four points and carries the one half turn to
the other.  Composed with it, the coordinates of a mutation about one axis are coordinates of the
same mutation about the other.

* `FurtherTheory.MutationAxes.exists_isAxisChange`: the diffeomorphisms.
* `FurtherTheory.MutationAxes.IsAxisChange.isMutationAlong`: their effect on a mutation.
-/

open scoped Manifold ContDiff
open Metric Real Knot

noncomputable section

namespace FurtherTheory.MutationAxes

/-- A diffeomorphism of `ℝ³` that keeps the norm and the four radial segments near the sphere and
carries the half turn about the axis `b` to the one about `a`. -/
structure IsAxisChange (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    Prop where
  /-- Smoothness. -/
  contDiff : ContDiff ℝ ∞ G
  /-- A smooth inverse. -/
  exists_inverse : ∃ H, ContDiff ℝ ∞ H ∧ (∀ x, H (G x) = x) ∧ ∀ x, G (H x) = x
  /-- The norm is kept. -/
  norm_eq : ∀ x, ‖G x‖ = ‖x‖
  /-- The half turns correspond. -/
  turn : ∀ x, G (halfTurn b x) = halfTurn a (G x)
  /-- The four points are kept as a set. -/
  points : ∀ x, G x ∈ mutationPoints ↔ x ∈ mutationPoints
  /-- Near the sphere rays go to rays. -/
  ray : ∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ), ‖x‖ = 1 → 3 / 4 ≤ r → G (r • x) = r • G x

/-- Two changes of axes compose. -/
theorem IsAxisChange.comp {G H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {a b c : Fin 3} (hG : IsAxisChange G a b) (hH : IsAxisChange H b c) :
    IsAxisChange (G ∘ H) a c := by
  obtain ⟨G', hG'c, hG'1, hG'2⟩ := hG.exists_inverse
  obtain ⟨H', hH'c, hH'1, hH'2⟩ := hH.exists_inverse
  refine ⟨hG.contDiff.comp hH.contDiff, ⟨H' ∘ G', hH'c.comp hG'c, fun x => ?_, fun x => ?_⟩,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x r hx hr => ?_⟩
  · simp [hG'1, hH'1]
  · simp [hH'2, hG'2]
  · simp [hG.norm_eq, hH.norm_eq]
  · simp [hH.turn, hG.turn]
  · simp [hG.points, hH.points]
  · simp [hH.ray x r hx hr, hG.ray (H x) r (by rw [hH.norm_eq, hx]) hr]

/-- The coordinates `φ ∘ G` of a change of axes turn a mutation about `a` into one about `b`. -/
theorem IsAxisChange.isMutationAlong {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L L' : Link (𝓡 3) M n}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {a b : Fin 3} (hG : IsAxisChange G a b) (h : L.IsMutationAlong L' ψ a) :
    L.IsMutationAlong L' (ψ ∘ G) b := by
  obtain ⟨H, hHc, hHG, hGH⟩ := hG.exists_inverse
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  obtain ⟨ε, hε⟩ := h.direction_inside
  let D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun y => mfderiv (𝓡 3) (𝓡 3) ψ y
  have hGd : Differentiable ℝ G := hG.contDiff.differentiable (by simp)
  have hd : ∀ x w : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) (𝓡 3) (ψ ∘ G) x w = D (G x) (fderiv ℝ G x w) := by
    intro x w
    have hg : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (G x) := h.contMDiff.mdifferentiableAt (by simp)
    rw [(hg.hasMFDerivAt.comp x (hGd x).hasFDerivAt.hasMFDerivAt).mfderiv]
    rfl
  have hGi : ∀ x, Function.Injective (fderiv ℝ G x) := fun x v w e => by
    have hc : (fderiv ℝ H (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp x (hHc.differentiable (by simp) _) (hGd x),
        show H ∘ G = id from funext hHG]
      exact fderiv_id
    simpa using (DFunLike.congr_fun hc v).symm.trans
      ((congrArg (fderiv ℝ H (G x)) e).trans (DFunLike.congr_fun hc w))
  have hball : (ψ ∘ G) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 = ψ '' ball 0 1 := by
    rw [Set.image_comp]
    congr 1
    ext y
    refine ⟨?_, fun hy => ⟨H y, ?_, hGH y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [hG.norm_eq] using hx
    · rw [mem_ball_zero_iff, ← hG.norm_eq, hGH]
      exact mem_ball_zero_iff.1 hy
  refine ⟨h.contMDiff.comp hG.contDiff.contMDiff,
    h.injective.comp (Function.LeftInverse.injective hHG), fun x v w e => ?_,
    ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun x hx => ?_⟩,
    fun q hq => h.carrier_outside q (hball ▸ hq), fun x hx => ?_,
    fun i t j s he hq => h.direction_outside i t j s he (hball ▸ hq),
    ⟨ε, fun x hx i t j s w hi hj hw => ?_⟩⟩
  · exact hGi x (h.mfderiv_injective (G x) ((hd x v).symm.trans (e.trans (hd x w))))
  · have h1 : |‖x‖ - 1| < δ := hx.trans_le (min_le_left _ _)
    have h2 : 3 / 4 ≤ ‖x‖ := by linarith [(abs_lt.1 (hx.trans_le (min_le_right _ _))).1]
    have hx0 : ‖x‖ ≠ 0 := by linarith
    rw [Function.comp_apply, hrad (G x) (by rwa [hG.norm_eq]), hG.norm_eq]
    constructor
    · rintro ⟨p, hp, hxp⟩
      refine ⟨‖x‖⁻¹ • x, (hG.points _).1 ?_, by rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]⟩
      have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.1 hx0)
      have hr := hG.ray _ ‖x‖ hu h2
      rw [smul_smul, mul_inv_cancel₀ hx0, one_smul, hxp] at hr
      exact smul_right_injective _ hx0 hr ▸ hp
    · rintro ⟨p, hp, hxp⟩
      refine ⟨G p, (hG.points p).2 hp, ?_⟩
      have hu : ‖p‖ = 1 := by
        have := congrArg norm hxp
        rw [norm_smul, norm_norm] at this
        exact mul_left_cancel₀ hx0 (this.symm.trans (mul_one _).symm)
      rw [← hG.ray p ‖x‖ hu h2, ← hxp]
  · rw [Function.comp_apply, Function.comp_apply, hG.turn]
    exact h.carrier_inside (G x) (by rw [mem_closedBall_zero_iff, hG.norm_eq]; simpa using hx)
  · obtain ⟨c, hc, hv⟩ := hε (G x) (by rw [mem_closedBall_zero_iff, hG.norm_eq]; simpa using hx)
      i t j s (fderiv ℝ G x w) hi (by rw [hj, Function.comp_apply, hG.turn])
      ((hd x w).symm.trans hw)
    refine ⟨c, hc, hv.trans (congrArg _ ?_)⟩
    refine Eq.trans ?_ (hd _ _).symm
    have hA : HasFDerivAt (fun y => G (axisTurn b y))
        ((fderiv ℝ G (axisTurn b x)).comp
          (axisTurn b : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) x :=
      (hGd (axisTurn b x)).hasFDerivAt.comp x (axisTurn b).hasFDerivAt
    have hB := (axisTurn a).hasFDerivAt.comp x (hGd x).hasFDerivAt
    have he : (fun y => G (axisTurn b y)) = axisTurn a ∘ G := funext fun y => by
      simp only [Function.comp_apply, ← Link.halfTurn_eq_axisTurn]
      exact hG.turn y
    have hw' := DFunLike.congr_fun ((he ▸ hA).unique hB) w
    rw [hG.turn, Link.halfTurn_eq_axisTurn b x, Link.halfTurn_eq_axisTurn b w]
    show D (halfTurn a (G x)) (halfTurn a (fderiv ℝ G x w)) =
      D (halfTurn a (G x)) (fderiv ℝ G (axisTurn b x) (axisTurn b w))
    rw [Link.halfTurn_eq_axisTurn a (fderiv ℝ G x w)]
    exact congrArg _ hw'.symm

/-- The exchange of the `i`-th and `j`-th coordinates. -/
def swap (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k => x (Equiv.swap i j k)

/-- An exchange undoes itself. -/
theorem swap_swap (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : swap i j (swap i j x) = x := by
  ext k; simp [swap]

/-- Exchanges are smooth. -/
theorem contDiff_swap (i j : Fin 3) : ContDiff ℝ ∞ (swap i j) :=
  contDiff_piLp' 2 fun k => contDiff_piLp_apply (p := 2) (i := Equiv.swap i j k)

/-- Exchanges keep the norm. -/
theorem norm_swap (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ‖swap i j x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (Equiv.swap i j) fun k => ‖x k‖ ^ 2

/-- An exchange carries half turns to half turns. -/
theorem swap_halfTurn (i j b : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    swap i j (halfTurn b x) = halfTurn (Equiv.swap i j b) (swap i j x) := by
  ext k
  have : Equiv.swap i j k = b ↔ k = Equiv.swap i j b := Equiv.swap_apply_eq_iff
  simp [swap, halfTurn, this]

/-- The exchange of the first two axes. -/
theorem isAxisChange_swap : IsAxisChange (swap 0 1) 1 0 := by
  refine ⟨contDiff_swap 0 1, ⟨swap 0 1, contDiff_swap 0 1, swap_swap 0 1, swap_swap 0 1⟩,
    norm_swap 0 1, fun x => by simpa using swap_halfTurn 0 1 0 x, fun x => ?_, fun x r _ _ => ?_⟩
  · simp [mutationPoints, swap, Equiv.swap_apply_def]
    tauto
  · ext k; simp [swap]

/-- The cut-off reciprocal norm: zero near the origin and `1 / ‖x‖` from norm `3/4` on. -/
def weight (x : EuclideanSpace ℝ (Fin 3)) : ℝ := smoothTransition (4 * ‖x‖ ^ 2 - 1) / ‖x‖

/-- The weight is smooth. -/
theorem contDiff_weight : ContDiff ℝ ∞ weight := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
    rw [mem_ball, hx, dist_zero_right] at hy
    rw [weight, smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_div]
  · exact (smoothTransition.contDiffAt.comp x
      ((contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt).sub contDiffAt_const)).div
      (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.2 hx)

/-- The weight away from the origin. -/
theorem weight_eq {x : EuclideanSpace ℝ (Fin 3)} (h : 3 / 4 ≤ ‖x‖) : weight x = ‖x‖⁻¹ := by
  rw [weight, smoothTransition.one_of_one_le (by nlinarith), one_div]

/-- The rotation about the second axis by the angle `θ`. -/
def rot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos θ * x 0 + sin θ * x 2, x 1, -sin θ * x 0 + cos θ * x 2]

/-- The angle of the twist. -/
def angle (x : EuclideanSpace ℝ (Fin 3)) : ℝ := π / sqrt 2 * (x 1 * weight x)

/-- The twist, with a sign for its direction. -/
def twist (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rot (σ * angle x) x

/-- A rotation keeps the norm. -/
theorem norm_rot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖rot θ x‖ = ‖x‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [rot, Fin.sum_univ_three]
  linear_combination (x 0 ^ 2 + x 2 ^ 2) * sin_sq_add_cos_sq θ

/-- The angle does not see a rotation about the second axis. -/
theorem angle_rot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : angle (rot θ x) = angle x := by
  simp [angle, weight, norm_rot]
  simp [rot]

/-- The two twists are inverse to each other. -/
theorem twist_twist (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : twist (-σ) (twist σ x) = x := by
  rw [twist, twist, angle_rot, neg_mul]
  have := sin_sq_add_cos_sq (σ * angle x)
  ext k
  fin_cases k <;> simp [rot]
  · linear_combination x 0 * this
  · linear_combination x 2 * this

/-- The twist is smooth. -/
theorem contDiff_twist (σ : ℝ) : ContDiff ℝ ∞ (twist σ) := by
  have hc : ∀ k, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x k := fun k =>
    contDiff_piLp_apply (p := 2) (i := k)
  have ha : ContDiff ℝ ∞ fun x => σ * angle x :=
    contDiff_const.mul (contDiff_const.mul ((hc 1).mul contDiff_weight))
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [twist, rot] <;> fun_prop

/-- The twist commutes with the half turns. -/
theorem twist_halfTurn (σ : ℝ) (b : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    twist σ (halfTurn b x) = halfTurn b (twist σ x) := by
  have hn : ‖halfTurn b x‖ = ‖x‖ := by
    rw [Link.halfTurn_eq_axisTurn, Link.norm_axisTurn]
  ext k
  fin_cases b <;> fin_cases k <;> simp [twist, rot, angle, weight, halfTurn] at hn ⊢ <;>
    simp [hn] <;> ring

/-- The twist sends the rays near the sphere to rays. -/
theorem twist_ray (σ : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (r : ℝ) (hx : ‖x‖ = 1)
    (hr : 3 / 4 ≤ r) : twist σ (r • x) = r • twist σ x := by
  have hn : ‖r • x‖ = r := by rw [norm_smul, hx, mul_one, norm_of_nonneg (by linarith)]
  have ha : angle (r • x) = angle x := by
    rw [angle, angle, weight_eq (by rw [hn]; exact hr), weight_eq (by rw [hx]; norm_num), hn, hx,
      inv_one, mul_one, PiLp.smul_apply, smul_eq_mul]
    field_simp [show r ≠ 0 by linarith]
  rw [twist, twist, ha]
  ext k; fin_cases k <;> simp [rot] <;> ring

/-- The twist after the exchange of the first and last axes keeps the four points. -/
theorem twist_swap_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) :
    twist 1 (swap 0 2 p) ∈ mutationPoints ∧ swap 0 2 (twist (-1) p) ∈ mutationPoints := by
  obtain ⟨h0, h1, h2⟩ := hp
  have hn : ‖p‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, h0, h1, h2]
    simp [inv_pow]
    norm_num
  have hw : weight (swap 0 2 p) = 1 ∧ weight p = 1 := by
    constructor <;> rw [weight_eq] <;> simp [norm_swap, hn] <;> norm_num
  have hs : (0 : ℝ) ≤ (sqrt 2)⁻¹ := by positivity
  have e : π / sqrt 2 * (sqrt 2)⁻¹ = π / 2 := by
    field_simp
    rw [sq_sqrt (by norm_num)]
  have e' : π / sqrt 2 * -(sqrt 2)⁻¹ = -(π / 2) := by rw [mul_neg, e]
  rcases (abs_eq hs).1 h1 with h | h <;> constructor <;> simp only [twist, angle, hw, mul_one] <;>
    simp +decide [mutationPoints, rot, swap, h, h2, h0, e, e', Equiv.swap_apply_def]

/-- **The change of the first axis into the last.** -/
theorem isAxisChange_twist : IsAxisChange (twist 1 ∘ swap 0 2) 0 2 := by
  refine ⟨(contDiff_twist 1).comp (contDiff_swap 0 2),
    ⟨swap 0 2 ∘ twist (-1), (contDiff_swap 0 2).comp (contDiff_twist (-1)), fun x => ?_,
      fun x => ?_⟩, fun x => ?_, fun x => ?_, fun x => ⟨fun h => ?_, fun h => (twist_swap_mem h).1⟩,
    fun x r hx hr => ?_⟩
  · simp [twist_twist, swap_swap]
  · have := twist_twist (-1) x
    simp only [neg_neg] at this
    simp [swap_swap, this]
  · simp [twist, norm_rot, norm_swap]
  · simp [swap_halfTurn, twist_halfTurn]
  · have := (twist_swap_mem h).2
    simpa [twist_twist, swap_swap] using this
  · have hs : swap 0 2 (r • x) = r • swap 0 2 x := by ext k; simp [swap]
    simp only [Function.comp_apply, hs]
    exact twist_ray 1 r (by rw [norm_swap, hx]) hr

/-- The identity changes no axis. -/
theorem isAxisChange_id (a : Fin 3) : IsAxisChange id a a :=
  ⟨contDiff_id, ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl, fun _ _ _ _ => rfl⟩

/-- Every axis can be carried to the vertical one. -/
theorem exists_isAxisChange (a : Fin 3) : ∃ G, IsAxisChange G a 2 := by
  fin_cases a
  · exact ⟨_, isAxisChange_twist⟩
  · exact ⟨_, isAxisChange_swap.comp isAxisChange_twist⟩
  · exact ⟨_, isAxisChange_id 2⟩

end FurtherTheory.MutationAxes
