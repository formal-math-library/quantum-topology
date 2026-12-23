/-
The Jacobian of the separation of two strips at a crossing.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.CorePairs

/-!
# The Jacobian at a crossing

In the coordinates height and angle of the two spheres the separation of two strips has at a
crossing a Jacobian whose sign is minus the product of the two branch signs times the sign of the
crossing.

## Main definitions

* `Knot.AlexanderOne.Chain.flatten`, `Knot.AlexanderOne.Chain.MovieChain.stripAngle`,
  `Knot.AlexanderOne.Chain.ChainSystem.separation4`, `Knot.AlexanderOne.Chain.jacobian`.

## Main results

* `Knot.AlexanderOne.Chain.ChainSystem.sign_jacobian_crossing`
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real Function Filter Metric

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- A point of `ℝ³ × ℝ` as a point of `ℝ⁴`, the height last. -/
def flatten : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x : EuclideanSpace ℝ (Fin 3) × ℝ =>
        (!₂[x.1 0, x.1 1, x.1 2, x.2] : EuclideanSpace ℝ (Fin 4))
      invFun := fun w : EuclideanSpace ℝ (Fin 4) =>
        ((!₂[w 0, w 1, w 2] : EuclideanSpace ℝ (Fin 3)), w 3)
      left_inv := fun x => by
        refine Prod.ext (PiLp.ext fun i => ?_) (by simp)
        fin_cases i <;> simp
      right_inv := fun w => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp
      map_add' := fun x y => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp
      map_smul' := fun c x => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp }

/-- The coordinates of a flattened point. -/
theorem flatten_apply (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    flatten x = !₂[x.1 0, x.1 1, x.1 2, x.2] := rfl

/-- The determinant of two horizontal vectors and two moving ones. -/
theorem det_flatten (a b c d : EuclideanSpace ℝ (Fin 3)) (k l s : ℝ) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![flatten (a, 0), flatten (k • b, k * s), flatten (c, 0), flatten (l • d, l * s)] =
      -(k * l * s) * tripleProduct a c (b - d) := by
  rw [Module.Basis.det_apply, tripleProduct, Matrix.det_fin_three, Matrix.det_succ_row_zero,
    Fin.sum_univ_four]
  simp [Module.Basis.toMatrix_apply, flatten_apply, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- The four partial derivatives of a map of two pairs (height, angle), as a determinant with
angle before height. -/
def jacobian (f : (ℝ × ℝ) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 4)) (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    ![fderiv ℝ f y ((0, 1), 0), fderiv ℝ f y ((1, 0), 0), fderiv ℝ f y (0, (0, 1)),
      fderiv ℝ f y (0, (1, 0))]

/-- Where the Jacobian does not vanish the differential is injective. -/
theorem injective_of_jacobian_ne_zero {f : (ℝ × ℝ) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 4)}
    {y : (ℝ × ℝ) × (ℝ × ℝ)} (h : jacobian f y ≠ 0) : Injective (fderiv ℝ f y) := by
  have hspan := ((Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).2
    (isUnit_iff_ne_zero.2 h)).2
  have hsurj : Surjective (fderiv ℝ f y) := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top, eq_top_iff, ← hspan,
      Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i <;> exact ⟨_, rfl⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f y : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) (by simp)).2 hsurj

namespace MovieChain

variable (Q : MovieChain)

/-- A strip in height and angle, flattened. -/
def stripAngle (p : Fin Q.pieces) (v : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  flatten (Q.stripMap p (sphereAngle y.1 y.2, v))

/-- Height and angle depend smoothly on themselves off the poles. -/
theorem contDiffAt_sphereAngle {y : ℝ × ℝ} (hy : |y.1| < 1) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => sphereAngle y.1 y.2) y := by
  have hp : 0 < 1 - y.1 ^ 2 := by nlinarith [sq_abs y.1, abs_nonneg y.1]
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => √(1 - y.1 ^ 2)) y :=
    (contDiffAt_const.sub (contDiffAt_fst.pow 2)).sqrt hp.ne'
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [sphereAngle] using hs.mul (contDiff_cos.contDiffAt.comp y contDiffAt_snd)
  · simpa [sphereAngle] using hs.mul (contDiff_sin.contDiffAt.comp y contDiffAt_snd)
  · simp [sphereAngle]; exact contDiffAt_fst

/-- A strip is smooth in fibre, height and angle off the poles. -/
theorem contDiffAt_stripAngle (p : Fin Q.pieces) (v : EuclideanSpace ℝ (Fin 2)) {y : ℝ × ℝ}
    (hy : |y.1| < 1) : ContDiffAt ℝ ∞ (uncurry (Q.stripAngle p)) (v, y) := by
  have hne : planePart (sphereAngle y.1 y.2) ≠ 0 := fun h => by
    have hn := norm_planePart (norm_sphereAngle hy.le y.2)
    rw [h, norm_zero] at hn
    have := sqrt_eq_zero'.1 hn.symm
    simp [sphereAngle] at this
    linarith [abs_lt.1 (show |y.1| < |(1 : ℝ)| by rwa [abs_one])]
  refine flatten.contDiff.contDiffAt.comp (v, y) (ContDiffAt.comp (g := Q.stripMap p)
    (f := fun w : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) => (sphereAngle w.2.1 w.2.2, w.1)) (v, y)
      (Q.contDiffAt_stripMap p hne v) ?_)
  exact ((contDiffAt_sphereAngle hy).comp (f := fun w : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) => w.2)
    (v, y) contDiffAt_snd).prodMk contDiffAt_fst

end MovieChain

namespace ChainSystem

variable (S : ChainSystem)

/-- The strip of the movie of a branch in height and angle. -/
def branchStrip (B : S.Branch) : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) :=
  (S.owner B).stripAngle B.1.2

/-- The separation of the strip of `B` from the pushed strip of `B'`. -/
def separation4 (B B' : S.Branch) (v : EuclideanSpace ℝ (Fin 2)) (y : (ℝ × ℝ) × (ℝ × ℝ)) :
    EuclideanSpace ℝ (Fin 4) :=
  S.branchStrip B 0 y.1 - S.branchStrip B' v y.2

/-- The height and angle coordinates of a crossing. -/
def crossingCoord (B B' : S.Branch) (x : ℝ × ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((S.branchCoord B x.1, x.2.1), (S.branchCoord B' x.1, x.2.2))

/-- The sign of a branch: `1` for the leaving one. -/
def branchSign (B : S.Branch) : ℤ := if B.2 then 1 else -1

/-- Near a branch point the core strip is the moving curve at the height of its time. -/
theorem branchStrip_eventuallyEq (B : S.Branch) {c : ℝ} (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (t : ℝ) :
    S.branchStrip B 0 =ᶠ[𝓝 (S.branchCoord B c, t)] fun y =>
      flatten (S.movie B (levelTime ((S.owner B).level y.1)) y.2,
        (S.owner B).base + (S.owner B).slope * levelTime ((S.owner B).level y.1)) := by
  have habs : |c| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hlev : Continuous fun y : ℝ × ℝ => (S.owner B).level y.1 :=
    (continuous_const.mul continuous_fst).add continuous_const
  have h0 : (S.owner B).level (S.branchCoord B c) - 2 * (B.1.2 : ℝ) = branchOffset B.2 c := by
    rw [S.level_branchCoord, add_sub_cancel_left]
  have hpos := timeOffset_pos habs
  have hlt := timeOffset_lt_one habs
  have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 (S.branchCoord B c, t),
      |(S.owner B).level y.1 - 2 * (B.1.2 : ℝ)| < 1 ∧
      branchOffset B.2 c * ((S.owner B).level y.1 - 2 * (B.1.2 : ℝ)) > 0 ∧
      |levelTime ((S.owner B).level y.1)| < 3 / 4 ∧ levelTime ((S.owner B).level y.1) < 1 / 2 ∧
      |y.1| < 1 := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ ?_)))
    · refine ((hlev.sub continuous_const).abs).continuousAt.eventually_lt continuousAt_const ?_
      show |(S.owner B).level (S.branchCoord B c) - 2 * (B.1.2 : ℝ)| < 1
      rw [h0]
      cases B.2 <;> simp [branchOffset, abs_of_pos hpos, hlt]
    · refine (continuous_const.mul (hlev.sub continuous_const)).continuousAt.eventually
        (eventually_gt_nhds ?_)
      show 0 < branchOffset B.2 c * ((S.owner B).level (S.branchCoord B c) - 2 * (B.1.2 : ℝ))
      rw [h0]
      cases B.2 <;> simp [branchOffset] <;> nlinarith
    · refine ((contDiff_levelTime.continuous.comp hlev).abs).continuousAt.eventually_lt
        continuousAt_const ?_
      simp only [comp_apply, S.levelTime_branchCoord B habs]
      exact abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · refine (contDiff_levelTime.continuous.comp hlev).continuousAt.eventually_lt
        continuousAt_const ?_
      simp only [comp_apply, S.levelTime_branchCoord B habs]
      linarith [hc.2]
    · exact (continuous_fst.abs).continuousAt.eventually_lt continuousAt_const
        (S.abs_branchCoord_lt_one B c)
  filter_upwards [h1] with y ⟨ha, hsgn, hc', hc'', hy⟩
  set z := y.1
  set c' := levelTime ((S.owner B).level z)
  have hcos : cos (π * ((S.owner B).level z - 2 * (B.1.2 : ℝ))) = c' := by
    rw [show π * ((S.owner B).level z - 2 * (B.1.2 : ℝ)) =
      π * (S.owner B).level z - (B.1.2 : ℕ) * (2 * π) by ring, cos_sub_nat_mul_two_pi]
    rfl
  have hoff : branchOffset B.2 c' = (S.owner B).level z - 2 * (B.1.2 : ℝ) := by
    have e : timeOffset c' = |(S.owner B).level z - 2 * (B.1.2 : ℝ)| := by
      rw [← hcos]; exact timeOffset_cos ha.le (hcos ▸ hc'.le)
    unfold branchOffset at hsgn ⊢
    cases h : B.2
    · rw [h] at hsgn
      simp at hsgn ⊢
      rw [e, abs_of_neg (by nlinarith), neg_neg]
    · rw [h] at hsgn
      simp at hsgn ⊢
      rw [e, abs_of_pos (by nlinarith)]
  have hz : S.branchCoord B c' = z := by
    have h := S.level_branchCoord B c'
    rw [hoff, add_sub_cancel] at h
    simp only [MovieChain.level, add_left_inj] at h
    exact mul_left_cancel₀ (by positivity) h
  have hp := S.point_branchPoint B hc'.le hc''.le y.2
  have hnear : |(S.owner B).level ((S.branchPoint B c' y.2 : EuclideanSpace ℝ (Fin 3)) 2) -
      2 * (B.1.2 : ℝ)| < 1 := S.abs_level_branchPoint B hc'.le y.2
  rw [(S.owner B).point_eq_stripMap (x := (S.branchPoint B c' y.2, 0)) hnear] at hp
  show flatten ((S.owner B).stripMap B.1.2 (sphereAngle z y.2, 0)) = _
  refine congrArg flatten (Eq.trans ?_ hp)
  rw [show sphereAngle z y.2 = (S.branchPoint B c' y.2 : EuclideanSpace ℝ (Fin 3)) by
    simp [branchPoint, hz]]

/-- The two velocities of a core strip at a branch point. -/
theorem fderiv_branchStrip (B : S.Branch) {c : ℝ} (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (t : ℝ) :
    fderiv ℝ (S.branchStrip B 0) (S.branchCoord B c, t) (0, 1) =
        flatten (deriv (S.movie B c) t, 0) ∧
      fderiv ℝ (S.branchStrip B 0) (S.branchCoord B c, t) (1, 0) =
        flatten (((((S.owner B).pieces + 1 / 4) *
            levelSpeed ((S.owner B).level (S.branchCoord B c))) •
              deriv (fun u => S.movie B u t) c),
          ((S.owner B).pieces + 1 / 4) * levelSpeed ((S.owner B).level (S.branchCoord B c)) *
            (S.owner B).slope) := by
  have habs : |c| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hM := S.contDiff_movie B
  have hd := ((S.owner B).contDiffAt_stripAngle B.1.2 0
    (y := (S.branchCoord B c, t)) (S.abs_branchCoord_lt_one B c)).comp
    (f := fun y : ℝ × ℝ => ((0 : EuclideanSpace ℝ (Fin 2)), y)) (S.branchCoord B c, t)
    (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt (by simp) |>.hasFDerivAt
  have heq := S.branchStrip_eventuallyEq B hc t
  constructor
  · have h1 := hd.comp_hasDerivAt (f := fun u : ℝ => (S.branchCoord B c, u)) t
      ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))
    refine (h1.unique (HasDerivAt.congr_of_eventuallyEq ?_
      ((continuous_const.prodMk continuous_id).tendsto' t (S.branchCoord B c, t) rfl
        |>.eventually heq)))
    simp only [S.levelTime_branchCoord B habs]
    exact flatten.hasFDerivAt.comp_hasDerivAt t ((((hM.differentiable (by simp) (c, t))).hasFDerivAt
      |>.comp_hasDerivAt (f := fun u : ℝ => (c, u)) t
        ((hasDerivAt_const t c).prodMk (hasDerivAt_id t))).differentiableAt.hasDerivAt.prodMk
          (hasDerivAt_const t _))
  · have h1 := hd.comp_hasDerivAt (f := fun u : ℝ => (u, t)) (S.branchCoord B c)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ t))
    refine (h1.unique (HasDerivAt.congr_of_eventuallyEq ?_
      ((continuous_id.prodMk continuous_const).tendsto' (S.branchCoord B c)
        (S.branchCoord B c, t) rfl |>.eventually heq)))
    have htime : HasDerivAt (fun u => levelTime ((S.owner B).level u))
        (((S.owner B).pieces + 1 / 4) * levelSpeed ((S.owner B).level (S.branchCoord B c)))
        (S.branchCoord B c) := by
      have := (hasDerivAt_levelTime ((S.owner B).level (S.branchCoord B c))).comp
        (S.branchCoord B c) (((hasDerivAt_id (S.branchCoord B c)).const_mul
          ((S.owner B).pieces + 1 / 4 : ℝ)).add_const ((S.owner B).pieces - 1 : ℝ))
      exact this.congr_deriv (by ring)
    have hmove : HasDerivAt (fun u => S.movie B u t) (deriv (fun u => S.movie B u t) c)
        (levelTime ((S.owner B).level (S.branchCoord B c))) := by
      rw [S.levelTime_branchCoord B habs]
      exact (((hM.differentiable (by simp) (c, t))).hasFDerivAt.comp_hasDerivAt
        (f := fun u : ℝ => (u, t)) c
          ((hasDerivAt_id c).prodMk (hasDerivAt_const c t))).differentiableAt.hasDerivAt
    have hsc : HasDerivAt (fun u => S.movie B (levelTime ((S.owner B).level u)) t)
        ((((S.owner B).pieces + 1 / 4) *
          levelSpeed ((S.owner B).level (S.branchCoord B c))) •
            deriv (fun u => S.movie B u t) c) (S.branchCoord B c) :=
      HasDerivAt.scomp (g₁ := fun u => S.movie B u t)
        (h := fun u => levelTime ((S.owner B).level u)) (S.branchCoord B c) hmove htime
    exact flatten.hasFDerivAt.comp_hasDerivAt (f := fun u => (S.movie B
        (levelTime ((S.owner B).level u)) t,
          (S.owner B).base + (S.owner B).slope * levelTime ((S.owner B).level u)))
      (S.branchCoord B c) (hsc.prodMk
        (((htime.const_mul (S.owner B).slope).const_add (S.owner B).base).congr_deriv
          (mul_comm _ _)))

/-- The separation is smooth near the coordinates of branch points. -/
theorem contDiffAt_separation4 (B B' : S.Branch) (v : EuclideanSpace ℝ (Fin 2))
    {y : (ℝ × ℝ) × (ℝ × ℝ)} (hy : |y.1.1| < 1) (hy' : |y.2.1| < 1) :
    ContDiffAt ℝ ∞ (uncurry (S.separation4 B B')) (v, y) :=
  (ContDiffAt.comp (g := uncurry (S.branchStrip B))
    (f := fun w : EuclideanSpace ℝ (Fin 2) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      ((0 : EuclideanSpace ℝ (Fin 2)), w.2.1)) (v, y)
    ((S.owner B).contDiffAt_stripAngle B.1.2 0 hy)
    (contDiffAt_const.prodMk (contDiffAt_fst.comp (v, y) contDiffAt_snd))).sub
  (ContDiffAt.comp (g := uncurry (S.branchStrip B'))
    (f := fun w : EuclideanSpace ℝ (Fin 2) × ((ℝ × ℝ) × (ℝ × ℝ)) => (w.1, w.2.2)) (v, y)
    ((S.owner B').contDiffAt_stripAngle B'.1.2 v hy')
    (contDiffAt_fst.prodMk (contDiffAt_snd.comp (v, y) contDiffAt_snd)))

/-- The partial derivatives of the separation. -/
theorem fderiv_separation4 (B B' : S.Branch) (v : EuclideanSpace ℝ (Fin 2))
    {y : (ℝ × ℝ) × (ℝ × ℝ)} (hy : |y.1.1| < 1) (hy' : |y.2.1| < 1) (a b : ℝ × ℝ) :
    fderiv ℝ (S.separation4 B B' v) y (a, b) =
      fderiv ℝ (S.branchStrip B 0) y.1 a - fderiv ℝ (S.branchStrip B' v) y.2 b := by
  have h1 : DifferentiableAt ℝ (S.branchStrip B 0) y.1 :=
    (((S.owner B).contDiffAt_stripAngle B.1.2 0 hy).comp
      (f := fun w : ℝ × ℝ => ((0 : EuclideanSpace ℝ (Fin 2)), w)) y.1
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (S.branchStrip B' v) y.2 :=
    (((S.owner B').contDiffAt_stripAngle B'.1.2 v hy').comp
      (f := fun w : ℝ × ℝ => (v, w)) y.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have h := (h1.hasFDerivAt.comp (f := fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.1) y hasFDerivAt_fst).sub
    (h2.hasFDerivAt.comp (f := fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2) y hasFDerivAt_snd)
  rw [show S.separation4 B B' v = _ from rfl]
  erw [h.fderiv]
  rfl

/-- **The sign of the Jacobian at a crossing.** -/
theorem sign_jacobian_crossing {B B' : S.Branch} {x : ℝ × ℝ × ℝ}
    (hx : x.1 ∈ Icc (-1 / 2 : ℝ) 0) (h : crossingDet (S.movie B) (S.movie B') x ≠ 0) :
    jacobian (S.separation4 B B' 0) (S.crossingCoord B B' x) ≠ 0 ∧
    ((SignType.sign (jacobian (S.separation4 B B' 0) (S.crossingCoord B B' x)) : SignType) : ℤ) =
      -(S.branchSign B * S.branchSign B' * crossingSign (S.movie B) (S.movie B') x) := by
  have habs : |x.1| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ht, hz⟩ := S.fderiv_branchStrip B hx x.2.1
  obtain ⟨ht', hz'⟩ := S.fderiv_branchStrip B' hx x.2.2
  have hneg : ∀ a b c d : EuclideanSpace ℝ (Fin 4),
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![a, b, -c, -d] =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![a, b, c, d] := fun a b c d => by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Matrix.det_succ_row_zero,
      Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [Module.Basis.toMatrix_apply, Matrix.det_fin_three, Fin.succAbove]
    ring
  have e : jacobian (S.separation4 B B' 0) (S.crossingCoord B B' x) =
      -(((S.owner B).pieces + 1 / 4) * levelSpeed ((S.owner B).level (S.branchCoord B x.1)) *
        (((S.owner B').pieces + 1 / 4) *
          levelSpeed ((S.owner B').level (S.branchCoord B' x.1))) * (S.owner B).slope) *
        crossingDet (S.movie B) (S.movie B') x := by
    simp only [jacobian, crossingCoord,
      S.fderiv_separation4 B B' 0 (y := ((S.branchCoord B x.1, x.2.1), (S.branchCoord B' x.1,
        x.2.2))) (S.abs_branchCoord_lt_one B x.1) (S.abs_branchCoord_lt_one B' x.1),
      map_zero, zero_sub, sub_zero, ht, hz, ht', hz', hneg, crossingDet]
    rw [show (S.owner B').slope = (S.owner B).slope from S.slope_eq B'.1.1 B.1.1]
    exact det_flatten _ _ _ _ _ _ _
  have hk : ∀ C : S.Branch, ∃ r : ℝ, 0 < r ∧
      levelSpeed ((S.owner C).level (S.branchCoord C x.1)) = -(S.branchSign C : ℝ) * r := by
    intro C
    refine ⟨sin (π * timeOffset x.1) * π, mul_pos (sin_pos_of_pos_of_lt_pi
      (mul_pos pi_pos (timeOffset_pos habs)) (by nlinarith [timeOffset_lt_one habs, pi_pos]))
        pi_pos, ?_⟩
    rw [levelSpeed, S.level_branchCoord, show π * (2 * (C.1.2 : ℝ) + branchOffset C.2 x.1) =
      π * branchOffset C.2 x.1 + (C.1.2 : ℕ) * (2 * π) by ring, sin_add_nat_mul_two_pi]
    cases hC : C.2 <;> simp [branchOffset, branchSign, hC]
  obtain ⟨r, hr, er⟩ := hk B
  obtain ⟨r', hr', er'⟩ := hk B'
  rw [er, er'] at e
  have hpos : 0 < ((S.owner B).pieces + 1 / 4 : ℝ) * r * (((S.owner B').pieces + 1 / 4) * r') *
      (S.owner B).slope := by
    have := (S.owner B).slope_pos
    positivity
  set K := ((S.owner B).pieces + 1 / 4 : ℝ) * r * (((S.owner B').pieces + 1 / 4) * r') *
    (S.owner B).slope
  have e2 : jacobian (S.separation4 B B' 0) (S.crossingCoord B B' x) =
      K * (-((S.branchSign B * S.branchSign B' : ℤ) : ℝ) *
        crossingDet (S.movie B) (S.movie B') x) := by
    rw [e]; push_cast; ring
  have hb : ∀ C : S.Branch, S.branchSign C = 1 ∨ S.branchSign C = -1 := fun C => by
    unfold branchSign; split_ifs <;> simp
  rw [e2]
  rcases hb B with h1 | h1 <;> rcases hb B' with h2 | h2 <;>
    rcases lt_or_gt_of_ne h with h3 | h3 <;>
    simp [h1, h2, crossingSign, h3, not_lt.2 h3.le, hpos, hpos.ne', h, mul_neg_iff]

end ChainSystem

end Knot.AlexanderOne.Chain
