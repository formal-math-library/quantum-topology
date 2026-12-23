/-
The tangle of two strands through the ball at the three banded points.
-/
import Canon.Lemmas.CGP.UnitBall.Witness
import Canon.Lemmas.FurtherTheory.PointStateSpace.BallPoints
import Canon.Lemmas.FurtherTheory.PointStateSpace.StrandBand
import Canon.Lemmas.WRT.PointStateSpace.Cables

/-!
# Two strands through the ball

The lower halves `π/2 ≤ u ≤ 3π/2` of the two bands of `FurtherTheory.StrandBand`, read in a model
of the ball by stereographic projection, are two rectangles from the cable of the banded point of
colour two to the two banded points of colour one.  When the turning is trivial near the sphere
they are a tangle at the three banded points, a product near the boundary.

## Main results

* `FurtherTheory.BallTangle.isTangle_strands`: the strands are such a tangle.
* `FurtherTheory.BallTangle.of_outCollar_mem_strands`: near the sphere they lie over the arcs.
-/

open scoped Manifold ContDiff Topology
open BordismB Set WRT

noncomputable section

namespace FurtherTheory.BallTangle

open StrandBand BallPoints

/-- The square of the distance from the origin. -/
def sqNorm (p : ℝ × ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

/-- The stereographic image in space of a vector in four-space. -/
def project (v : EuclideanSpace ℝ (Fin 4)) : ℝ × ℝ × ℝ :=
  (-v 0 / (1 - v 3), -v 1 / (1 - v 3), -v 2 / (1 - v 3))

/-- The image in space of the surface of the bands. -/
def ballPoint (f θ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ := project (point f θ q)

/-- A turning which is trivial at the depths at most `1/256` under the sphere. -/
structure IsTurn (θ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  cos_periodic : Function.Periodic (fun u => Real.cos (θ u)) (2 * Real.pi)
  sin_periodic : Function.Periodic (fun u => Real.sin (θ u)) (2 * Real.pi)
  trivial_near : ∀ u ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
    1 - 1 / 256 ≤ |Real.sin u| / (1 - Real.cos u) → Real.cos (θ u) = 1 ∧ Real.sin (θ u) = 0

/-- The lower halves of the two windows of parameters. -/
def halves : Set (ℝ × ℝ) :=
  Icc (Real.pi / 2) (3 * Real.pi / 2) ×ˢ {T | 1 / 4 ≤ |T| ∧ |T| ≤ 3 / 4}

variable (B : CGP.UnitBall.Model)

/-- The two strands in the ball. -/
def strands (f θ : ℝ → ℝ) : Set B.W.carrier := (fun q => B.σ (ballPoint f θ q)) '' halves

variable {f θ : ℝ → ℝ}

/-- The squares of the coordinates of a point of the 3-sphere sum to one. -/
theorem sum_sq_of_mem_sphere {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hv
  simpa [Real.norm_eq_abs, sq_abs] using hv

/-- The distance from the origin of a stereographic image. -/
theorem sqNorm_project {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : v 3 ≠ 1) :
    sqNorm (project v) = (1 + v 3) / (1 - v 3) := by
  have hne : 1 - v 3 ≠ 0 := sub_ne_zero.2 h.symm
  unfold sqNorm project
  field_simp
  linear_combination sum_sq_of_mem_sphere hv

/-- The stereographic image lifts back to the vector. -/
theorem ballVal_ballLift_project {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : v 3 ≠ 1) :
    CGP.UnitBall.ballVal (CGP.UnitBall.ballLift (project v)) = v := by
  have hne : 1 - v 3 ≠ 0 := sub_ne_zero.2 h.symm
  have hs : sqNorm (project v) + 1 = 2 / (1 - v 3) := by
    rw [sqNorm_project hv h]; field_simp; ring
  have hs' : sqNorm (project v) - 1 = 2 * v 3 / (1 - v 3) := by
    rw [sqNorm_project hv h]; field_simp; ring
  rw [sqNorm] at hs hs'
  rw [CGP.UnitBall.ballVal_ballLift_eq, hs, hs']
  ext i
  fin_cases i <;> simp [project] <;> field_simp

/-- The last coordinate of the surface. -/
theorem point_three (u T : ℝ) : point f θ (u, T) 3 = (len f u T)⁻¹ * Real.cos u := by
  simp [point, vec]

/-- The surface misses the pole of the projection where `sin T` is not zero. -/
theorem point_three_ne_one (hf : IsAbsProfile f) {u T : ℝ} (hT : Real.sin T ≠ 0) :
    point f θ (u, T) 3 ≠ 1 := by
  intro h
  have hl := len_pos hf u T
  rw [point_three, inv_mul_eq_iff_eq_mul₀ hl.ne', mul_one] at h
  have h2 := len_sq hf u T
  rw [← h, normSq] at h2
  have : 0 < across f u T ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hT (hf.pos _).ne')
  nlinarith [sq_nonneg (height u T)]

/-- The lower halves lie in the lower half-space. -/
theorem point_three_nonpos (hf : IsAbsProfile f) {u : ℝ}
    (hu : u ∈ Icc (Real.pi / 2) (3 * Real.pi / 2)) (T : ℝ) : point f θ (u, T) 3 ≤ 0 := by
  rw [point_three]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (len_pos hf u T).le)
    (Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2]))

/-- The windows avoid the zeros of the sine. -/
theorem sin_ne_zero_of_window {T : ℝ} (hT : 1 / 4 ≤ |T| ∧ |T| ≤ 3 / 4) : Real.sin T ≠ 0 := by
  have hp := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 hT.2
  intro h
  have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
  rw [h0, abs_zero] at hT
  linarith [hT.1]

/-- The strands lie in the closed ball. -/
theorem sqNorm_ballPoint (hf : IsAbsProfile f) {q : ℝ × ℝ} (hq : q ∈ halves) :
    sqNorm (ballPoint f θ q) = (1 + point f θ q 3) / (1 - point f θ q 3) ∧
      sqNorm (ballPoint f θ q) ≤ 1 := by
  have h3 := point_three_nonpos (θ := θ) hf hq.1 q.2
  have e := sqNorm_project (point_mem_sphere (θ := θ) hf q)
    (by linarith : point f θ (q.1, q.2) 3 ≠ 1)
  refine ⟨e, e.le.trans ?_⟩
  change point f θ q 3 ≤ 0 at h3
  rw [div_le_one (by linarith)]
  linarith

/-- On the strands `ι` undoes `σ`. -/
theorem ι_σ_ballPoint (hf : IsAbsProfile f) {q : ℝ × ℝ} (hq : q ∈ halves) :
    B.ι (B.σ (ballPoint f θ q)) = ballPoint f θ q :=
  B.ι_σ (sqNorm_ballPoint hf hq).2

/-- The strands are embedded. -/
theorem injOn_strand (hf : IsAbsProfile f) (hθ : IsTurn θ) :
    InjOn (fun q => B.σ (ballPoint f θ q)) halves := by
  intro q hq q' hq' h
  have h1 := congrArg B.ι h
  simp only [ι_σ_ballPoint B hf hq, ι_σ_ballPoint B hf hq'] at h1
  have h2 := congrArg (fun p => CGP.UnitBall.ballVal (CGP.UnitBall.ballLift p)) h1
  simp only [ballPoint, ballVal_ballLift_project (point_mem_sphere hf _)
    (point_three_ne_one hf (sin_ne_zero_of_window hq.2)),
    ballVal_ballLift_project (point_mem_sphere hf _)
    (point_three_ne_one hf (sin_ne_zero_of_window hq'.2))] at h2
  have hp := Real.pi_gt_three
  have hmem : ∀ {T : ℝ}, 1 / 4 ≤ |T| ∧ |T| ≤ 3 / 4 →
      T ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ T ≠ 0 := fun {T} hT => by
    obtain ⟨a, b⟩ := abs_le.1 hT.2
    refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
    rw [h, abs_zero] at hT
    linarith [hT.1]
  obtain ⟨hT, k, hk⟩ := eq_of_point_eq hf hθ.cos_periodic hθ.sin_periodic (hmem hq.2).1
    (hmem hq'.2).1 (hmem hq.2).2 (hmem hq'.2).2 h2
  have hk0 : k = 0 := by
    have a : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hq.1.1, hq'.1.2]
    have b : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith [hq.1.2, hq'.1.1]
    have a' : (k : ℤ) < 1 := by exact_mod_cast lt_of_mul_lt_mul_right a (by positivity)
    have b' : (-1 : ℤ) < k := by exact_mod_cast lt_of_mul_lt_mul_right b (by positivity)
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact Prod.ext (by linarith) hT

/-- Where the turning is trivial and `|sin u| ≥ 1/2` the strands run along the radii. -/
theorem ballPoint_radial (hf : IsAbsProfile f) {u T : ℝ} (e : Fin 2)
    (hu : 1 / 2 ≤ -(SpherePoints.poleSign e) * Real.sin u)
    (h1 : Real.cos (θ u) = 1) (h2 : Real.sin (θ u) = 0) :
    ballPoint f θ (u, T) =
      (-(SpherePoints.poleSign e) * Real.sin u / (1 - Real.cos u) *
          (SpherePoints.curve e (-T)) 0,
        -(SpherePoints.poleSign e) * Real.sin u / (1 - Real.cos u) *
          (SpherePoints.curve e (-T)) 1,
        -(SpherePoints.poleSign e) * Real.sin u / (1 - Real.cos u) *
          (SpherePoints.curve e (-T)) 2) := by
  have habs : |Real.sin u| = -(SpherePoints.poleSign e) * Real.sin u := by
    have h : |(-(SpherePoints.poleSign e) * Real.sin u)| = |Real.sin u| := by
      rw [abs_mul, abs_neg]
      fin_cases e <;> simp [SpherePoints.poleSign]
    rw [← h, abs_of_pos (by linarith)]
  have hl : len f u T = 1 := by
    rw [len, normSq_radial hf (habs ▸ hu), Real.sqrt_one]
  have hs := SpherePoints.poleSign_sq e
  simp only [ballPoint, project, point, vec, across, height, SpherePoints.curve, hl, h1, h2,
    hf.eq_abs _ (habs ▸ hu), habs, inv_one, one_smul, Matrix.cons_val, Real.sin_neg,
    Real.cos_neg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · ring
  · linear_combination (Real.cos T * Real.sin u / (1 - Real.cos u)) * hs

/-- Close to the sphere `|sin u|` is at least `1/2` and the distance from the origin is
`|sin u| / (1 - cos u)`. -/
theorem near_sphere (hf : IsAbsProfile f) {q : ℝ × ℝ} (hq : q ∈ halves) {r : ℝ}
    (hr : 15 / 16 ≤ r) (h : sqNorm (ballPoint f θ q) = r ^ 2) :
    1 / 2 ≤ |Real.sin q.1| ∧ |Real.sin q.1| / (1 - Real.cos q.1) = r := by
  obtain ⟨u, T⟩ := q
  rw [(sqNorm_ballPoint hf hq).1] at h
  have h3 := point_three_nonpos (θ := θ) hf hq.1 T
  have hC : Real.cos u ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hq.1.1
    (by linarith [hq.1.2])
  have hSC := Real.sin_sq_add_cos_sq u
  have hhalf : 1 / 2 ≤ |Real.sin u| := by
    by_contra hlt
    rw [not_le] at hlt
    have hS : Real.sin u ^ 2 < 1 / 4 := by nlinarith [sq_abs (Real.sin u), abs_nonneg (Real.sin u)]
    have hfS : f (Real.sin u) ≤ 1 / 2 := by
      refine (hf.mono (Real.sin u) (1 / 2) (by linarith)).trans ?_
      rw [hf.eq_abs (1 / 2) (le_abs_self _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have ha : across f u T ^ 2 ≤ 1 / 4 := by
      have h4 : f (Real.sin u) ^ 2 ≤ 1 / 4 := by nlinarith [hf.pos (Real.sin u)]
      rw [across, mul_pow]
      nlinarith [Real.sin_sq_le_one T, sq_nonneg (Real.sin T)]
    have hb : height u T ^ 2 ≤ 1 / 4 := by
      rw [height, mul_pow]
      nlinarith [Real.cos_sq_le_one T, sq_nonneg (Real.cos T), sq_nonneg (Real.sin u)]
    have hlen : len f u T ^ 2 ≤ 3 / 2 := by
      rw [len_sq hf, normSq]
      nlinarith [sq_nonneg (Real.sin u)]
    have hl := len_pos hf u T
    have hv : point f θ (u, T) 3 * len f u T = Real.cos u := by
      rw [point_three, mul_comm, mul_inv_cancel_left₀ hl.ne']
    rw [div_eq_iff (by linarith)] at h
    have hv' : -(1 / 7) ≤ point f θ (u, T) 3 := by nlinarith
    have : point f θ (u, T) 3 ^ 2 ≤ 1 / 49 := by nlinarith
    have h9 : Real.cos u ^ 2 ≤ 1 / 49 * (3 / 2) := by
      rw [← hv, mul_pow]
      exact mul_le_mul this hlen (sq_nonneg _) (by norm_num)
    linarith
  refine ⟨hhalf, ?_⟩
  have hl : len f u T = 1 := by rw [len, normSq_radial hf hhalf, Real.sqrt_one]
  rw [point_three, hl, inv_one, one_mul] at h
  have h0 : 0 < 1 - Real.cos u := by linarith
  refine (sq_eq_sq₀ (div_nonneg (abs_nonneg _) h0.le) (by linarith)).1 ?_
  rw [← h, div_pow, sq_abs]
  field_simp
  linear_combination hSC

/-- The arcs are reached from every depth. -/
theorem exists_ballPoint_eq (hf : IsAbsProfile f) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 16)
    (hθ : ∀ u ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      1 - h ≤ |Real.sin u| / (1 - Real.cos u) → Real.cos (θ u) = 1 ∧ Real.sin (θ u) = 0)
    (e : Fin 2) (T : ℝ) :
    ∃ u ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), ballPoint f θ (u, T) =
      ((1 - h) * (SpherePoints.curve e (-T)) 0, (1 - h) * (SpherePoints.curve e (-T)) 1,
        (1 - h) * (SpherePoints.curve e (-T)) 2) := by
  set r := 1 - h with hr
  set c := (r ^ 2 - 1) / (r ^ 2 + 1) with hc
  have hd : 0 < r ^ 2 + 1 := by positivity
  have hc0 : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd.le
  have hc1 : -1 ≤ c := by rw [hc, le_div_iff₀ hd]; nlinarith
  have hS : Real.sqrt (1 - c ^ 2) = 2 * r / (r ^ 2 + 1) := by
    rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) (div_nonneg (by linarith) hd.le), hc]
    field_simp
    ring
  have hp := Real.pi_gt_three
  have ha := Real.arccos_le_pi c
  have ha' : Real.pi / 2 ≤ Real.arccos c := by
    rw [Real.arccos]; linarith [Real.arcsin_nonpos.2 hc0]
  obtain ⟨u, hu, hcos, hsin⟩ : ∃ u ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      Real.cos u = c ∧ -(SpherePoints.poleSign e) * Real.sin u = 2 * r / (r ^ 2 + 1) := by
    fin_cases e
    · refine ⟨2 * Real.pi - Real.arccos c, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [Real.cos_two_pi_sub, Real.cos_arccos hc1 (by linarith)]
      · rw [Real.sin_two_pi_sub, Real.sin_arccos, hS]
        simp [SpherePoints.poleSign]
    · refine ⟨Real.arccos c, ⟨ha', by linarith⟩, Real.cos_arccos hc1 (by linarith), ?_⟩
      rw [Real.sin_arccos, hS]
      simp [SpherePoints.poleSign]
  have hρ : -(SpherePoints.poleSign e) * Real.sin u / (1 - Real.cos u) = r := by
    rw [hsin, hcos, hc]
    field_simp
    ring
  have hhalf : 1 / 2 ≤ -(SpherePoints.poleSign e) * Real.sin u := by
    rw [hsin, le_div_iff₀ hd]; nlinarith
  have habs : |Real.sin u| = -(SpherePoints.poleSign e) * Real.sin u := by
    have : |(-(SpherePoints.poleSign e) * Real.sin u)| = |Real.sin u| := by
      rw [abs_mul, abs_neg]; fin_cases e <;> simp [SpherePoints.poleSign]
    rw [← this, abs_of_pos (by linarith)]
  obtain ⟨t1, t2⟩ := hθ u hu (by rw [habs, hρ])
  exact ⟨u, hu, by rw [ballPoint_radial hf e hhalf t1 t2, hρ]⟩

/-- The sphere coordinates of a point squared sum to one. -/
theorem sum_sq_coe (y : (ClosedOrientedManifold.sphere 2).carrier) :
    y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 y.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Near the sphere the strands lie over the arcs. -/
theorem of_outCollar_mem_strands (hf : IsAbsProfile f) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 32)
    (hθ : ∀ u ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      1 - h ≤ |Real.sin u| / (1 - Real.cos u) → Real.cos (θ u) = 1 ∧ Real.sin (θ u) = 0)
    {y : (ClosedOrientedManifold.sphere 2).carrier}
    (hy : B.W.outCollar (Manifold.halfLineMk h, y) ∈ strands B f θ) :
    ∃ (e : Fin 2) (T : ℝ), 1 / 4 ≤ |T| ∧ |T| ≤ 3 / 4 ∧ y = SpherePoints.arc e (-T) := by
  obtain ⟨⟨u, T⟩, hq, he⟩ := hy
  have hc : (Manifold.halfLineMk h).1 0 = h := Manifold.halfLineCoord_mk_of_nonneg h0
  have h2 := congrArg B.ι he
  simp only [ι_σ_ballPoint B hf hq,
    B.ι_outCollar _ (by rw [hc]; linarith : (Manifold.halfLineMk h).1 0 < 1 / 8), hc] at h2
  obtain ⟨hhalf, hρ⟩ := near_sphere (r := 1 - h) hf hq (by linarith) (by
    rw [h2, sqNorm]; linear_combination (1 - h) ^ 2 * sum_sq_coe y)
  obtain ⟨t1, t2⟩ := hθ u hq.1 hρ.ge
  obtain ⟨e, hsgn⟩ : ∃ e : Fin 2, -(SpherePoints.poleSign e) * Real.sin u = |Real.sin u| := by
    rcases le_or_gt 0 (Real.sin u) with hs | hs
    · exact ⟨1, by rw [abs_of_nonneg hs]; simp [SpherePoints.poleSign]⟩
    · exact ⟨0, by rw [abs_of_neg hs]; simp [SpherePoints.poleSign]⟩
  refine ⟨e, T, hq.2.1, hq.2.2, Subtype.ext ?_⟩
  rw [ballPoint_radial hf e (hsgn.symm ▸ hhalf) t1 t2, hsgn, hρ] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨e0, e1, e2⟩ := h2
  have hne : (1 - h : ℝ) ≠ 0 := by linarith
  show y.1 = SpherePoints.curve e (-T)
  ext i
  fin_cases i
  · exact (mul_left_cancel₀ hne e0).symm
  · exact (mul_left_cancel₀ hne e1).symm
  · exact (mul_left_cancel₀ hne e2).symm

/-- Every depth of the arcs is on the strands. -/
theorem outCollar_arc_mem_strands (hf : IsAbsProfile f) (hθ : IsTurn θ) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1 / 256) (e : Fin 2) {T : ℝ} (hT : 1 / 4 ≤ |T| ∧ |T| ≤ 3 / 4) :
    B.W.outCollar (Manifold.halfLineMk h, SpherePoints.arc e (-T)) ∈ strands B f θ := by
  obtain ⟨u, hu, he⟩ := exists_ballPoint_eq hf h0 (by linarith)
    (fun u hu hr => hθ.trivial_near u hu (by linarith)) e T
  refine ⟨(u, T), ⟨hu, hT⟩, ?_⟩
  have hc : (Manifold.halfLineMk h).1 0 = h := Manifold.halfLineCoord_mk_of_nonneg h0
  have := B.ι_outCollar (Manifold.halfLineMk h) (by rw [hc]; linarith) (SpherePoints.arc e (-T))
  rw [hc] at this
  show B.σ (ballPoint f θ (u, T)) = _
  rw [he, ← B.σ_ι (B.W.outCollar _)]
  exact congrArg B.σ this.symm

/-- The boundary of the ball is where `ι` has norm one. -/
theorem mem_boundary_iff (x : B.W.carrier) :
    x ∈ (𝓡∂ (2 + 1)).boundary B.W.carrier ↔ sqNorm (B.ι x) = 1 := by
  rw [B.W.boundary_eq]
  constructor
  · rintro (⟨⟨t, y⟩, -, -⟩ | ⟨⟨t, z⟩, ht, rfl⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
    · have ht' : t.1 0 = 0 := ht
      rw [B.ι_outCollar t (by rw [ht']; norm_num) z, ht', sqNorm]
      simpa using sum_sq_coe z
  · intro hx
    let y : (ClosedOrientedManifold.sphere 2).carrier :=
      ⟨!₂[(B.ι x).1, (B.ι x).2.1, (B.ι x).2.2], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
        simpa [sqNorm, Real.norm_eq_abs, sq_abs] using hx⟩
    refine Or.inr ⟨(Manifold.halfLineMk 0, y),
      Manifold.halfLineCoord_mk_of_nonneg le_rfl, B.isSpaceModel.2.1 ?_⟩
    show B.ι (B.W.outEnd y) = _
    rw [B.ι_outEnd]
    simp [y]

/-- The parameters of the strand `j`. -/
def place (j : Fin 2) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.pi / 2 + Real.pi * q.1, centre j - q.2 / 4)

/-- The rectangle of the strand `j`. -/
def rect (f θ : ℝ → ℝ) (j : Fin 2) (q : ℝ × ℝ) : B.W.carrier :=
  B.σ (ballPoint f θ (place j q))

/-- The parameters of a rectangle lie in the lower halves of the windows. -/
theorem place_mem {j : Fin 2} {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    place j q ∈ halves := by
  obtain ⟨-, -, h3, h4⟩ := window (i := j) (t := -q.2)
    (abs_le.2 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩)
  have e : centre j + -q.2 / 4 = centre j - q.2 / 4 := by ring
  rw [e] at h3 h4
  refine ⟨⟨?_, ?_⟩, h3, h4⟩ <;> simp only [place] <;> nlinarith [Real.pi_pos, hq.1.1, hq.1.2]

/-- The strands are the union of the two rectangles. -/
theorem strands_eq : strands B f θ = Skein.arcSet (rect B f θ) := by
  ext x
  constructor
  · rintro ⟨⟨u, T⟩, ⟨hu, hT1, hT2⟩, rfl⟩
    have hp := Real.pi_pos
    have hs0 : 0 ≤ (u - Real.pi / 2) / Real.pi := div_nonneg (by linarith [hu.1]) hp.le
    have hs1 : (u - Real.pi / 2) / Real.pi ≤ 1 := by
      rw [div_le_one hp]; linarith [hu.2]
    rcases le_or_gt 0 T with h | h
    · rw [abs_of_nonneg h] at hT1 hT2
      refine ⟨0, _, 4 * (1 / 2 - T), hs0, hs1, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      simp only [rect, place, centre, if_true]
      congr 3 <;> field_simp <;> ring
    · rw [abs_of_neg h] at hT1 hT2
      refine ⟨1, _, 4 * (-(1 / 2) - T), hs0, hs1, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      simp only [rect, place, centre, one_ne_zero, if_false]
      congr 3 <;> field_simp <;> ring
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨place j (s, t), place_mem (q := (s, t)) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩

/-- The parameters of a rectangle are affine. -/
theorem contDiff_place (j : Fin 2) : ContDiff ℝ ∞ (place j) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    (contDiff_const.sub (contDiff_snd.div_const _))

/-- The surface in space is smooth away from the pole. -/
theorem contDiffAt_ballPoint (hf : IsAbsProfile f) (hθ : ContDiff ℝ ∞ θ) {q : ℝ × ℝ}
    (hq : point f θ q 3 ≠ 1) : ContDiffAt ℝ ∞ (ballPoint f θ) q := by
  have hd : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x => point f θ x i) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q
      (contDiff_point hf hθ).contDiffAt
  have h0 : 1 - point f θ q 3 ≠ 0 := sub_ne_zero.2 hq.symm
  exact ((hd 0).neg.div (contDiffAt_const.sub (hd 3)) h0).prodMk
    (((hd 1).neg.div (contDiffAt_const.sub (hd 3)) h0).prodMk
      ((hd 2).neg.div (contDiffAt_const.sub (hd 3)) h0))

/-- The surface in space is an immersion on the windows. -/
theorem injective_fderiv_ballPoint (hf : IsAbsProfile f) (hθ : ContDiff ℝ ∞ θ) {q : ℝ × ℝ}
    (hq : q ∈ halves) : Function.Injective (fderiv ℝ (ballPoint f θ) q) := by
  have h3 : point f θ q 3 ≠ 1 := point_three_ne_one hf (sin_ne_zero_of_window hq.2)
  have hev : (CGP.UnitBall.ballVal ∘ CGP.UnitBall.ballLift) ∘ ballPoint f θ =ᶠ[𝓝 q]
      point f θ := by
    filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp
      (contDiff_point hf hθ).continuous).continuousAt.eventually_ne h3] with x hx
    exact ballVal_ballLift_project (point_mem_sphere hf x) hx
  have h := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q (CGP.UnitBall.differentiable_ballVal_ballLift _)
    ((contDiffAt_ballPoint hf hθ h3).differentiableAt (by simp))] at h
  have hp := Real.pi_gt_three
  have hi : Function.Injective (fderiv ℝ (point f θ) q) := injective_fderiv_point hf hθ
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.1 hq.2.2).1], by
      linarith [(abs_le.1 hq.2.2).2]⟩).ne'
  rw [← h] at hi
  exact Function.Injective.of_comp hi

/-- Near an end a rectangle is smooth, running along the collar. -/
theorem contMDiffOn_end (hf : IsAbsProfile f) (hθ : IsTurn θ) (j : Fin 2) (e : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rect B f θ j)
      ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
        {q | 1 / 2 < -(SpherePoints.poleSign e) * Real.sin (place j q).1 ∧
          1 - 1 / 256 < -(SpherePoints.poleSign e) * Real.sin (place j q).1 /
            (1 - Real.cos (place j q).1)}) := by
  set D := (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
    {q | 1 / 2 < -(SpherePoints.poleSign e) * Real.sin (place j q).1 ∧
      1 - 1 / 256 < -(SpherePoints.poleSign e) * Real.sin (place j q).1 /
        (1 - Real.cos (place j q).1)}
  set ρ : ℝ × ℝ → ℝ := fun q =>
    -(SpherePoints.poleSign e) * Real.sin (place j q).1 / (1 - Real.cos (place j q).1)
  have hC : ∀ q ∈ D, Real.cos (place j q).1 ≤ 0 := fun q hq =>
    Real.cos_nonpos_of_pi_div_two_le_of_le (place_mem hq.1).1.1
      (by linarith [(place_mem (j := j) hq.1).1.2])
  have hρ1 : ∀ q ∈ D, ρ q ≤ 1 := fun q hq => by
    have := hC q hq
    show _ / _ ≤ _
    rw [div_le_one (by linarith)]
    have := Real.abs_sin_le_one (place j q).1
    fin_cases e <;> simp [SpherePoints.poleSign] <;>
      linarith [abs_le.1 (Real.abs_sin_le_one (place j q).1)]
  have hρd : ContDiffOn ℝ ∞ ρ D := by
    intro q hq
    have h1 : ContDiff ℝ ∞ fun q => (place j q).1 := contDiff_fst.comp (contDiff_place j)
    exact ((contDiff_const.mul (Real.contDiff_sin.comp h1)).contDiffAt.div
      (contDiff_const.sub (Real.contDiff_cos.comp h1)).contDiffAt
      (show 1 - Real.cos (place j q).1 ≠ 0 by linarith [hC q hq])).contDiffWithinAt
  have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞ (fun q => Manifold.halfLineMk (1 - ρ q)) D :=
    Manifold.contMDiffOn_iff_halfLineCoord_comp.2
      ((contMDiffOn_iff_contDiffOn.2 (contDiffOn_const.sub hρd)).congr fun q hq =>
        Manifold.halfLineCoord_mk_of_nonneg (sub_nonneg.2 (hρ1 q hq)))
  have ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      (fun q => SpherePoints.sphereArc e (-(place j q).2)) D :=
    ((SpherePoints.contMDiff_sphereArc e).comp
      (contDiff_snd.comp (contDiff_place j)).neg.contMDiff).contMDiffOn
  refine (B.W.isLocalDiffeomorph_outCollar.contMDiff.comp_contMDiffOn (hh.prodMk ha)).congr
    fun q hq => ?_
  obtain ⟨hin, hs, hr⟩ := hq
  have hm := place_mem (j := j) hin
  have habs : |Real.sin (place j q).1| = -(SpherePoints.poleSign e) * Real.sin (place j q).1 := by
    have : |(-(SpherePoints.poleSign e) * Real.sin (place j q).1)| = |Real.sin (place j q).1| := by
      rw [abs_mul, abs_neg]; fin_cases e <;> simp [SpherePoints.poleSign]
    rw [← this, abs_of_pos (by linarith)]
  obtain ⟨t1, t2⟩ := hθ.trivial_near _ hm.1 (by rw [habs]; exact hr.le)
  have hc : (Manifold.halfLineMk (1 - ρ q)).1 0 = 1 - ρ q :=
    Manifold.halfLineCoord_mk_of_nonneg (sub_nonneg.2 (hρ1 q ⟨hin, hs, hr⟩))
  have hlt : (Manifold.halfLineMk (1 - ρ q)).1 0 < 1 / 8 := by rw [hc]; linarith
  have := B.ι_outCollar _ hlt (SpherePoints.sphereArc e (-(place j q).2))
  rw [hc, sub_sub_cancel] at this
  show B.σ _ = B.W.outCollar (Manifold.halfLineMk (1 - ρ q), SpherePoints.arc e (-(place j q).2))
  rw [← B.σ_ι (B.W.outCollar (_, SpherePoints.arc e (-(place j q).2)))]
  refine congrArg B.σ (Eq.trans ?_ this.symm)
  exact ballPoint_radial hf e hs.le t1 t2

/-- The rectangles are smooth. -/
theorem contMDiffOn_rect (hf : IsAbsProfile f) (hθ : IsTurn θ) (j : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rect B f θ j)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  intro q hq
  have hend : ∀ e : Fin 2, -(SpherePoints.poleSign e) * Real.sin (place j q).1 = 1 →
      Real.cos (place j q).1 = 0 →
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rect B f θ j)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q := fun e hs hc => by
    refine (contMDiffOn_end B hf hθ j e q ⟨hq, ?_⟩).mono_of_mem_nhdsWithin
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_))
    · rw [mem_ofPred_eq, hs, hc]; norm_num
    · have h1 : ContinuousAt (fun q => (place j q).1) q :=
        (contDiff_fst.comp (contDiff_place j)).continuous.continuousAt
      have hA : ContinuousAt
          (fun q => -(SpherePoints.poleSign e) * Real.sin (place j q).1) q :=
        continuousAt_const.mul (Real.continuous_sin.continuousAt.comp h1)
      refine Filter.inter_mem (hA.eventually (lt_mem_nhds
        (show (1 / 2 : ℝ) < -(SpherePoints.poleSign e) * Real.sin (place j q).1 by
          rw [hs]; norm_num)))
        ((hA.div (continuousAt_const.sub (Real.continuous_cos.continuousAt.comp h1))
          (by simp [hc])).eventually (lt_mem_nhds
        (show (1 - 1 / 256 : ℝ) < -(SpherePoints.poleSign e) * Real.sin (place j q).1 /
          (1 - Real.cos (place j q).1) by rw [hs, hc]; norm_num)))
  rcases hq.1.1.eq_or_lt with h0 | h0
  · refine hend 1 ?_ ?_ <;> simp [place, ← h0, SpherePoints.poleSign]
  rcases hq.1.2.eq_or_lt with h1 | h1
  · have e : Real.pi / 2 + Real.pi * 1 = Real.pi / 2 + Real.pi := by ring
    refine hend 0 ?_ ?_ <;>
      simp [place, h1, SpherePoints.poleSign, Real.sin_add_pi, Real.cos_add_pi]
  have hm := place_mem (j := j) hq
  have hlt : sqNorm (ballPoint f θ (place j q)) < 1 := by
    have hC : Real.cos (place j q).1 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by simp only [place]; nlinarith [Real.pi_pos])
      (by simp only [place]; nlinarith [Real.pi_pos])
    have hv : point f θ (place j q) 3 < 0 := by
      rw [show place j q = ((place j q).1, (place j q).2) from rfl, point_three]
      exact mul_neg_of_pos_of_neg (inv_pos.2 (len_pos hf _ _)) hC
    rw [(sqNorm_ballPoint hf hm).1, div_lt_one (by linarith)]
    linarith
  exact ((B.contMDiffOn_σ.contMDiffAt (CGP.UnitBall.Model.isOpen_openBall.mem_nhds hlt)).comp q
    ((contDiffAt_ballPoint hf hθ.contDiff (point_three_ne_one hf (sin_ne_zero_of_window hm.2))).comp
      q (contDiff_place j).contDiffAt).contMDiffAt).contMDiffWithinAt

/-- The rectangles are immersed. -/
theorem injective_mfderivWithin_rect (hf : IsAbsProfile f) (hθ : IsTurn θ) (j : Fin 2)
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (rect B f θ j)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q) := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) q hq
  have hm := place_mem (j := j) hq
  have hP := (contDiffAt_ballPoint (q := place j q) hf hθ.contDiff
    (point_three_ne_one hf (sin_ne_zero_of_window hm.2))).differentiableAt
      (n := ∞) (by simp)
  have hpl := ((contDiff_place j).differentiable (by simp)) q
  have hc := mfderiv_comp_mfderivWithin q
    ((B.isSpaceModel.1 (rect B f θ j q)).mdifferentiableAt (by simp))
    ((contMDiffOn_rect B hf hθ j q hq).mdifferentiableWithinAt (by simp)) hu.uniqueMDiffWithinAt
  have hEq : EqOn (B.ι ∘ rect B f θ j) (ballPoint f θ ∘ place j)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun x hx => ι_σ_ballPoint B hf (place_mem hx)
  rw [mfderivWithin_congr hEq (hEq hq), mfderivWithin_eq_fderivWithin,
    fderivWithin_eq_fderiv hu (hP.comp q hpl), fderiv_comp q hP hpl] at hc
  have hplace : Function.Injective (fderiv ℝ (place j) q) := by
    let Λ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(1 / 4) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hΛ : HasFDerivAt (place j) Λ q := by
      refine ((Λ.hasFDerivAt (x := q)).const_add
        ((Real.pi / 2, centre j) : ℝ × ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => ?_)
      simp [Λ, place]
      ring
    rw [hΛ.fderiv]
    intro v w h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    change Real.pi * v.1 = Real.pi * w.1 at h1
    change (-(1 / 4) : ℝ) * v.2 = (-(1 / 4) : ℝ) * w.2 at h2
    exact Prod.ext (mul_left_cancel₀ Real.pi_ne_zero h1) (mul_left_cancel₀ (by norm_num) h2)
  intro v w h
  refine hplace (injective_fderiv_ballPoint hf hθ.contDiff hm ?_)
  exact (DFunLike.congr_fun hc v).trans ((congrArg _ h).trans (DFunLike.congr_fun hc w).symm)

variable {φ : ℝ → ℝ}

/-- The ends of the strands are the framed points. -/
theorem rect_ends (hf : IsAbsProfile f) (hθ : IsTurn θ) (hφ : IsHalfInterval φ) (j : Fin 2)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (∃ k : Fin 2, (k : ℕ) + j = 1 ∧ rect B f θ j (0, t) =
      B.W.outCollar (Manifold.halfLineMk 0, (points hφ).interval (0 : Fin 3)
        (Skein.cableStrand 2 k (-t)))) ∧
    ∃ i : Fin 3, (i : ℕ) + j = 2 ∧ rect B f θ j (1, t) =
      B.W.outCollar (Manifold.halfLineMk 0, (points hφ).interval i
        (Skein.cableStrand 1 0 t)) := by
  have hp := Real.pi_pos
  have key : ∀ (e : Fin 2) (u T : ℝ), u ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) →
      1 / 4 ≤ |T| ∧ |T| ≤ 3 / 4 → -(SpherePoints.poleSign e) * Real.sin u = 1 →
      Real.cos u = 0 →
      B.σ (ballPoint f θ (u, T)) =
        B.W.outCollar (Manifold.halfLineMk 0, SpherePoints.arc e (-T)) := by
    intro e u T hu hT hs hc
    have hS : |Real.sin u| = 1 := by
      have := Real.sin_sq_add_cos_sq u
      rw [hc] at this
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_one]
      linarith
    obtain ⟨t1, t2⟩ := hθ.trivial_near u hu (by rw [hS, hc]; norm_num)
    have h := B.ι_outEnd (SpherePoints.arc e (-T))
    rw [ballPoint_radial hf e (by rw [hs]; norm_num) t1 t2, hs, hc, sub_zero, div_one, one_mul,
      one_mul, one_mul]
    exact (congrArg B.σ h.symm).trans (B.σ_ι _)
  have hw : 1 / 4 ≤ |centre j - t / 4| ∧ |centre j - t / 4| ≤ 3 / 4 :=
    (place_mem (j := j) (q := (0, t)) ⟨⟨le_rfl, zero_le_one⟩, ht⟩).2
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨⟨if j = 0 then 1 else 0, by fin_cases j <;> simp, ?_⟩,
    ⟨if j = 0 then 2 else 1, by fin_cases j <;> simp, ?_⟩⟩
  · refine (congrArg (fun q => B.σ (ballPoint f θ q))
      (show place j (0, t) = (Real.pi / 2, centre j - t / 4) by simp [place])).trans
      ((key 1 _ _ ⟨le_rfl, by linarith⟩ hw (by simp [SpherePoints.poleSign])
        Real.cos_pi_div_two).trans (congrArg (fun y => B.W.outCollar (_, y)) ?_))
    refine (interval_cableStrand hφ (0 : Fin 3) _ ht').trans ?_ |>.symm
    fin_cases j <;> simp [direction, strandCentre, centre, BallPoints.pole] <;> ring_nf
  · refine (congrArg (fun q => B.σ (ballPoint f θ q))
      (show place j (1, t) = (Real.pi / 2 + Real.pi, centre j - t / 4) by simp [place])).trans
      ((key 0 _ _ ⟨by linarith, by linarith⟩ hw
        (by simp [SpherePoints.poleSign, Real.sin_add_pi])
        (by rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])).trans
        (congrArg (fun y => B.W.outCollar (_, y)) ?_))
    fin_cases j
    · refine (interval_cableStrand hφ (2 : Fin 3) ⟨0, Nat.one_pos⟩ ht).trans ?_ |>.symm
      simp [direction, strandCentre, centre, BallPoints.pole]
      ring_nf
    · refine (interval_cableStrand hφ (1 : Fin 3) ⟨0, Nat.one_pos⟩ ht).trans ?_ |>.symm
      simp [direction, strandCentre, centre, BallPoints.pole]
      ring_nf

/-- A cable of one strand has one strand. -/
theorem cableStrand_one_eq {c : ℕ} (hc : c = 1) (k : Fin c) (t : ℝ) :
    Skein.cableStrand 1 0 t = Skein.cableStrand c k t := by
  subst hc
  rw [Subsingleton.elim k 0]

/-- Every strand of the cables is reached by the centre line of a rectangle. -/
theorem exists_rect_end (hf : IsAbsProfile f) (hθ : IsTurn θ) (hφ : IsHalfInterval φ) (i : Fin 3)
    (k : Fin (colours i)) :
    ∃ j, rect B f θ j (0, 0) = B.W.outCollar (Manifold.halfLineMk 0,
        (points hφ).interval i (Skein.cableStrand (colours i) k 0)) ∨
      rect B f θ j (1, 0) = B.W.outCollar (Manifold.halfLineMk 0,
        (points hφ).interval i (Skein.cableStrand (colours i) k 0)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  by_cases hi : i = 0
  · subst hi
    have hk : k.val < 2 := k.isLt
    obtain ⟨k', hk', e0⟩ := (rect_ends B hf hθ hφ ⟨1 - k.val, by omega⟩ h0).1
    obtain rfl : k' = k := Fin.ext (by simp only at hk'; omega)
    rw [neg_zero] at e0
    exact ⟨_, Or.inl e0⟩
  · have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hc : colours i = 1 := if_neg hi
    obtain ⟨i', hi', e1⟩ := (rect_ends B hf hθ hφ ⟨2 - i.val, by omega⟩ h0).2
    obtain rfl : i' = i := Fin.ext (by simp only at hi'; omega)
    exact ⟨_, Or.inr (e1.trans (congrArg
      (fun x => B.W.outCollar (_, (points hφ).interval i' x)) (cableStrand_one_eq hc k 0)))⟩

/-- **The strands are a tangle at the three points.** -/
theorem isTangle_strands (hf : IsAbsProfile f) (hθ : IsTurn θ) (hφ : IsHalfInterval φ) :
    (points hφ).IsTangle B.W.outCollar (strands B f θ) := by
  refine .of_outCollar ⟨0, 2, Fin.elim0, rect B f θ, ⟨⟨fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0,
      contMDiffOn_rect B hf hθ, fun j q hq => injective_mfderivWithin_rect B hf hθ j hq,
      fun j j' q hq q' hq' h => ?_, fun i => i.elim0, fun j q hq => ⟨mem_univ _, ?_⟩, fun j => ?_,
      fun i => ?_⟩, ?_⟩ (ε := 1 / 256) (by norm_num) ?_
  · have hpl := injOn_strand B hf hθ (place_mem hq) (place_mem hq') h
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpl
    have hs : q.1 = q'.1 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    obtain ⟨a1, a2⟩ := hq.2
    obtain ⟨b1, b2⟩ := hq'.2
    have hj : j = j' := by
      fin_cases j <;> fin_cases j' <;> simp [centre] at h2 ⊢ <;> linarith
    subst hj
    exact ⟨rfl, Prod.ext hs (by linarith)⟩
  · rw [Skein.regionBoundary, frontier_univ, empty_union, univ_inter, mem_boundary_iff, rect,
      ι_σ_ballPoint B hf (place_mem hq), (sqNorm_ballPoint hf (place_mem hq)).1]
    have h3 := point_three_nonpos (θ := θ) hf (place_mem (j := j) hq).1 (place j q).2
    change point f θ (place j q) 3 ≤ 0 at h3
    rw [div_eq_one_iff_eq (by linarith)]
    have hcos : point f θ (place j q) 3 = 0 ↔ Real.cos (place j q).1 = 0 := by
      rw [show place j q = ((place j q).1, (place j q).2) from rfl, point_three]
      simp [(len_pos hf _ _).ne']
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      rw [not_or] at hne
      refine (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_).ne (hcos.1 (by linarith))
      · have := lt_of_le_of_ne hq.1.1 (Ne.symm hne.1)
        simp only [place]; nlinarith [Real.pi_pos]
      · have := lt_of_le_of_ne hq.1.2 hne.2
        simp only [place]; nlinarith [Real.pi_pos]
    · have : point f θ (place j q) 3 = 0 := hcos.2 (by
        rcases h with h | h <;> simp [place, h, Real.cos_add_pi])
      linarith
  · obtain ⟨⟨k, hk, -⟩, i, hi, -⟩ := rect_ends B hf hθ hφ j (t := 0) (by norm_num)
    have hc : colours i = 1 := by
      fin_cases i <;> first | rfl | (fin_cases j <;> simp at hi)
    refine ⟨finSigmaFinEquiv (⟨(0 : Fin 3), k⟩ : Σ i, Fin ((points hφ).colour i)),
      finSigmaFinEquiv (⟨i, ⟨0, by show 0 < colours i; omega⟩⟩ :
        Σ i, Fin ((points hφ).colour i)), fun t ht => ?_⟩
    obtain ⟨⟨k', hk', e0⟩, i', hi', e1⟩ := rect_ends B hf hθ hφ j ht
    obtain rfl : k' = k := Fin.ext (by omega)
    obtain rfl : i' = i := Fin.ext (by omega)
    simp only [BandedPoints.cable]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ⟨e0, e1.trans ?_⟩
    show _ = B.W.outCollar (_, (points hφ).interval i' (Skein.cableStrand (colours i') _ t))
    exact congrArg (fun x => B.W.outCollar (_, (points hφ).interval i' x))
      (cableStrand_one_eq hc _ t)
  · obtain ⟨j, hj⟩ := exists_rect_end B hf hθ hφ (finSigmaFinEquiv.symm i).1
      (finSigmaFinEquiv.symm i).2
    exact ⟨j, hj⟩
  · rw [strands_eq B]
    ext x
    simp [Skein.bandSet]
  · rintro ⟨h', y⟩ hh
    have h0 := Manifold.halfLineCoord_nonneg h'
    rw [← Manifold.halfLineMk_coord h', mem_cableSet_iff]
    constructor
    · intro hy
      obtain ⟨e, T, hT1, hT2, rfl⟩ := of_outCollar_mem_strands B hf h0 (by linarith)
        (fun u hu hr => hθ.trivial_near u hu (by linarith)) hy
      exact ⟨e, -T, by rwa [abs_neg], by rwa [abs_neg], rfl⟩
    · rintro ⟨e, T, hT1, hT2, rfl⟩
      have := outCollar_arc_mem_strands B hf hθ h0 hh.le e (T := -T)
        ⟨by rwa [abs_neg], by rwa [abs_neg]⟩
      rwa [neg_neg] at this

end FurtherTheory.BallTangle
