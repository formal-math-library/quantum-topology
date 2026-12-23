import Canon.Knot.Brunnian
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.BorromeanEllipses
import Canon.Lemmas.Knot.BorromeanGraph
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrivialLink

/-!
# The Borromean rings are Brunnian

Seen from the north pole the Borromean rings are three star-shaped ovals in the coordinate planes
of space, which a cyclic exchange of the coordinates carries into one another. Of two of them one
can be lifted off the plane of the other while both are made round, because where the second
crosses the common axis it is further out than the first reaches. The two round circles are then
moved to the standard trivial link, so every proper sublink of the rings is trivial.

## Main results

* `Knot.isotopicB_sublink_ovalLink_trivialLink`: every proper sublink of the ovals is trivial.
* `Knot.isBrunnian_borromeanRings`: the Borromean rings are Brunnian.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Knot

/-- The distance from the origin, in its plane, of an oval on the way to the unit circle. -/
def roundingRadius (u t : ℝ) : ℝ :=
  (1 - u) * √((1 + sin t ^ 2) / (1 + cos t ^ 2)) + u

/-- The closed curve in the plane of `e`, `f` with that distance, moved by `a`. -/
def roundingCurve (a e f : Fin 3 → ℝ) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a 0 + roundingRadius u t * (cos t * e 0 + sin t * f 0),
    a 1 + roundingRadius u t * (cos t * e 1 + sin t * f 1),
    a 2 + roundingRadius u t * (cos t * e 2 + sin t * f 2)]

theorem roundingCurve_apply (a e f : Fin 3 → ℝ) (u t : ℝ) (j : Fin 3) :
    roundingCurve a e f u t j = a j + roundingRadius u t * (cos t * e j + sin t * f j) := by
  fin_cases j <;> rfl

theorem roundingRadius_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    0 < roundingRadius u t := by
  have h : 0 < √((1 + sin t ^ 2) / (1 + cos t ^ 2)) := Real.sqrt_pos.2 (by positivity)
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simpa [roundingRadius] using h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) h.le) hu0

theorem contDiff_roundingRadius :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => roundingRadius p.1 p.2 := by
  refine ((contDiff_const.sub contDiff_fst).mul (ContDiff.sqrt ?_ fun p => ?_)).add contDiff_fst
  · exact (contDiff_const.add ((contDiff_sin.comp contDiff_snd).pow 2)).div
      (contDiff_const.add ((contDiff_cos.comp contDiff_snd).pow 2))
      fun p => ne_of_gt (by positivity)
  · exact ne_of_gt (by positivity)

/-- The curves are periodic. -/
theorem periodic_roundingCurve (a e f : Fin 3 → ℝ) (u : ℝ) :
    Function.Periodic (roundingCurve a e f u) (2 * π) := fun t => by
  simp only [roundingCurve, roundingRadius, cos_add_two_pi, sin_add_two_pi]

/-- On an orthonormal pair of coordinates the curve has non-zero velocity. -/
theorem deriv_roundingCurve_ne_zero {a e f : Fin 3 → ℝ} {i j : Fin 3}
    (he : e i = 1 ∧ e j = 0) (hf : f i = 0 ∧ f j = 1) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) : deriv (roundingCurve a e f u) t ≠ 0 := by
  have hr : ContDiff ℝ ∞ (roundingRadius u) :=
    contDiff_roundingRadius.comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ k, HasDerivAt (fun s => roundingCurve a e f u s k)
      (deriv (roundingRadius u) t * (cos t * e k + sin t * f k) +
        roundingRadius u t * (-sin t * e k + cos t * f k)) t := fun k => by
    simp only [roundingCurve_apply]
    exact ((((hr.differentiable (by simp)) t).hasDerivAt.mul
      (((hasDerivAt_cos t).mul_const (e k)).add ((hasDerivAt_sin t).mul_const (f k))))).const_add
        (a k)
  have hc : ContDiff ℝ ∞ (roundingCurve a e f u) := by
    rw [contDiff_euclidean]
    intro k
    simp only [roundingCurve_apply]
    fun_prop
  intro h0
  have hk : ∀ k, deriv (fun s => roundingCurve a e f u s k) t = 0 := fun k => by
    rw [← deriv_euclidean_apply (hc.differentiable (by simp) t) k, h0]
    rfl
  have hi := (hd i).deriv.symm.trans (hk i)
  have hj := (hd j).deriv.symm.trans (hk j)
  simp only [he.1, he.2, hf.1, hf.2, mul_one, mul_zero, add_zero, zero_add] at hi hj
  have : roundingRadius u t * (sin t ^ 2 + cos t ^ 2) = 0 := by
    linear_combination cos t * hj - sin t * hi
  rw [sin_sq_add_cos_sq, mul_one] at this
  exact (roundingRadius_pos hu t).ne' this

/-- On an orthonormal pair of coordinates the curve is injective modulo its period. -/
theorem roundingCurve_injective {a e f : Fin 3 → ℝ} {i j : Fin 3}
    (he : e i = 1 ∧ e j = 0) (hf : f i = 0 ∧ f j = 1) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {s t : ℝ} (h : roundingCurve a e f u s = roundingCurve a e f u t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hi : roundingCurve a e f u s i = roundingCurve a e f u t i := by rw [h]
  have hj : roundingCurve a e f u s j = roundingCurve a e f u t j := by rw [h]
  simp only [roundingCurve_apply, he.1, he.2, hf.1, hf.2, mul_one, mul_zero, add_zero,
    zero_add, add_right_inj] at hi hj
  have h2 : roundingRadius u s = roundingRadius u t := by
    refine (pow_left_inj₀ (roundingRadius_pos hu s).le (roundingRadius_pos hu t).le
        two_ne_zero).1 ?_
    linear_combination (roundingRadius u s * cos s + roundingRadius u t * cos t) * hi +
      (roundingRadius u s * sin s + roundingRadius u t * sin t) * hj -
      roundingRadius u s ^ 2 * sin_sq_add_cos_sq s + roundingRadius u t ^ 2 * sin_sq_add_cos_sq t
  rw [h2] at hi hj
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq
    (mul_left_cancel₀ (roundingRadius_pos hu t).ne' hi)
    (mul_left_cancel₀ (roundingRadius_pos hu t).ne' hj)

/-- An oval of the time zero in the coordinates of the rounding curves. -/
theorem ovalLink_zero_eq_roundingCurve (i : Fin 3) (t : ℝ) :
    ovalLink 0 i t = roundingCurve 0 (planePoint i 1 0) (planePoint i 0 1) 0 t := by
  have hR : ovalScale 0 (directionFst 0 t) (directionSnd 0 t) =
      √((1 + sin t ^ 2) / (1 + cos t ^ 2)) := by
    simp only [ovalScale, directionFst, directionSnd]
    have h := sin_sq_add_cos_sq t
    simp
    congr 2
    · linear_combination h
    · linear_combination h
  have hc : ovalLink 0 i t = linkedOval 0 i t := by simp [ovalLink]
  ext k
  rw [hc, linkedOval_apply, roundingCurve_apply, ovalFst, ovalSnd,
    show ovalParam 0 i t = t by simp [ovalParam], hR]
  fin_cases i <;> fin_cases k <;>
    simp [roundingRadius, directionFst, directionSnd, diagonalCoord, planePoint]

/-- The components of the pair of the ovals `2` and `0`. -/
def ovalPair : Fin 2 ↪ Fin 3 := ⟨![2, 0], by decide⟩

/-- The round circles in two planes which the pair is deformed into: the unit circle of the
plane of the first two coordinates and one ten above it in the plane of the last two. -/
def liftedCircle (u : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![affineEllipse 0 ![1, 0, 0] ![0, 1, 0],
    affineEllipse ![3 * u, 0, 10 * (1 - u)] ![u, 1 - u, 0] ![0, u, 1 - u]]

/-- The way of the pair of ovals to the round circles. -/
def liftedOval (u : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![roundingCurve 0 ![1, 0, 0] ![0, 1, 0] u,
    roundingCurve ![0, 0, 10 * u] ![0, 1, 0] ![0, 0, 1] u]

theorem liftedOval_inj {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 2) (s t : ℝ)
    (h : liftedOval u i s = liftedOval u j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hsep : ∀ s t, roundingCurve 0 ![1, 0, 0] ![0, 1, 0] u s ≠
      roundingCurve ![0, 0, 10 * u] ![0, 1, 0] ![0, 0, 1] u t := by
    intro s t e
    have h0 : roundingRadius u s * cos s = 0 := by
      simpa [roundingCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    have h1 : roundingRadius u s * sin s = roundingRadius u t * cos t := by
      simpa [roundingCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
    have h2 : 0 = 10 * u + roundingRadius u t * sin t := by
      simpa [roundingCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    have hc : cos s = 0 := (mul_eq_zero.1 h0).resolve_left (roundingRadius_pos hu s).ne'
    have hs : sin s ^ 2 = 1 := by linarith [sin_sq_add_cos_sq s, show cos s ^ 2 = 0 by simp [hc]]
    have hrs : roundingRadius u s = (1 - u) * √2 + u := by
      rw [roundingRadius, hs, hc]
      norm_num
    have habs : (1 - u) * √2 + u = roundingRadius u t * |cos t| := by
      have hsin : |sin s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
      have := congrArg abs h1
      rwa [abs_mul, abs_mul, hsin, mul_one, abs_of_pos (roundingRadius_pos hu s),
        abs_of_pos (roundingRadius_pos hu t), hrs] at this
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp [roundingRadius] at h2
      linarith [neg_one_le_sin t]
    · have hA : √((1 + sin t ^ 2) / (1 + cos t ^ 2)) * |cos t| < √2 := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [sin_sq_add_cos_sq t, sq_nonneg (sin t), sq_nonneg (cos t)]
      have hB := mul_lt_mul_of_pos_left hA (sub_pos.2 hu1)
      have hC := mul_le_mul_of_nonneg_left (abs_cos_le_one t) hu.1
      rw [roundingRadius] at habs
      linarith
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, roundingCurve_injective (i := 0) (j := 1) (by simp) (by simp) hu h⟩
  · exact absurd h (hsep s t)
  · exact absurd h.symm (hsep t s)
  · exact ⟨rfl, roundingCurve_injective (i := 1) (j := 2) (by simp) (by simp) hu h⟩

theorem liftedCircle_independent {u : ℝ} {x y : ℝ}
    (h : ∀ j, x * ![u, 1 - u, 0] j + y * ![0, u, 1 - u] j = 0) : x = 0 ∧ y = 0 := by
  have h0 : x = 0 ∨ u = 0 := by simpa using h 0
  have h1 := h 1
  have h2 : y = 0 ∨ 1 - u = 0 := by simpa using h 2
  simp at h1
  rcases h0 with rfl | rfl
  · rcases h2 with rfl | h2
    · exact ⟨rfl, rfl⟩
    · obtain rfl : u = 1 := by linarith
      exact ⟨rfl, by simpa using h1⟩
  · rcases h2 with rfl | h2
    · exact ⟨by simpa using h1, rfl⟩
    · norm_num at h2

theorem liftedCircle_inj {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 2) (s t : ℝ)
    (h : liftedCircle u i s = liftedCircle u j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hsep : ∀ s t, affineEllipse 0 ![1, 0, 0] ![0, 1, 0] s ≠
      affineEllipse ![3 * u, 0, 10 * (1 - u)] ![u, 1 - u, 0] ![0, u, 1 - u] t := by
    intro s t e
    have h0 : cos s = 3 * u + u * cos t := by
      simpa [affineEllipse] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    have h2 : 0 = 10 * (1 - u) + (1 - u) * sin t := by
      simpa [affineEllipse] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos t) hu.1, cos_le_one s,
      mul_le_mul_of_nonneg_left (neg_one_le_sin t) (sub_nonneg.2 hu.2)]
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, affineEllipse_injective
      (fun x y hxy => ⟨by simpa using hxy 0, by simpa using hxy 1⟩) h⟩
  · exact absurd h (hsep s t)
  · exact absurd h.symm (hsep t s)
  · exact ⟨rfl, affineEllipse_injective (fun x y hxy => liftedCircle_independent hxy) h⟩

/-- The ovals `2` and `0` form the standard trivial link. -/
theorem isotopicB_sublink_ovalPair :
    ((ovalLink 0).sublink ovalPair).IsotopicB (unlink 2) := by
  have hcd : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => liftedOval p.1 i p.2 := by
    intro i
    have hr := contDiff_roundingRadius
    rw [contDiff_euclidean]
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [liftedOval, roundingCurve] <;> fun_prop
  let C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
    Link.ofContDiff (liftedCircle 0)
      (fun i => by fin_cases i <;> exact contDiff_affineEllipse _ _ _)
      (fun i => by fin_cases i <;> exact periodic_affineEllipse _ _ _)
      (fun i t => by
        fin_cases i
        · exact deriv_affineEllipse_ne_zero
            (fun x y hxy => ⟨by simpa using hxy 0, by simpa using hxy 1⟩) t
        · exact deriv_affineEllipse_ne_zero (fun x y hxy => liftedCircle_independent hxy) t)
      (liftedCircle_inj ⟨le_rfl, zero_le_one⟩)
  have h1 : ((ovalLink 0).sublink ovalPair).IsotopicB C := by
    refine Link.isotopic_of_curveFamily _ _ liftedOval hcd
      (fun u _ i => by fin_cases i <;> exact periodic_roundingCurve _ _ _ _)
      (fun u hu i t => by
        fin_cases i
        · exact deriv_roundingCurve_ne_zero (i := 0) (j := 1) (by simp) (by simp) hu t
        · exact deriv_roundingCurve_ne_zero (i := 1) (j := 2) (by simp) (by simp) hu t)
      (fun u hu => liftedOval_inj hu) ?_ ?_
    · intro i t
      rw [show (ovalLink 0).sublink ovalPair i t = ovalLink 0 (ovalPair i) t from rfl,
        ovalLink_zero_eq_roundingCurve]
      ext j
      fin_cases i <;> fin_cases j <;>
        simp [liftedOval, roundingCurve, ovalPair, planePoint]
    · intro i t
      ext j
      fin_cases i <;> fin_cases j <;>
        simp [C, liftedOval, liftedCircle, roundingCurve, roundingRadius, affineEllipse]
  refine h1.trans (Link.isotopic_of_curveFamily _ _ liftedCircle ?_
    (fun u _ i => by fin_cases i <;> exact periodic_affineEllipse _ _ _) ?_
    (fun u hu => liftedCircle_inj hu) (fun i t => rfl) ?_)
  · intro i
    rw [contDiff_euclidean]
    intro j
    fin_cases i <;> fin_cases j <;> simp [liftedCircle, affineEllipse] <;> fun_prop
  · intro u _ i t
    fin_cases i
    · exact deriv_affineEllipse_ne_zero
        (fun x y hxy => ⟨by simpa using hxy 0, by simpa using hxy 1⟩) t
    · exact deriv_affineEllipse_ne_zero (fun x y hxy => liftedCircle_independent hxy) t
  · intro i t
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [liftedCircle, affineEllipse, unlink, unlinkCurve, Matrix.cons_val_two]

/-- The cyclic exchange of the coordinates carries each oval to the next. -/
theorem isotopicB_sublink_ovalLink_succ {m : ℕ} (f : Fin m ↪ Fin 3) :
    ((ovalLink 0).sublink (f.trans (finRotate 3).toEmbedding)).IsotopicB
      ((ovalLink 0).sublink f) := by
  have hdet : 0 < (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).det := by
    simp [Matrix.det_fin_three]
  refine Link.fixesIsotopyClasses_toLin_of_det_pos (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    hdet _ _ fun i t => ?_
  show ovalLink 0 (finRotate 3 (f i)) t = _
  show _ = Matrix.toLin _ _ _ (ovalLink 0 (f i) t)
  rw [ovalLink_zero_eq_roundingCurve, ovalLink_zero_eq_roundingCurve]
  generalize f i = k
  ext j
  fin_cases k <;> fin_cases j <;>
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, roundingCurve,
      planePoint]

/-- Every proper sublink of the ovals is trivial. -/
theorem isotopicB_sublink_ovalLink_trivialLink {m : ℕ} (f : Fin m ↪ Fin 3) (hm : m < 3) :
    ((ovalLink 0).sublink f).IsotopicB (trivialLink m) := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ j, f j ≠ k := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective f h
    simp only [Fintype.card_fin] at this
    omega
  -- a pair without `k` which is a trivial link
  obtain ⟨e, he, hcov⟩ : ∃ e : Fin 2 ↪ Fin 3, ((ovalLink 0).sublink e).IsotopicB (unlink 2) ∧
      ∀ j, j ≠ k → ∃ z, e z = j := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact ⟨_, (isotopicB_sublink_ovalLink_succ _).trans
        ((isotopicB_sublink_ovalLink_succ ovalPair).trans isotopicB_sublink_ovalPair), by decide⟩
    · exact ⟨_, isotopicB_sublink_ovalPair, by decide⟩
    · exact ⟨_, (isotopicB_sublink_ovalLink_succ ovalPair).trans isotopicB_sublink_ovalPair,
        by decide⟩
  choose g hg using fun j => hcov (f j) (hk j)
  have hfg : (ovalLink 0).sublink f = ((ovalLink 0).sublink e).sublink
      ⟨g, fun a b hab => f.injective (by rw [← hg a, ← hg b, hab])⟩ :=
    Link.ext fun j t => congrArg (fun i => ovalLink 0 i t) (hg j).symm
  rw [hfg]
  exact ((he.sublink _).trans (Link.isotopic_of_xyCircle _ (unlink m)
    (fun j => 3 * ((g j : ℕ) : ℝ)) (fun j => 3 * (j : ℝ)) (fun _ _ => rfl) fun _ _ => rfl)).trans
      (unlink_isotopic_trivialLink m)

/-- **The Borromean rings are Brunnian**: any two of them, and each alone, form a trivial
link. -/
theorem isBrunnian_borromeanRings : borromeanRings.IsBrunnian := fun m f hm => by
  rw [← toSphere_ovalLink_zero, ← Link.toSphere_sublink]
  exact (isotopicB_sublink_ovalLink_trivialLink f hm).toSphere

/-- The graphs over the angle are Brunnian. -/
theorem isBrunnian_borromeanGraph : borromeanGraph.toSphere.IsBrunnian := fun m f hm => by
  rw [← Link.toSphere_sublink]
  exact ((isotopicB_ovalLink.symm.sublink f).trans
    (isotopicB_sublink_ovalLink_trivialLink f hm)).toSphere

end Knot
