/-
The plane part of the map about a vertical line.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.PushMap

/-!
# The plane part of the map about a vertical line

Seen from above, `squash a` is the radial map about the point `(a, 0)` that sends the distance
`ρ` to `(1 + 2 ρ) / (1 + ρ)`.  It is injective off that point, keeps the order along rays, and
multiplies determinants of velocities at one point by one positive number.

## Main results

* `FloerLinks.GrigsbyNi.Braided.vertProj_pushMap`: the shadow of an image.
* `FloerLinks.GrigsbyNi.Braided.hasDerivAt_pushPlane`: the velocity of an image.
* `FloerLinks.GrigsbyNi.Braided.exists_planeDet_pushVelocity`: determinants keep their signs.
-/

open Real Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braided

open FloerLinks.GrigsbyNi FloerLinks.GrigsbyNi.Braiding

/-- The new distance from the line. -/
def pushRadius (ρ : ℝ) : ℝ := (1 + 2 * ρ) / (1 + ρ)

/-- The distance of a plane point from `(a, 0)`. -/
def lineDist (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ := √((p 0 - a) ^ 2 + p 1 ^ 2)

/-- The factor by which the plane coordinates about `(a, 0)` are multiplied. -/
def pushFactor (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pushRadius (lineDist a p) / lineDist a p

/-- The image of a plane point. -/
def pushPlane (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p 0 - a) * pushFactor a p, p 1 * pushFactor a p]

/-- The image of a velocity at a plane point. -/
def pushVelocity (a : ℝ) (p U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let c := (1 / (1 + lineDist a p) ^ 2 * lineDist a p - pushRadius (lineDist a p)) /
    lineDist a p ^ 3 * ((p 0 - a) * U 0 + p 1 * U 1)
  !₂[pushFactor a p * U 0 + c * (p 0 - a), pushFactor a p * U 1 + c * p 1]

/-- The shadow of an image point. -/
theorem vertProj_pushMap (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    vertProj (pushMap a 0 q) = pushPlane a (vertProj q) := by
  ext i
  fin_cases i <;>
    simp [pushMap_zero, squash, vertProj, pushPlane, pushFactor, pushRadius, lineDist, div_div]

/-- The height of an image point. -/
theorem pushMap_zero_apply_two (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    pushMap a 0 q 2 = 1 / 2 + arctan (q 2) / π := by
  simp [pushMap_zero, squash]

/-- The radius of the push is positive. -/
theorem pushRadius_pos {ρ : ℝ} (h : 0 ≤ ρ) : 0 < pushRadius ρ := by
  unfold pushRadius; positivity

/-- The new distance grows with the old one. -/
theorem pushRadius_strictMonoOn : StrictMonoOn pushRadius (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  rw [pushRadius, pushRadius, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Off the point the distance is positive. -/
theorem lineDist_pos {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (h : p ≠ !₂[a, 0]) :
    0 < lineDist a p := by
  refine sqrt_pos.2 ?_
  by_contra hle
  refine h ?_
  have h0 : p 0 = a := by nlinarith [sq_nonneg (p 0 - a), sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0 - a), sq_nonneg (p 1)]
  ext i
  fin_cases i <;> simp [h0, h1]

/-- The factor of the push is positive off the puncture. -/
theorem pushFactor_pos {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (h : p ≠ !₂[a, 0]) :
    0 < pushFactor a p :=
  div_pos (pushRadius_pos (lineDist_pos h).le) (lineDist_pos h)

/-- The distance of an image from the origin. -/
theorem norm_pushPlane {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (h : p ≠ !₂[a, 0]) :
    ‖pushPlane a p‖ = pushRadius (lineDist a p) := by
  have hρ := lineDist_pos h
  have hsq : lineDist a p ^ 2 = (p 0 - a) ^ 2 + p 1 ^ 2 := sq_sqrt (by positivity)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [pushPlane, Matrix.cons_val_zero, Matrix.cons_val_one, norm_eq_abs, sq_abs]
  rw [mul_pow, mul_pow, ← add_mul, ← hsq, ← mul_pow, sqrt_sq
    (mul_nonneg hρ.le (pushFactor_pos h).le), pushFactor, mul_div_cancel₀ _ hρ.ne']

/-- The image is off the origin. -/
theorem pushPlane_ne_zero {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (h : p ≠ !₂[a, 0]) :
    pushPlane a p ≠ 0 := fun h0 => by
  have := norm_pushPlane h
  rw [h0, norm_zero] at this
  exact (pushRadius_pos (lineDist_pos h).le).ne this

/-- Different points have different images. -/
theorem pushPlane_injective {a : ℝ} {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ !₂[a, 0])
    (hq : q ≠ !₂[a, 0]) (h : pushPlane a p = pushPlane a q) : p = q := by
  have hd : lineDist a p = lineDist a q := by
    refine pushRadius_strictMonoOn.injOn (Set.mem_Ici.2 (lineDist_pos hp).le)
      (Set.mem_Ici.2 (lineDist_pos hq).le) ?_
    rw [← norm_pushPlane hp, ← norm_pushPlane hq, h]
  have hk : pushFactor a p = pushFactor a q := by rw [pushFactor, pushFactor, hd]
  have e : ∀ i, pushPlane a p i = pushPlane a q i := fun i => by rw [h]
  have e0 := e 0
  have e1 := e 1
  simp only [pushPlane, Matrix.cons_val_zero, Matrix.cons_val_one, hk, mul_eq_mul_right_iff,
    (pushFactor_pos hq).ne', or_false] at e0 e1
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · exact e1

/-- The velocity of the image of a plane curve. -/
theorem hasDerivAt_pushPlane {a : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    {U : EuclideanSpace ℝ (Fin 2)} (hγ : HasDerivAt γ U t) (h : γ t ≠ !₂[a, 0]) :
    HasDerivAt (fun s => pushPlane a (γ s)) (pushVelocity a (γ t) U) t := by
  have hρ := lineDist_pos h
  have hsq : lineDist a (γ t) ^ 2 = (γ t 0 - a) ^ 2 + γ t 1 ^ 2 := sq_sqrt (by positivity)
  have hc : ∀ i, HasDerivAt (fun s => γ s i) (U i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ
  have hR : HasDerivAt (fun s => lineDist a (γ s))
      (((γ t 0 - a) * U 0 + γ t 1 * U 1) / lineDist a (γ t)) t := by
    have h1 := ((((hc 0).sub_const a).fun_pow 2).fun_add ((hc 1).fun_pow 2)).sqrt
      (sqrt_pos.1 hρ).ne'
    refine h1.congr_deriv ?_
    simp only [lineDist]
    field_simp
    push_cast
    ring
  have hg : HasDerivAt pushRadius (1 / (1 + lineDist a (γ t)) ^ 2) (lineDist a (γ t)) := by
    have h1 := (((hasDerivAt_id (lineDist a (γ t))).const_mul 2).const_add 1).fun_div
      ((hasDerivAt_id (lineDist a (γ t))).const_add 1)
      (show (1 : ℝ) + id (lineDist a (γ t)) ≠ 0 by simp only [id]; linarith)
    exact h1.congr_deriv (by simp only [id]; ring)
  have hk : HasDerivAt (fun s => pushFactor a (γ s))
      ((1 / (1 + lineDist a (γ t)) ^ 2 * lineDist a (γ t) - pushRadius (lineDist a (γ t))) /
        lineDist a (γ t) ^ 3 * ((γ t 0 - a) * U 0 + γ t 1 * U 1)) t := by
    refine ((hg.comp t hR).fun_div hR hρ.ne').congr_deriv ?_
    simp only [Function.comp]
    field_simp
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, pushPlane, pushVelocity, Matrix.cons_val_zero]
    exact (((hc 0).sub_const a).mul hk).congr_deriv (by ring)
  · simp only [Fin.mk_one, pushPlane, pushVelocity, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hc 1).mul hk).congr_deriv (by ring)

/-- **Determinants of velocities at one point keep their signs.** -/
theorem exists_planeDet_pushVelocity {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (h : p ≠ !₂[a, 0]) :
    ∃ J > 0, ∀ U V, planeDet (pushVelocity a p U) (pushVelocity a p V) = J * planeDet U V := by
  have hρ := lineDist_pos h
  have hsq : lineDist a p ^ 2 = (p 0 - a) ^ 2 + p 1 ^ 2 := sq_sqrt (by positivity)
  refine ⟨pushFactor a p * (1 / (1 + lineDist a p) ^ 2), mul_pos (pushFactor_pos h) (by positivity),
    fun U V => ?_⟩
  set c := (1 / (1 + lineDist a p) ^ 2 * lineDist a p - pushRadius (lineDist a p)) /
    lineDist a p ^ 3 with hc
  have hk : pushFactor a p + c * lineDist a p ^ 2 = 1 / (1 + lineDist a p) ^ 2 := by
    rw [hc, pushFactor]
    field_simp
    ring
  rw [← hk, hsq]
  simp only [planeDet, pushVelocity, Matrix.cons_val_zero, Matrix.cons_val_one, ← hc]
  ring

/-- The determinant of a velocity and the position, after the map. -/
theorem planeDet_pushVelocity_pushPlane {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (U : EuclideanSpace ℝ (Fin 2)) :
    planeDet (pushVelocity a p U) (pushPlane a p) =
      pushFactor a p ^ 2 * (U 0 * p 1 - U 1 * (p 0 - a)) := by
  simp only [planeDet, pushVelocity, pushPlane, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end FloerLinks.GrigsbyNi.Braided
