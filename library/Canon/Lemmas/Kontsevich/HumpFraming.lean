/-
Push-offs of the hump: along the normal of its plane they do not link it, along a field that
makes one full turn about it they do.
-/
import Canon.Lemmas.Kontsevich.HumpCurve
import Canon.Lemmas.Tangle.CircleFraming
import Canon.Lemmas.Analysis.GaussLinking.TorusSlope
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate
import Canon.Lemmas.Analysis.GaussLinking.Similarity

/-!
# Push-offs of the hump

The framing number of a closed curve `γ` of `ℝ³` with a field `ν` along it, nowhere tangent, is
the linking number of `γ` with its small push-offs `γ + ε ν`; by Gauss it is the Gauss linking
integral divided by `4π`.

* `Kontsevich.coords3`: the coordinates `(x, y, z)` of a point of `ℝ³`, in which the integrals
  are written.
* `Kontsevich.gaussLinking_pushOff_of_planar`: a closed curve of a plane `y = y₀` has Gauss
  linking integral `0` with all its push-offs along the normal `(0, 1, 0)` of the plane (a plane
  separates the two curves).
* `Kontsevich.exists_gaussLinking_hump_fullTurn`: for the hump `(cos θ, 0, sin θ + cos² θ - 1/2)`
  and the field `cos θ (0, 1, 0) + sin θ n(θ)`, with `n(θ) = (cos θ (1 - 2 sin θ), 0, sin θ)` the
  normal of the hump inside its plane, the small push-offs have Gauss linking integral `-4π`:
  the field makes one full turn about the curve.
-/

open Real GaussLinking

open scoped ContDiff

noncomputable section

namespace Kontsevich

/-- The coordinates `(x, y, z)` of a point of `ℝ³`. -/
def coords3 (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ := (p 0, p 1, p 2)

/-- A curve of `ℝ³` is as differentiable in coordinates as it is. -/
theorem contDiff_coords3_comp {n : WithTop ℕ∞} {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n fun t => coords3 (f t) := by
  have h := contDiff_euclidean.1 hf
  exact (h 0).prodMk ((h 1).prodMk (h 2))

/-- The coordinates determine the point. -/
theorem coords3_injective : Function.Injective coords3 := by
  intro p q h
  simp only [coords3, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- **A plane curve does not link its push-offs along the normal of its plane.**  A closed curve
of period `2π` in a plane `y = y₀` of `ℝ³` has Gauss linking integral `0` with each of its
push-offs by `ε > 0` along the normal `(0, 1, 0)`. -/
theorem gaussLinking_pushOff_of_planar {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 2 γ)
    (hp : Function.Periodic γ (2 * π)) {y₀ : ℝ} (hy : ∀ θ, γ θ 1 = y₀) {ε : ℝ} (hε : 0 < ε) :
    gaussLinking (2 * π) (fun θ => coords3 (γ θ))
      (fun θ => coords3 (γ θ + ε • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))) = 0 := by
  rw [← gaussLinking_cyc, ← gaussLinking_cyc]
  have hc : ContDiff ℝ 2 fun θ => cyc (cyc (coords3 (γ θ))) :=
    cyc.contDiff.comp (cyc.contDiff.comp (contDiff_coords3_comp hγ))
  have hper : Function.Periodic (fun θ => cyc (cyc (coords3 (γ θ)))) (2 * π) := fun θ => by
    simp only [hp θ]
  have key := gaussLinking_add_vertical_eq_zero (M := 0) (u := ε) (by positivity) hc hc hper hper
    (fun s t => by simp [cyc_apply, coords3, hy]) hε
  convert key using 2
  funext θ
  simp [cyc_apply, coords3]

/-- The squared length of the velocity of the hump is positive. -/
theorem sin_sq_add_cos_mul_sq_pos (θ : ℝ) :
    0 < sin θ ^ 2 + (cos θ * (1 - 2 * sin θ)) ^ 2 := by
  by_contra hcon
  have h1 : sin θ = 0 := by
    nlinarith [sq_nonneg (sin θ), sq_nonneg (cos θ * (1 - 2 * sin θ))]
  have h2 := sin_sq_add_cos_sq θ
  rw [h1] at h2 hcon
  nlinarith

/-- **One full turn about the hump.**  Let the field along the hump
`θ ↦ (cos θ, 0, sin θ + cos² θ - 1/2)`, translated by `a`, turn once from the normal `(0, 1, 0)`
of its plane through its normal `(cos θ (1 - 2 sin θ), 0, sin θ)` inside the plane.  Then the
Gauss linking integral of the hump with its small push-offs along this field is `-4π`: the
framing number is `-1`, not `0`. -/
theorem exists_gaussLinking_hump_fullTurn (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ ε : ℝ, 0 < ε ∧ gaussLinking (2 * π) (fun θ => coords3 (humpCurve θ + a))
      (fun θ => coords3 (humpCurve θ + a + ε • (cos θ • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
        sin θ • (!₂[cos θ * (1 - 2 * sin θ), 0, sin θ] : EuclideanSpace ℝ (Fin 3))))) =
          -(4 * π) := by
  have hπ : (2 * π) ≠ 0 := by positivity
  set g : ℝ → ℝ × ℝ × ℝ := fun t => coords3 (humpCurve (2 * π * t) + a) with hg
  set v : ℝ → ℝ × ℝ × ℝ := fun _ => (0, 1, 0) with hv
  set M : ℝ → ℝ × ℝ × ℝ := fun t =>
    (-(cos (2 * π * t) * (1 - 2 * sin (2 * π * t))), 0, -sin (2 * π * t)) with hM
  have hlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hg2 : ContDiff ℝ 2 g :=
    contDiff_coords3_comp (contDiff_infty.1 ((contDiff_humpCurve.comp
      (contDiff_const.mul contDiff_id)).add contDiff_const) 2)
  have hM2 : ContDiff ℝ 2 M := by
    simp only [hM]
    fun_prop
  have hgp : Function.Periodic g 1 := fun t => by
    simp only [hg]
    rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, periodic_humpCurve]
  have hMp : Function.Periodic M 1 := fun t => by
    simp only [hM]
    rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, cos_add_two_pi, sin_add_two_pi]
  have hinj : ∀ t t', g t = g t' → ∃ n : ℤ, t' - t = n := fun t t' h => by
    obtain ⟨k, hk⟩ := humpCurve_injective (add_right_cancel (coords3_injective h))
    refine ⟨-k, ?_⟩
    have : 2 * π * (t' - t) = 2 * π * ((-k : ℤ) : ℝ) := by
      push_cast
      linarith
    exact mul_left_cancel₀ hπ this
  have hgd : ∀ t, HasDerivAt g (-sin (2 * π * t) * (2 * π), 0,
      cos (2 * π * t) * (1 - 2 * sin (2 * π * t)) * (2 * π)) t := fun t => by
    have e : g = fun t => (cos (2 * π * t) + a 0, a 1, humpHeight (2 * π * t) + a 2) := by
      funext t
      simp [hg, coords3, humpCurve]
    rw [e]
    have h1 : HasDerivAt (fun t => cos (2 * π * t) + a 0) (-sin (2 * π * t) * (2 * π)) t :=
      ((hasDerivAt_cos (2 * π * t)).comp t (hlin t)).add_const (a 0)
    have h3 : HasDerivAt (fun t => humpHeight (2 * π * t) + a 2)
        (cos (2 * π * t) * (1 - 2 * sin (2 * π * t)) * (2 * π)) t :=
      ((hasDerivAt_humpHeight (2 * π * t)).comp t (hlin t)).add_const (a 2)
    exact h1.prodMk ((hasDerivAt_const t (a 1)).prodMk h3)
  have hD : ∀ t, 0 < det3 (deriv g t) (v t) (M t) := fun t => by
    rw [(hgd t).deriv]
    have h := sin_sq_add_cos_mul_sq_pos (2 * π * t)
    simp only [det3, hv, hM]
    nlinarith [pi_pos]
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_gaussLinking_turns hg2 contDiff_const hM2 hgp
    (fun _ => rfl) hMp hinj hD (-1)
  refine ⟨ε₀, hε₀, ?_⟩
  have h1 := h ε₀ ⟨hε₀, le_rfl⟩
  have h0 : gaussLinking 1 g (fun t => g t + ε₀ • v t) = 0 := by
    have key := gaussLinking_comp_mul_left hπ (2 * π) (fun θ => coords3 (humpCurve θ + a))
      (fun θ => coords3 (humpCurve θ + a + ε₀ • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))))
    rw [div_self hπ, gaussLinking_pushOff_of_planar
      (contDiff_infty.1 (contDiff_humpCurve.add contDiff_const) 2)
      (fun θ => by simp only [periodic_humpCurve θ]) (y₀ := a 1)
      (fun θ => by simp [humpCurve]) hε₀] at key
    rw [← key]
    rfl
  rw [h0] at h1
  rw [← gaussLinking_comp_mul_left hπ (2 * π), div_self hπ]
  have e : (fun t => coords3 (humpCurve (2 * π * t) + a + ε₀ • (cos (2 * π * t) •
      (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) + sin (2 * π * t) •
      (!₂[cos (2 * π * t) * (1 - 2 * sin (2 * π * t)), 0, sin (2 * π * t)] :
        EuclideanSpace ℝ (Fin 3))))) =
      fun t => g t + ε₀ • (cos (2 * π * ((-1 : ℤ) : ℝ) * t) • v t +
        sin (2 * π * ((-1 : ℤ) : ℝ) * t) • M t) := by
    funext t
    have e1 : 2 * π * ((-1 : ℤ) : ℝ) * t = -(2 * π * t) := by
      push_cast
      ring
    rw [e1, cos_neg, sin_neg]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [hg, hv, hM, coords3]
    · simp [hg, hv, hM, coords3]
    · simp [hg, hv, hM, coords3]
  rw [e, h1]
  push_cast
  ring

end Kontsevich
