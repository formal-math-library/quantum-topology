/-
Rationality of the Kontsevich integral: reduction to the final integral of Morse links.
-/
import Canon.Kontsevich.Normalized
import Canon.Kontsevich.Framed
import Canon.Lemmas.ChordDiagram.Rational
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts

/-!
# Rationality of the Kontsevich integral: the reduction

Suppose that the quotient `Z(L) / ∏ Z(H) ^ (c_i / 2)` of the Kontsevich integral of every Morse
link `L` by the powers of the integral of the hump `H`, formed on the link itself
(`Kontsevich.finalIntegral.ofMorse`), has rational coefficients. Then

* the integral `Z(H)` of the hump is rational: the quotient of the hump is `Z(H)⁻¹`
  (`Kontsevich.isRational_integral_hump`);
* the integral `Z(L)` of every Morse link is rational, being the quotient with the powers of
  `Z(H)` joined back to the circles (`Kontsevich.isRational_integral`);
* so are the final and the normalised integral, and the final framed integral for every framing,
  which is built from `Z(L)` by the section of the deframing operator, the series
  `exp (w Θ / 2)` with rational `w / 2`, and the inverse of the framed integral of the hump
  (`Kontsevich.isRational_of_forall_isRational_ofMorse`).

This is the algebraic part of the proof that the Kontsevich integral is rational.
-/

open scoped Manifold

noncomputable section

namespace ChordDiagram

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The term of degree zero of a product of completed sums of unframed chord diagrams. -/
theorem Completed.mul_apply_zero (x y : Completed R 1) :
    ((x * y) 0 : ReducedSpace R 1) = (x 0 : ReducedSpace R 1) * (y 0 : ReducedSpace R 1) := by
  rw [Completed.mul_apply]
  have e0 : Finset.antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} := rfl
  rw [e0, Finset.sum_singleton]

/-- The inverse of a completed sum of unframed chord diagrams that begins with the diagram
without chords begins with the diagram without chords. -/
theorem Completed.ringInverse_apply_zero {a : Completed R 1}
    (h0 : (a 0 : ReducedSpace R 1) = 1) : (Ring.inverse a 0 : ReducedSpace R 1) = 1 := by
  have h : ((a * Ring.inverse a) 0 : ReducedSpace R 1)
      = ((1 : Completed R 1) 0 : ReducedSpace R 1) := by
    rw [Ring.mul_inverse_cancel a (Completed.isUnit_of_apply_zero a h0)]
  rwa [Completed.mul_apply_zero, h0, one_mul, Completed.one_apply, if_pos rfl] at h

/-- Taking connected sums with the products `a i * b i` along the circles of a list is taking
connected sums with the `b i` and then with the `a i`. -/
theorem Completed.foldr_connectedSum_mul (a b : Fin k → Completed R 1) (l : List (Fin k))
    (x : Completed R k) :
    l.foldr (fun i y => Completed.connectedSum i (a i * b i) y) x
      = l.foldr (fun i y => Completed.connectedSum i (a i) y)
          (l.foldr (fun i y => Completed.connectedSum i (b i) y) x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih, Completed.connectedSum_mul]
    congr 1
    generalize l.foldr (fun i y => Completed.connectedSum i (b i) y) x = z
    clear ih
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldr_cons, List.foldr_cons, ← ih, Completed.connectedSum_connectedSum_comm]

/-- Taking connected sums with the unit along the circles of a list changes nothing. -/
theorem Completed.foldr_connectedSum_one (l : List (Fin k)) (x : Completed R k) :
    l.foldr (fun i y => Completed.connectedSum i (1 : Completed R 1) y) x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, Completed.connectedSum_one]

end ChordDiagram

namespace Kontsevich

open ChordDiagram

variable {k : ℕ}

/-- The hump has two maxima. -/
theorem finalIntegral.numMaxima_hump : finalIntegral.numMaxima hump 0 = 2 := by
  unfold finalIntegral.numMaxima
  rw [Invariance.numCritical_hump]

/-- The quotient of the integral of the hump by the powers of the integral of the hump is the
inverse of the integral of the hump. -/
theorem finalIntegral.ofMorse_hump :
    finalIntegral.ofMorse hump = Ring.inverse (integral hump) := by
  have h1 : finalIntegral.ofMorse hump
      = Ring.inverse (integral hump) ^ finalIntegral.numMaxima hump 0 * integral hump := rfl
  rw [h1, finalIntegral.numMaxima_hump, pow_two, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_integral hump), mul_one]

/-- The Kontsevich integral of a link is the quotient by the powers of the integral of the hump
with these powers joined back to the circles. -/
theorem integral_eq_foldr_ofMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    integral L = (List.finRange k).foldr
      (fun i x => Completed.connectedSum i (integral hump ^ finalIntegral.numMaxima L i) x)
      (finalIntegral.ofMorse L) := by
  unfold finalIntegral.ofMorse
  rw [← Completed.foldr_connectedSum_mul]
  have h : ∀ i : Fin k, integral hump ^ finalIntegral.numMaxima L i
      * Ring.inverse (integral hump) ^ finalIntegral.numMaxima L i = 1 := fun i => by
    rw [← mul_pow, Ring.mul_inverse_cancel _ (isUnit_integral hump), one_pow]
  simp only [h]
  exact (Completed.foldr_connectedSum_one _ _).symm

/-- The series `exp (q Θ)` with a rational number `q` has rational coefficients. -/
theorem framedIntegral.isRational_expTheta (q : ℚ) :
    (framedIntegral.expTheta (q : ℂ)).IsRational := by
  rw [Space.Completed.isRational_iff]
  intro d
  have h1 : (framedIntegral.expTheta (q : ℂ) d : Space ℂ 1)
      = algebraMap ℚ ℂ (q ^ d / (d.factorial : ℚ))
        • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d := by
    change ((q : ℂ) ^ d / ((d.factorial : ℕ) : ℂ))
      • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d = _
    congr 1
    rw [eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  rw [h1]
  have h2 := Space.pow_mem_ratDegree
    (Space.of_mem_ratDegree (R := ℂ) (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1)) d
  rw [OnCircles.order_theta, mul_one] at h2
  exact Space.smul_mem_ratDegree _ h2

/-- A rational series of unframed chord diagrams, regarded as a series of chord diagrams through
the section of the deframing operator, is rational. -/
theorem framedIntegral.isRational_toFramed {x : Completed ℂ k} (hx : x.IsRational) :
    (framedIntegral.toFramed x).IsRational := by
  rw [Space.Completed.isRational_iff]
  intro d
  exact unframedSection_mem_ratDegree (Completed.isRational_iff.mp hx d)

/-- The framed Kontsevich integral of a link whose Kontsevich integral is rational is rational,
for every framing. -/
theorem isRational_framedIntegral
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : (integral L).IsRational) (w : Fin k → ℤ) : (framedIntegral L w).IsRational := by
  unfold framedIntegral
  refine Space.Completed.IsRational.foldr_connectedSum
    (a := fun i => framedIntegral.expTheta ((w i : ℂ) / 2)) (fun i => ?_)
    (framedIntegral.isRational_toFramed hL) _
  have h := framedIntegral.isRational_expTheta ((w i : ℚ) / 2)
  rwa [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] at h

section

variable
  (h : ∀ (k : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
    L.IsMorse → (finalIntegral.ofMorse L).IsRational)

include h

/-- If the quotients of all Morse links are rational, so is the inverse of the integral of the
hump. -/
theorem isRational_inverse_integral_hump : (Ring.inverse (integral hump)).IsRational := by
  have h1 := h 1 hump Invariance.isMorse_hump
  rwa [finalIntegral.ofMorse_hump] at h1

/-- If the quotients of all Morse links are rational, so is the integral of the hump. -/
theorem isRational_integral_hump : (integral hump).IsRational := by
  have h1 := (isRational_inverse_integral_hump h).ringInverse
    (Completed.ringInverse_apply_zero (integral_knot_apply_zero hump))
  have h2 : Ring.inverse (Ring.inverse (integral hump)) = integral hump := by
    obtain ⟨u, hu⟩ := isUnit_integral hump
    rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  rwa [h2] at h1

/-- If the quotients of all Morse links are rational, so is the Kontsevich integral of every
Morse link. -/
theorem isRational_integral
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : L.IsMorse) : (integral L).IsRational := by
  rw [integral_eq_foldr_ofMorse]
  exact Completed.IsRational.foldr_connectedSum
    (a := fun i => integral hump ^ finalIntegral.numMaxima L i)
    (fun i => (isRational_integral_hump h).pow _) (h k L hL) _

/-- If the quotients of all Morse links are rational, so is the inverse of the framed integral
of the hump with framing zero. -/
theorem isRational_inverse_framedIntegral_hump :
    (Ring.inverse (framedIntegral hump 0)).IsRational :=
  (isRational_framedIntegral (isRational_integral_hump h) 0).ringInverse
    (framedIntegral_apply_zero hump 0)

/-- If the quotients of all Morse links are rational, so is the final Kontsevich integral of
every Morse link. -/
theorem isRational_finalIntegral
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : L.IsMorse) : (finalIntegral L).IsRational := by
  rw [finalIntegral_of_isMorse hL]
  exact h k L hL

/-- If the quotients of all Morse links are rational, so is the normalised Kontsevich integral of
every Morse link. -/
theorem isRational_normalizedIntegral
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : L.IsMorse) : (normalizedIntegral L).IsRational := by
  rw [normalizedIntegral_of_isMorse hL]
  unfold normalizedIntegral.ofMorse
  exact Completed.IsRational.foldr_connectedSum
    (a := fun i => Ring.inverse (integral hump) ^ (finalIntegral.numMaxima L i - 1))
    (fun i => (isRational_inverse_integral_hump h).pow _) (isRational_integral h hL) _

/-- If the quotients of all Morse links are rational, so is the final framed Kontsevich integral
of every Morse link, for every framing. -/
theorem isRational_finalFramedIntegral
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : L.IsMorse) (w : Fin k → ℤ) : (finalFramedIntegral L w).IsRational := by
  unfold finalFramedIntegral
  exact Space.Completed.IsRational.foldr_connectedSum
    (a := fun i => Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima L i)
    (fun i => (isRational_inverse_framedIntegral_hump h).pow _)
    (isRational_framedIntegral (isRational_integral h hL) w) _

/-- **Reduction of the rationality of the Kontsevich integral.** If for every Morse link the
quotient of its Kontsevich integral by the powers of the integral of the hump, formed on the link
itself, has rational coefficients, then for every Morse link the Kontsevich integral, the final
integral, the normalised integral and, for every framing, the final framed integral have
rational coefficients. -/
theorem isRational_of_forall_isRational_ofMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.IsMorse) :
    (integral L).IsRational ∧ (finalIntegral L).IsRational ∧ (normalizedIntegral L).IsRational ∧
      ∀ w : Fin k → ℤ, (finalFramedIntegral L w).IsRational :=
  ⟨isRational_integral h hL, isRational_finalIntegral h hL, isRational_normalizedIntegral h hL,
    isRational_finalFramedIntegral h hL⟩

end

end Kontsevich

end
