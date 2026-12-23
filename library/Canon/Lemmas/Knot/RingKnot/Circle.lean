/-
Frames along the round circle and the knots in its thin tubes.
-/
import Canon.Braid.Closure
import Canon.Lemmas.Knot.FrameTwist
import Canon.Lemmas.Knot.RingKnot.GaussTwist
import Canon.Lemmas.Knot.RingKnot.Transport
import Canon.Knot.Standard

/-!
# A positive frame along the round circle

Along the round circle a positive frame is joined through positive frames to one that makes a whole
number of turns against the radial and vertical directions.  So a knot in a thin tube along a
positive frame of an unknot is isotopic to a curve that winds around the axis.

## Main results

* `Knot.exists_circle_frame_family`: the deformation of the frame.
* `Knot.exists_turns_ring_isotopic_cyl`: the ring knot of an unknot winds around the axis.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Knot

/-- The frame that makes `m` turns: the vector of the coordinate `a` at the angle `t`. -/
private def circleVec (a : ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a.re * Real.cos t, a.re * Real.sin t, -a.im]

/-- The coordinates of a vector against the radial and the downward direction at the angle `t`. -/
private def circleCoord (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℂ :=
  ⟨v 0 * Real.cos t + v 1 * Real.sin t, -v 2⟩

/-- A vector is the sum of its tangential part and the rest. -/
private theorem eq_tangent_add_circleVec (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    v = (v 1 * Real.cos t - v 0 * Real.sin t) •
        (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) +
      circleVec (circleCoord v t) t := by
  ext i
  fin_cases i <;> simp [circleVec, circleCoord]
  · linear_combination -(v 0) * Real.sin_sq_add_cos_sq t
  · linear_combination -(v 1) * Real.sin_sq_add_cos_sq t

/-- The triple product with the tangent of the circle is the area of the coordinates. -/
private theorem inner_cross_circle (a b : ℂ) (p q t : ℝ) :
    ⟪(!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)),
      cross (p • !₂[-Real.sin t, Real.cos t, 0] + circleVec a t)
        (q • !₂[-Real.sin t, Real.cos t, 0] + circleVec b t)⟫_ℝ =
      ((starRingEnd ℂ) a * b).im := by
  simp [inner_eq_three, cross, circleVec]
  linear_combination (a.re * b.im - a.im * b.re) * Real.sin_sq_add_cos_sq t

/-- Smoothness of the vectors with given coordinates. -/
private theorem contDiff_circleVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℂ} {t : E → ℝ} (ha : ContDiff ℝ ∞ a) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => circleVec (a x) (t x) := by
  have hre : ContDiff ℝ ∞ fun x => (a x).re := Complex.reCLM.contDiff.comp ha
  have him : ContDiff ℝ ∞ fun x => (a x).im := Complex.imCLM.contDiff.comp ha
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [circleVec] <;> fun_prop

/-- **A positive frame along the round circle is joined to one that turns uniformly.** -/
theorem exists_circle_frame_family {e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂) (h₁p : Function.Periodic e₁ (2 * Real.pi))
    (h₂p : Function.Periodic e₂ (2 * Real.pi))
    (hd : ∀ t, 0 < ⟪deriv unknotCurve t, cross (e₁ t) (e₂ t)⟫_ℝ) :
    ∃ (m : ℤ) (E₁ E₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => E₁ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => E₂ p.1 p.2) ∧
      (∀ u, Function.Periodic (E₁ u) (2 * Real.pi)) ∧
      (∀ u, Function.Periodic (E₂ u) (2 * Real.pi)) ∧
      (∀ u s, 0 < ⟪deriv unknotCurve s, cross (E₁ u s) (E₂ u s)⟫_ℝ) ∧
      E₁ 0 = e₁ ∧ E₂ 0 = e₂ ∧
      (∀ s, E₁ 1 s = !₂[Real.cos (m * s) * Real.cos s, Real.cos (m * s) * Real.sin s,
        -Real.sin (m * s)]) ∧
      ∀ (s : ℝ) (a : ℂ), ringPoint unknotCurve (E₁ 1) (E₂ 1) s a =
        Braid.ClosedBraid.cyl (1 + (Complex.exp (m * s * Complex.I) * a).re,
          -(Complex.exp (m * s * Complex.I) * a).im) s := by
  have hder : ∀ t, deriv unknotCurve t = !₂[-Real.sin t, Real.cos t, 0] := fun t =>
    (hasDerivAt_unknotCurve t).deriv
  set tg : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun v t => v 1 * Real.cos t - v 0 * Real.sin t with htg
  have hco : ∀ {e : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ e →
      ContDiff ℝ ∞ (fun t => circleCoord (e t) t) ∧ ContDiff ℝ ∞ (fun t => tg (e t) t) :=
    fun {e} he => by
      have he' := contDiff_euclidean.1 he
      have g0 := he' 0
      have g1 := he' 1
      have g2 := he' 2
      refine ⟨?_, by simp only [htg]; fun_prop⟩
      have hx : ContDiff ℝ ∞ fun t => e t 0 * Real.cos t + e t 1 * Real.sin t := by fun_prop
      have hy : ContDiff ℝ ∞ fun t => -(e t 2) := g2.neg
      have hr : ContDiff ℝ ∞ fun t => ((e t 0 * Real.cos t + e t 1 * Real.sin t : ℝ) : ℂ) +
          ((-(e t 2) : ℝ) : ℂ) * Complex.I :=
        (Complex.ofRealCLM.contDiff.comp hx).add
          ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)
      convert hr using 1
      funext t
      exact Complex.ext (by simp [circleCoord, Complex.cos_ofReal_re, Complex.sin_ofReal_re])
        (by simp [circleCoord])
  have hpos : ∀ t, 0 < ((starRingEnd ℂ) (circleCoord (e₁ t) t) * circleCoord (e₂ t) t).im := by
    intro t
    have h := hd t
    rw [hder, eq_tangent_add_circleVec (e₁ t) t, eq_tangent_add_circleVec (e₂ t) t,
      inner_cross_circle] at h
    exact h
  obtain ⟨m, A, B, hA, hB, hAp, hBp, hAB, hA0, hB0, hA1, hB1⟩ :=
    exists_frame_twist_of_pos (hco h₁).1 (hco h₂).1
      (fun t => by simp [circleCoord, h₁p t]) (fun t => by simp [circleCoord, h₂p t]) hpos
  set E : (ℝ → EuclideanSpace ℝ (Fin 3)) → (ℝ → ℝ → ℂ) → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun e A u t => ((1 - u) * tg (e t) t) •
      (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) + circleVec (A u t) t with hE
  have hT : ContDiff ℝ ∞ fun t : ℝ =>
      (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hsm : ∀ {e A}, ContDiff ℝ ∞ e → ContDiff ℝ ∞ (fun x : ℝ × ℝ => A x.1 x.2) →
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => E e A p.1 p.2) := fun {e A} he hA =>
    (((contDiff_const.sub contDiff_fst).mul ((hco he).2.comp contDiff_snd)).smul
      (hT.comp contDiff_snd)).add (contDiff_circleVec hA contDiff_snd)
  have hper : ∀ {e} {A : ℝ → ℝ → ℂ}, Function.Periodic e (2 * Real.pi) →
      (∀ u t, A u (t + 2 * Real.pi) = A u t) → ∀ u, Function.Periodic (E e A u) (2 * Real.pi) :=
    fun {e A} he hA u t => by simp [hE, htg, circleVec, he t, hA u t]
  refine ⟨m, E e₁ A, E e₂ B, hsm h₁ hA, hsm h₂ hB, hper h₁p hAp, hper h₂p hBp,
    fun u s => by rw [hder, inner_cross_circle]; exact hAB u s, ?_, ?_, fun s => ?_, fun s a => ?_⟩
  · funext t
    simp only [hE, htg, hA0, sub_zero, one_mul]
    exact (eq_tangent_add_circleVec (e₁ t) t).symm
  · funext t
    simp only [hE, htg, hB0, sub_zero, one_mul]
    exact (eq_tangent_add_circleVec (e₂ t) t).symm
  · have hre : (Complex.exp (m * s * Complex.I)).re = Real.cos (m * s) := by
      rw [← Complex.exp_ofReal_mul_I_re]; push_cast; rfl
    have him : (Complex.exp (m * s * Complex.I)).im = Real.sin (m * s) := by
      rw [← Complex.exp_ofReal_mul_I_im]; push_cast; rfl
    ext i
    fin_cases i <;> simp [hE, hA1, circleVec, hre, him]
  · ext i
    fin_cases i <;>
      simp [hE, hA1, hB1, ringPoint, circleVec, unknotCurve, Braid.ClosedBraid.cyl] <;> ring

/-- **The ring knot of an unknot winds around the axis.**  There is a number `m` of turns, the
Gauss integral plus the twist of the frame, such
that, for every feet function `w` of period `N` turns, the knots in thin tubes along the positive
frame `e₁`, `e₂` of an unknot are isotopic to the curves around the axis with the feet turned `m`
times in each turn. -/
theorem exists_turns_ring_isotopic_cyl
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsUnknot)
    {e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂)
    (h₁p : Function.Periodic e₁ (2 * Real.pi)) (h₂p : Function.Periodic e₂ (2 * Real.pi))
    (hd : ∀ t, 0 < ⟪deriv (K 0) t, cross (e₁ t) (e₂ t)⟫_ℝ) :
    ∃ m : ℤ, Jacobi.gaussSelfLinking K + frameTwist (K 0) e₁ = m ∧
      ∀ {N : ℕ}, 0 < N → ∀ {w : ℝ → ℂ}, ContDiff ℝ ∞ w →
      Function.Periodic w (N * (2 * Real.pi)) →
      (∀ (s : ℝ) (k : ℤ), w (s + k * (2 * Real.pi)) = w s → (N : ℤ) ∣ k) →
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          (∀ t, L 0 t = ringPoint (K 0) e₁ e₂ (N * t) (ε * w (N * t))) ∧
          (∀ t, L' 0 t = Braid.ClosedBraid.cyl
            (1 + ε * (Complex.exp (m * (N * t : ℝ) * Complex.I) * w (N * t)).re,
              -(ε * (Complex.exp (m * (N * t : ℝ) * Complex.I) * w (N * t)).im)) (N * t)) ∧
          L.IsotopicB L' := by
  obtain ⟨C, F₁, F₂, hC, hF₁, hF₂, hCp, hF₁p, hF₂p, hCinj, hCd, hC0, hF₁0, hF₂0, hC1⟩ :=
    Link.IsotopicB.exists_frame_family hK h₁ h₂ h₁p h₂p hd
  have hC1' : C 1 = unknotCurve := hC1
  have hsl : ∀ {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) → ContDiff ℝ ∞ (F 1) := fun hF =>
    hF.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨m, E₁, E₂, hE₁, hE₂, hE₁p, hE₂p, hEd, hE₁0, hE₂0, hE₁1, hEcyl⟩ :=
    exists_circle_frame_family (hsl hF₁) (hsl hF₂) (hF₁p 1) (hF₂p 1)
      (fun t => by rw [← hC1']; exact hCd 1 t)
  have hC0' : ∀ u s, deriv (C u) s ≠ 0 := fun u s h => by
    have := hCd u s
    rw [h, inner_zero_left] at this
    exact lt_irrefl _ this
  have hU0 : ∀ s, deriv unknotCurve s ≠ 0 := deriv_unknotCurve_ne_zero
  have htw : Jacobi.gaussSelfLinking K + frameTwist (K 0) e₁ = m := by
    have h1 := gaussSelfLinking_add_frameTwist_congr hC hF₁ hCp hF₁p hC0' hCinj
      (fun u s => normalPart_ne_zero_of_inner_cross (hCd u s).ne') (K₀ := K) (K₁ := unknot)
      hC0.symm hC1.symm
    have h2 := gaussSelfLinking_add_frameTwist_congr (C := fun _ => unknotCurve) (E := E₁)
      (contDiff_unknotCurve.comp contDiff_snd) hE₁ (fun _ => periodic_unknotCurve) hE₁p
      (fun _ => hU0) (fun _ _ _ h => unknotCurve_injective h)
      (fun u s => normalPart_ne_zero_of_inner_cross (hEd u s).ne') (K₀ := unknot) (K₁ := unknot)
      rfl rfl
    rw [hC0, hF₁0, hC1', ← hE₁0] at h1
    rw [frameTwist_unknotCurve_turns m hE₁1,
      gaussSelfLinking_eq_zero_of_unknotCurve (K := unknot) rfl, zero_add] at h2
    rw [gaussSelfLinking_eq_zero_of_unknotCurve (K := unknot) rfl, zero_add, h2,
      zero_add] at h1
    exact h1
  refine ⟨m, htw, fun {N} hN {w} hw hwp hwinj => ?_⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_pos_ring_isotopic hC hF₁ hF₂ hCp hF₁p hF₂p
    (fun u _ => hCinj u) (fun u _ s => (hCd u s).ne') hN hw hwp hwinj
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_pos_ring_isotopic (C := fun _ => unknotCurve)
    (contDiff_unknotCurve.comp contDiff_snd) hE₁ hE₂ (fun _ => periodic_unknotCurve) hE₁p hE₂p
    (fun _ _ _ _ h => unknotCurve_injective h) (fun u _ s => (hEd u s).ne') hN hw hwp hwinj
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hle => ?_⟩
  obtain ⟨L, M, hL, hM, hLM⟩ := h1 ε hε (hle.trans (min_le_left _ _))
  obtain ⟨M', L', hM', hL', hML⟩ := h2 ε hε (hle.trans (min_le_right _ _))
  have hMM : M = M' := Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hM, hM', hC1', hE₁0, hE₂0]
  refine ⟨L, L', fun t => by rw [hL, hC0, hF₁0, hF₂0], fun t => ?_, hLM.trans (hMM ▸ hML)⟩
  rw [hL', hEcyl, mul_left_comm, Complex.re_ofReal_mul, Complex.im_ofReal_mul]

end Knot

end
