/-
Tangencies and triple points in families of winding links.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Winding
import Canon.Lemmas.Diagram.EventTime

/-!
# Events of families of winding links

In a family of winding links with constant turns the radii decide which times are events of the
projection.  A tangency is nondegenerate when the two radii move at different rates in time and
their contact along the angle is of first order; a triple point is nondegenerate when time and
angle cannot vary so that the three radii stay equal to first order.

## Main results

* `Lasagna.CableBraid.Winding.isTangencyTime`: tangencies.
* `Lasagna.CableBraid.Winding.isTripleTime`: triple points.
-/

open scoped Manifold ContDiff
open Diagram Braid.ClosedBraid

noncomputable section

namespace Lasagna.CableBraid.Winding

variable {n : ℕ} {W : ℝ → Winding n}

/-- The rate of a radius in time. -/
def timeRate (W : ℝ → Winding n) (e : ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  deriv (fun u => (W u).radius i s) e

/-- Points of a winding link over each other in the plane. -/
theorem meets_or_sameParam {V : Winding n} {i j : Fin n} {s t : ℝ}
    (h : vertProj (V.curve i s) = vertProj (V.curve j t)) :
    V.Meets i j s t ∨ SameParam i j s t := by
  obtain ⟨hr, hf⟩ := vertProj_curve_eq_iff.1 h
  exact (em (SameParam i j s t)).symm.imp (fun hne => ⟨hf, hr, hne⟩) id

theorem Meets.vertProj_eq {V : Winding n} {i j : Fin n} {s t : ℝ} (h : V.Meets i j s t) :
    vertProj (V.curve i s) = vertProj (V.curve j t) :=
  vertProj_curve_eq_iff.2 ⟨h.2.1, h.1⟩

section

variable (hN : ∀ u, (W u).turns = (W 0).turns)
  (hR : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (W p.1).radius i p.2)

include hR in
theorem hasDerivAt_radius_line (e : ℝ) (i : Fin n) (s du ds : ℝ) :
    HasDerivAt (fun x : ℝ => (W (e + x * du)).radius i (s + x * ds))
      (timeRate W e i s * du + deriv ((W e).radius i) s * ds) 0 := by
  set f : ℝ × ℝ → ℝ := fun p => (W p.1).radius i p.2
  have hf : HasFDerivAt f (fderiv ℝ f (e, s)) (e, s) :=
    ((hR i).differentiable (by simp) _).hasFDerivAt
  have h1 : timeRate W e i s = fderiv ℝ f (e, s) (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (l := f) (f := fun u : ℝ => (u, s)) e hf
      ((hasDerivAt_id e).prodMk (hasDerivAt_const e s))).deriv
  have h2 : deriv ((W e).radius i) s = fderiv ℝ f (e, s) (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (l := f) (f := fun q : ℝ => (e, q)) s hf
      ((hasDerivAt_const s e).prodMk (hasDerivAt_id s))).deriv
  have hl : HasDerivAt (fun x : ℝ => (e + x * du, s + x * ds)) (du, ds) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const du).const_add e).prodMk
      (((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s)
  have hv : fderiv ℝ f (e, s) (du, ds) =
      timeRate W e i s * du + deriv ((W e).radius i) s * ds := by
    rw [h1, h2, show ((du, ds) : ℝ × ℝ) = du • ((1 : ℝ), (0 : ℝ)) + ds • ((0 : ℝ), (1 : ℝ)) from
      Prod.ext (by simp) (by simp), map_add, map_smul, map_smul]
    simp [mul_comm]
  rw [← hv]
  exact HasFDerivAt.comp_hasDerivAt (l := f) (f := fun x : ℝ => (e + x * du, s + x * ds)) 0
    (by simpa using hf) hl

include hN hR in
theorem contDiff_vertProj_curve (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => vertProj ((W p.1).curve i p.2) := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((W 0).turns i : ℝ) * p.2 :=
    contDiff_const.mul contDiff_snd
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [vertProj, curve, cyl, congrFun (hN _) i] using (hR i).mul (Real.contDiff_cos.comp ha)
  · simpa [vertProj, curve, cyl, congrFun (hN _) i] using (hR i).mul (Real.contDiff_sin.comp ha)

include hN hR in
/-- The velocity of a moving point, seen along the radius and across it. -/
theorem hasDerivAt_line (e : ℝ) (i : Fin n) (s du ds : ℝ) :
    HasDerivAt (fun x : ℝ => vertProj ((W (e + x * du)).curve i (s + x * ds)))
      !₂[(timeRate W e i s * du + deriv ((W e).radius i) s * ds) *
            Real.cos ((W e).turns i * s) -
          (W e).radius i s * (W e).turns i * ds * Real.sin ((W e).turns i * s),
        (timeRate W e i s * du + deriv ((W e).radius i) s * ds) *
            Real.sin ((W e).turns i * s) +
          (W e).radius i s * (W e).turns i * ds * Real.cos ((W e).turns i * s)] 0 := by
  have hr := hasDerivAt_radius_line hR e i s du ds
  have ha : HasDerivAt (fun x : ℝ => ((W e).turns i : ℝ) * (s + x * ds))
      ((W e).turns i * ds) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s).const_mul
      ((W e).turns i : ℝ)
  have h0 := hr.mul ha.cos
  have h1 := hr.mul ha.sin
  rw [show (fun x : ℝ => vertProj ((W (e + x * du)).curve i (s + x * ds))) =
      Diagram.Witness.planeCurve
        (fun x => (W (e + x * du)).radius i (s + x * ds) *
          Real.cos ((W e).turns i * (s + x * ds)))
        (fun x => (W (e + x * du)).radius i (s + x * ds) *
          Real.sin ((W e).turns i * (s + x * ds))) from funext fun x => by
    ext k
    fin_cases k <;>
      simp [vertProj, curve, cyl, Diagram.Witness.planeCurve, congrFun (hN (e + x * du)) i,
        congrFun (hN e) i]]
  refine (Diagram.Witness.hasDerivAt_planeCurve h0 h1).congr_deriv ?_
  ext k
  fin_cases k <;> simp <;> ring

include hN hR in
/-- Two moving points over each other stay so to first order only at one rate of the angle and
one rate of the radius. -/
theorem rates_of_line_eq {e : ℝ} {i j : Fin n} {s t du ds dt : ℝ} (hm : (W e).Meets i j s t)
    (h : deriv (fun x : ℝ => vertProj ((W (e + x * du)).curve i (s + x * ds)) -
      vertProj ((W (e + x * du)).curve j (t + x * dt))) 0 = 0) :
    ((W e).turns i : ℝ) * ds = (W e).turns j * dt ∧
      timeRate W e i s * du + deriv ((W e).radius i) s * ds =
        timeRate W e j t * du + deriv ((W e).radius j) t * dt := by
  obtain ⟨⟨k, hk⟩, hr, -⟩ := hm
  have ea : ((W e).turns i : ℝ) * s = (W e).turns j * t + k * (2 * Real.pi) := by linarith
  rw [((hasDerivAt_line hN hR e i s du ds).fun_sub (hasDerivAt_line hN hR e j t du dt)).deriv,
    ea, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, hr] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp at h0 h1
  set θ := ((W e).turns j : ℝ) * t
  constructor
  · have : (W e).radius j t * (((W e).turns i : ℝ) * ds - (W e).turns j * dt) = 0 := by
      linear_combination Real.cos θ * h1 - Real.sin θ * h0 -
        (W e).radius j t * (((W e).turns i : ℝ) * ds - (W e).turns j * dt) *
          Real.sin_sq_add_cos_sq θ
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ((W e).radius_pos j t).ne')
  · linear_combination Real.cos θ * h0 + Real.sin θ * h1 -
      ((timeRate W e i s * du + deriv ((W e).radius i) s * ds) -
        (timeRate W e j t * du + deriv ((W e).radius j) t * dt)) * Real.sin_sq_add_cos_sq θ

include hN hR in
/-- **Triple points of families of winding links.** -/
theorem isTripleTime {e : ℝ} {i j k : Fin n} {s t r : ℝ} (hij : (W e).Meets i j s t)
    (hjk : (W e).Meets j k t r) (hik : ¬ SameParam i k s r)
    (hnd : ∀ du ds dt dr, ((W e).turns i : ℝ) * ds = (W e).turns j * dt →
      ((W e).turns j : ℝ) * dt = (W e).turns k * dr →
      timeRate W e i s * du + deriv ((W e).radius i) s * ds =
        timeRate W e j t * du + deriv ((W e).radius j) t * dt →
      timeRate W e j t * du + deriv ((W e).radius j) t * dt =
        timeRate W e k r * du + deriv ((W e).radius k) r * dr → du = 0 ∧ ds = 0)
    (htr : ∀ l m q q', (W e).Meets l m q q' → (W e).slope l m q q' ≠ 0)
    (honly : ∀ l q, (W e).Meets i l s q → SameParam j l t q ∨ SameParam k l r q)
    (huniq : ∀ l m o q q' q'', (W e).Meets l m q q' → (W e).Meets m o q' q'' →
      ¬ SameParam l o q q'' → vertProj ((W e).curve l q) = vertProj ((W e).curve i s)) :
    IsTripleTime (fun u i t => vertProj ((W u).curve i t)) e i j k s t r := by
  refine
    { not_sameParam₁₂ := hij.2.2
      not_sameParam₁₃ := hik
      not_sameParam₂₃ := hjk.2.2
      eq₁₂ := hij.vertProj_eq
      eq₂₃ := hjk.vertProj_eq
      injective_fderiv := ?_
      deriv_ne_zero := deriv_vertProj_curve_ne_zero
      transversal := fun l m q q' he hne => ?_
      sameParam_of_eq := fun l q he => ?_
      eq_of_triple := fun l m o q q' q'' he he' h1 h2 h3 => huniq l m o q q' q''
        ((meets_or_sameParam he).resolve_right h1) ((meets_or_sameParam he').resolve_right h2) h3 }
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨du, ds, dt, dr⟩ := v
    set F : ℝ × ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun x =>
      (vertProj ((W x.1).curve i x.2.1) - vertProj ((W x.1).curve j x.2.2.1),
        vertProj ((W x.1).curve j x.2.2.1) - vertProj ((W x.1).curve k x.2.2.2))
    have hc := fun l => contDiff_vertProj_curve hN hR l
    have hF : ContDiff ℝ ∞ F :=
      (((hc i).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
        ((hc j).comp (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp
          contDiff_snd))))).prodMk
        (((hc j).comp (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp
          contDiff_snd)))).sub ((hc k).comp (contDiff_fst.prodMk (contDiff_snd.comp
            (contDiff_snd.comp contDiff_snd)))))
    have hl : HasDerivAt (fun x : ℝ => (e + x * du, s + x * ds, t + x * dt, r + x * dr))
        (du, ds, dt, dr) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const du).const_add e).prodMk
        ((((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s).prodMk
          ((((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add t).prodMk
            (((hasDerivAt_id (0 : ℝ)).mul_const dr).const_add r)))
    have hd := HasFDerivAt.comp_hasDerivAt (l := F)
      (f := fun x : ℝ => (e + x * du, s + x * ds, t + x * dt, r + x * dr)) 0
      (by simpa using (hF.differentiable (by simp) (e, s, t, r)).hasFDerivAt) hl
    rw [hv] at hd
    obtain ⟨h1, h2⟩ : deriv (fun x => (F (e + x * du, s + x * ds, t + x * dt, r + x * dr)).1) 0
        = 0 ∧
        deriv (fun x => (F (e + x * du, s + x * ds, t + x * dt, r + x * dr)).2) 0 = 0 :=
      ⟨by simpa [Function.comp_def] using (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hd).deriv,
        by simpa [Function.comp_def] using (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) hd).deriv⟩
    obtain ⟨a1, b1⟩ := rates_of_line_eq hN hR hij h1
    obtain ⟨a2, b2⟩ := rates_of_line_eq hN hR hjk h2
    obtain ⟨rfl, rfl⟩ := hnd du ds dt dr a1 a2 b1 b2
    rw [mul_zero, eq_comm, mul_eq_zero] at a1
    obtain rfl := a1.resolve_left (Int.cast_ne_zero.2 ((W e).turns_ne j))
    rw [mul_zero, eq_comm, mul_eq_zero] at a2
    obtain rfl := a2.resolve_left (Int.cast_ne_zero.2 ((W e).turns_ne k))
    rfl
  · obtain ⟨hr, hf⟩ := vertProj_curve_eq_iff.1 he
    rw [planeDet_deriv hf hr]
    exact mul_ne_zero ((W e).radius_pos l q).ne' (htr l m q q' ⟨hf, hr, hne⟩)
  · rcases meets_or_sameParam he.symm with h | h
    exacts [Or.inr (honly l q h), Or.inl h]

/-- The derivative of the determinant of the velocities along the common angle. -/
theorem deriv_planeDet_line {e : ℝ} {i j : Fin n} {s t : ℝ} (hm : (W e).Meets i j s t) :
    deriv (fun x : ℝ => planeDet
        (deriv (fun q => vertProj ((W e).curve i q)) (s + x * (W e).turns j))
        (deriv (fun q => vertProj ((W e).curve j q)) (t + x * (W e).turns i))) 0 =
      (W e).radius i s *
        deriv (fun x : ℝ => (W e).slope i j (s + x * (W e).turns j) (t + x * (W e).turns i)) 0 := by
  obtain ⟨⟨k, hk⟩, hr, -⟩ := hm
  set a : ℝ := ((W e).turns i : ℝ)
  set b : ℝ := ((W e).turns j : ℝ)
  have hd : ∀ l q, DifferentiableAt ℝ ((W e).radius l) q := fun l q =>
    ((W e).contDiff_radius l).differentiable (by simp) q
  have hd' : ∀ l q, DifferentiableAt ℝ (deriv ((W e).radius l)) q := fun l q =>
    ((contDiff_infty_iff_deriv.1 ((W e).contDiff_radius l)).2.differentiable (by simp)) q
  have hexp : ∀ x : ℝ, planeDet
      (deriv (fun q => vertProj ((W e).curve i q)) (s + x * b))
      (deriv (fun q => vertProj ((W e).curve j q)) (t + x * a)) =
      deriv ((W e).radius i) (s + x * b) * (W e).radius j (t + x * a) * b -
        (W e).radius i (s + x * b) * a * deriv ((W e).radius j) (t + x * a) := fun x => by
    have e' : a * (s + x * b) = b * (t + x * a) + k * (2 * Real.pi) := by linear_combination hk
    simp only [planeDet, deriv_vertProj_curve]
    rw [show ((W e).turns i : ℝ) = a from rfl, show ((W e).turns j : ℝ) = b from rfl, e',
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    simp
    linear_combination (deriv ((W e).radius i) (s + x * b) * (W e).radius j (t + x * a) * b -
        (W e).radius i (s + x * b) * a * deriv ((W e).radius j) (t + x * a)) *
      Real.sin_sq_add_cos_sq (b * (t + x * a))
  have li : HasDerivAt (fun x : ℝ => s + x * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add s
  have lj : HasDerivAt (fun x : ℝ => t + x * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add t
  have ri := HasDerivAt.comp (h₂ := (W e).radius i) (h := fun x : ℝ => s + x * b) 0
    (hd i _).hasDerivAt li
  have rj := HasDerivAt.comp (h₂ := (W e).radius j) (h := fun x : ℝ => t + x * a) 0
    (hd j _).hasDerivAt lj
  have di := HasDerivAt.comp (h₂ := deriv ((W e).radius i)) (h := fun x : ℝ => s + x * b) 0
    (hd' i _).hasDerivAt li
  have dj := HasDerivAt.comp (h₂ := deriv ((W e).radius j)) (h := fun x : ℝ => t + x * a) 0
    (hd' j _).hasDerivAt lj
  simp only [Function.comp_def] at ri rj di dj
  have hF : deriv (fun x : ℝ =>
      deriv ((W e).radius i) (s + x * b) * (W e).radius j (t + x * a) * b -
        (W e).radius i (s + x * b) * a * deriv ((W e).radius j) (t + x * a)) 0 = _ :=
    (((di.fun_mul rj).mul_const b).fun_sub ((ri.mul_const a).fun_mul dj)).deriv
  have hG : deriv (fun x : ℝ => (W e).slope i j (s + x * b) (t + x * a)) 0 = _ :=
    ((di.mul_const b).fun_sub (dj.mul_const a)).deriv
  rw [funext hexp, hF, hG]
  simp only [zero_mul, add_zero, hr]
  ring

include hN hR in
/-- **Tangencies of families of winding links.** -/
theorem isTangencyTime {e : ℝ} {i j : Fin n} {s t : ℝ} (hm : (W e).Meets i j s t)
    (h0 : (W e).slope i j s t = 0) (htime : timeRate W e i s ≠ timeRate W e j t)
    (hcontact : deriv (fun x : ℝ =>
      (W e).slope i j (s + x * (W e).turns j) (t + x * (W e).turns i)) 0 ≠ 0)
    (htr : ∀ l m q q', (W e).Meets l m q q' → (W e).slope l m q q' = 0 →
      SameParam i l s q ∧ SameParam j m t q' ∨ SameParam j l t q ∧ SameParam i m s q')
    (h3 : ∀ l m o q q' q'', (W e).Meets l m q q' → (W e).Meets m o q' q'' →
      SameParam l o q q'') :
    IsTangencyTime (fun u i t => vertProj ((W u).curve i t)) e i j s t := by
  refine
    { not_sameParam := hm.2.2
      eq := hm.vertProj_eq
      planeDet_eq_zero := by
        show planeDet (deriv (fun t => vertProj ((W e).curve i t)) s)
          (deriv (fun t => vertProj ((W e).curve j t)) t) = 0
        rw [planeDet_deriv hm.1 hm.2.1, h0, mul_zero]
      injective_fderiv := ?_
      deriv_ne_zero := deriv_vertProj_curve_ne_zero
      sameParam_of_planeDet_eq_zero := fun l m q q' he hne hd => ?_
      no_triple := fun l m o q q' q'' he he' => ?_ }
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨du, ds, dt⟩ := v
    have hc := fun l => contDiff_vertProj_curve hN hR l
    have hcd : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        deriv (fun q => vertProj ((W p.1).curve l q)) p.2 := fun l => by
      have hg : ∀ p : ℝ × ℝ, deriv (fun q => vertProj ((W p.1).curve l q)) p.2 =
          fderiv ℝ (fun p : ℝ × ℝ => vertProj ((W p.1).curve l p.2)) p (0, 1) := fun p =>
        (HasFDerivAt.comp_hasDerivAt
          (l := fun x : ℝ × ℝ => vertProj ((W x.1).curve l x.2))
          (f := fun q : ℝ => (p.1, q)) p.2 (((hc l).differentiable (by simp) p).hasFDerivAt)
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      simp only [hg]
      exact ((hc l).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    set F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun x =>
      (vertProj ((W x.1).curve i x.2.1) - vertProj ((W x.1).curve j x.2.2),
        planeDet (deriv (fun q => vertProj ((W x.1).curve i q)) x.2.1)
          (deriv (fun q => vertProj ((W x.1).curve j q)) x.2.2))
    have p1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have p2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.2) :=
      contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    have hF : ContDiff ℝ ∞ F := by
      refine (((hc i).comp p1).sub ((hc j).comp p2)).prodMk ?_
      have ha := contDiff_euclidean.1 ((hcd i).comp p1)
      have hb := contDiff_euclidean.1 ((hcd j).comp p2)
      exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))
    have hl : HasDerivAt (fun x : ℝ => (e + x * du, s + x * ds, t + x * dt)) (du, ds, dt) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const du).const_add e).prodMk
        ((((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add t))
    have hd := HasFDerivAt.comp_hasDerivAt (l := F)
      (f := fun x : ℝ => (e + x * du, s + x * ds, t + x * dt)) 0
      (by simpa using (hF.differentiable (by simp) (e, s, t)).hasFDerivAt) hl
    rw [hv] at hd
    have h1 : deriv (fun x => (F (e + x * du, s + x * ds, t + x * dt)).1) 0 = 0 := by
      simpa [Function.comp_def] using (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hd).deriv
    have h2 : deriv (fun x => (F (e + x * du, s + x * ds, t + x * dt)).2) 0 = 0 := by
      simpa [Function.comp_def] using (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) hd).deriv
    obtain ⟨a1, b1⟩ := rates_of_line_eq hN hR hm h1
    have ha : ((W e).turns i : ℝ) ≠ 0 := Int.cast_ne_zero.2 ((W e).turns_ne i)
    have hb : ((W e).turns j : ℝ) ≠ 0 := Int.cast_ne_zero.2 ((W e).turns_ne j)
    obtain ⟨c, rfl, rfl⟩ : ∃ c, ds = c * (W e).turns j ∧ dt = c * (W e).turns i := by
      refine ⟨ds / (W e).turns j, by field_simp, ?_⟩
      field_simp
      linarith
    have h0' : deriv ((W e).radius i) s * (W e).turns j =
        deriv ((W e).radius j) t * (W e).turns i := sub_eq_zero.1 h0
    have hu : du = 0 := by
      have : (timeRate W e i s - timeRate W e j t) * du = 0 := by
        linear_combination b1 - c * h0'
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 htime)
    subst hu
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun y => planeDet
        (deriv (fun q => vertProj ((W e).curve i q)) (s + y * (W e).turns j))
        (deriv (fun q => vertProj ((W e).curve j q)) (t + y * (W e).turns i)) := ⟨_, rfl⟩
    have h2' : deriv (fun x => g (c * x)) 0 = 0 := by
      rw [hg]
      simpa [F, mul_assoc, mul_comm, mul_left_comm] using h2
    rw [deriv_comp_mul_left, mul_zero, hg, deriv_planeDet_line hm, smul_eq_mul,
      mul_eq_zero, or_iff_left (mul_ne_zero ((W e).radius_pos i s).ne' hcontact)] at h2'
    simp [h2']
  · obtain ⟨hr, hf⟩ := vertProj_curve_eq_iff.1 he
    rw [planeDet_deriv hf hr, mul_eq_zero, or_iff_right ((W e).radius_pos l q).ne'] at hd
    exact htr l m q q' ⟨hf, hr, hne⟩ hd
  · rcases meets_or_sameParam he with h | h
    · rcases meets_or_sameParam he' with h' | h'
      exacts [Or.inr (Or.inr (h3 l m o q q' q'' h h')), Or.inr (Or.inl h')]
    · exact Or.inl h

end

end Lasagna.CableBraid.Winding

end
