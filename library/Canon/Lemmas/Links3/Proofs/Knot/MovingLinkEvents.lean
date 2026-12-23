/-
The events of a moving link are the events of its vertical projections.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Diagram.TripleOrder
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Degenerations
import Canon.Published3.Knot.GenericHomotopy

/-!
# Cusps, tangencies and triple points of a moving link

A smooth family of links of period one, `Canon.CurveFamily`, has its own predicates for a cusp, a
tangency, a triple point and general position.  They are the predicates of
`Published3.PlaneHomotopy` for the family of its vertical projections, run with period `2π`.

## Main results

* `Published3.Links.MovingLink.isCuspAt_iff`, `isTangencyAt_iff`, `isTripleAt_iff`: the three
  events.
* `Published3.Links.MovingLink.isInGeneralPosition_iff`: general position.
-/

noncomputable section

open Canon Canon.CurveFamily Real Set
open Diagram (planeDet)
open scoped ContDiff Topology

namespace Published3.Links.MovingLink

/-- A pair of numbers as a point of the Euclidean plane. -/
def planeCoord : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.1, p.2]
      map_add' := fun _ _ => by ext k; fin_cases k <;> simp
      map_smul' := fun a p => by ext k; fin_cases k <;> simp }

/-- Different pairs are different points. -/
theorem planeCoord_injective : Function.Injective planeCoord := fun _ _ h =>
  Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)

/-- The determinant of two vectors of the plane in coordinates. -/
theorem planeDet_smul_planeCoord (a b : ℝ) (u v : ℝ × ℝ) :
    planeDet (a • planeCoord u) (b • planeCoord v) = a * b * Link.planeCross u v := by
  change a * u.1 * (b * v.2) - a * u.2 * (b * v.1) = a * b * (u.1 * v.2 - u.2 * v.1)
  ring

section Calculus

variable {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)

include hf

/-- The derivative in the parameter. -/
theorem deriv_smul_planeCoord (a w u : ℝ) :
    deriv (fun t => a • planeCoord (f (u, w * t))) =
      fun t => (a * w) • planeCoord (partialParam f (u, w * t)) := by
  funext t
  have h := hasDerivAt_param (f := f) (τ := u) (t := w * t) (hf.differentiable (by simp) _)
  have h2 := HasDerivAt.scomp (g₁ := fun s => f (u, s)) t h ((hasDerivAt_id t).const_mul w)
  have h3 := (planeCoord.hasFDerivAt.comp_hasDerivAt t h2).const_smul a
  refine h3.deriv.trans ?_
  rw [mul_one, map_smul, smul_smul]

/-- The derivative in the time. -/
theorem deriv_time_smul_planeCoord (a x e : ℝ) :
    deriv (fun u => a • planeCoord (f (u, x))) e = a • planeCoord (partialTime f (e, x)) := by
  have h := hasDerivAt_along (f := f) (hasDerivAt_const e x) (hf.differentiable (by simp) _)
  rw [zero_smul, add_zero] at h
  exact ((planeCoord.hasFDerivAt.comp_hasDerivAt e h).const_smul a).deriv

end Calculus

variable (F : CurveFamily)

/-- The vertical projections of a moving link, run with period `2π`. -/
def curves (u : ℝ) (i : Fin F.numComponents) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeCoord (F.plane i (u, (2 * π)⁻¹ * t))

variable {F} {u : ℝ}

/-- Every number is a multiple of `2π`. -/
theorem exists_two_pi_mul (t : ℝ) : ∃ s, 2 * π * s = t :=
  ⟨t / (2 * π), mul_div_cancel₀ t (by positivity)⟩

/-- The change of the period from one to `2π` and back. -/
theorem two_pi_inv_mul (s : ℝ) : (2 * π)⁻¹ * (2 * π * s) = s :=
  inv_mul_cancel_left₀ (by positivity) s

/-- The velocity of the projection. -/
theorem deriv_curves (i : Fin F.numComponents) :
    deriv (curves F u i) =
      fun t => (2 * π)⁻¹ • planeCoord (partialParam (F.plane i) (u, (2 * π)⁻¹ * t)) := by
  have h := deriv_smul_planeCoord (F.contDiff_plane i) 1 (2 * π)⁻¹ u
  simp only [one_smul, one_mul] at h
  exact h

/-- The velocity of the projection, at a parameter of period one. -/
theorem deriv_curves_two_pi_mul (i : Fin F.numComponents) (s : ℝ) :
    deriv (curves F u i) (2 * π * s) =
      (2 * π)⁻¹ • planeCoord (partialParam (F.plane i) (u, s)) := by
  simp only [deriv_curves, two_pi_inv_mul]

/-- The velocities of period `2π` and of period one vanish together. -/
theorem deriv_curves_eq_zero_iff (i : Fin F.numComponents) (s : ℝ) :
    deriv (curves F u i) (2 * π * s) = 0 ↔ partialParam (F.plane i) (u, s) = 0 := by
  rw [deriv_curves_two_pi_mul, smul_eq_zero, or_iff_right (by positivity),
    map_eq_zero_iff _ planeCoord_injective]

/-- Two points of the projections agree for both periods or for none. -/
theorem curves_eq_iff (p q : Fin F.numComponents × ℝ) :
    curves F u p.1 (2 * π * p.2) = curves F u q.1 (2 * π * q.2) ↔
      F.plane p.1 (u, p.2) = F.plane q.1 (u, q.2) := by
  rw [curves, curves, two_pi_inv_mul, two_pi_inv_mul]
  exact planeCoord_injective.eq_iff

/-- Two parameters are the same point of the circles for both periods or for none. -/
theorem sameParam_iff {n : ℕ} (p q : Fin n × ℝ) :
    Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) ↔ SameParam p q := by
  rw [Diagram.sameParam_two_pi_mul_iff_add]
  exact and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩,
    fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩⟩

/-- A meeting is a double point of the projections. -/
theorem isMeeting_iff (p q : Fin F.numComponents × ℝ) :
    F.IsMeeting u p q ↔ curves F u p.1 (2 * π * p.2) = curves F u q.1 (2 * π * q.2) ∧
      ¬ Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) :=
  and_congr (curves_eq_iff p q).symm (not_congr (sameParam_iff p q).symm)

/-- The determinant of two velocities, for both periods. -/
theorem planeDet_deriv_curves (p q : Fin F.numComponents × ℝ) :
    planeDet (deriv (curves F u p.1) (2 * π * p.2)) (deriv (curves F u q.1) (2 * π * q.2)) =
      (2 * π)⁻¹ * (2 * π)⁻¹ * F.cross u p q := by
  rw [deriv_curves_two_pi_mul, deriv_curves_two_pi_mul, planeDet_smul_planeCoord]
  rfl

/-- The projections are immersed for both periods or for none. -/
theorem immersed_iff :
    (∀ i t, deriv (curves F u i) t ≠ 0) ↔ ∀ i t, partialParam (F.plane i) (u, t) ≠ 0 := by
  refine forall_congr' fun i => ⟨fun h s => (deriv_curves_eq_zero_iff i s).not.1 (h _),
    fun h t => ?_⟩
  obtain ⟨s, rfl⟩ := exists_two_pi_mul t
  exact (deriv_curves_eq_zero_iff i s).not.2 (h s)

/-- All double points are transversal exactly when all meetings are. -/
theorem transversal_iff :
    (∀ j k s t, curves F u j s = curves F u k t → ¬ Diagram.SameParam j k s t →
      planeDet (deriv (curves F u j) s) (deriv (curves F u k) t) ≠ 0) ↔
      ∀ p q, F.IsMeeting u p q → F.cross u p q ≠ 0 := by
  have hw : (2 * π)⁻¹ * (2 * π)⁻¹ ≠ (0 : ℝ) := by positivity
  constructor
  · intro h p q hpq
    obtain ⟨h1, h2⟩ := (isMeeting_iff p q).1 hpq
    have := h _ _ _ _ h1 h2
    rw [planeDet_deriv_curves] at this
    exact right_ne_zero_of_mul this
  · intro h j k s t h1 h2
    obtain ⟨s, rfl⟩ := exists_two_pi_mul s
    obtain ⟨t, rfl⟩ := exists_two_pi_mul t
    rw [planeDet_deriv_curves (j, s) (k, t)]
    exact mul_ne_zero hw (h _ _ ((isMeeting_iff (j, s) (k, t)).2 ⟨h1, h2⟩))

/-- There is no triple point exactly when no parameter meets two others. -/
theorem noTriple_iff :
    (∀ j k l s t r, curves F u j s = curves F u k t → curves F u k t = curves F u l r →
      Diagram.SameParam j k s t ∨ Diagram.SameParam k l t r ∨ Diagram.SameParam j l s r) ↔
      F.HasNoTriple u := by
  constructor
  · intro h p q r hpq hpr
    obtain ⟨h1, h2⟩ := (isMeeting_iff q p).1 hpq.symm
    obtain ⟨h3, h4⟩ := (isMeeting_iff p r).1 hpr
    exact (sameParam_iff q r).1 (((h _ _ _ _ _ _ h1 h3).resolve_left h2).resolve_left h4)
  · intro h j k l s t r h1 h2
    obtain ⟨s, rfl⟩ := exists_two_pi_mul s
    obtain ⟨t, rfl⟩ := exists_two_pi_mul t
    obtain ⟨r, rfl⟩ := exists_two_pi_mul r
    by_contra! h'
    exact h'.2.2 ((sameParam_iff (j, s) (l, r)).2 (h (k, t) (j, s) (l, r)
      ((isMeeting_iff (j, s) (k, t)).2 ⟨h1, h'.1⟩).symm
      ((isMeeting_iff (k, t) (l, r)).2 ⟨h2, h'.2.1⟩)))

/-! ### Cusps -/

/-- A cusp of the projections is a cusp of the moving link. -/
theorem isCuspTime_iff (x : Fin F.numComponents × ℝ) :
    Diagram.IsCuspTime (curves F) u x.1 (2 * π * x.2) ↔ F.IsCuspAt u x := by
  set w : ℝ := (2 * π)⁻¹ with hw
  have hw0 : w ≠ 0 := by positivity
  have c1 := F.contDiff_plane x.1
  have c2 := contDiff_partialParam c1
  have c3 := contDiff_partialParam c2
  have d2 : iteratedDeriv 2 (curves F u x.1) (2 * π * x.2) =
      (w * w) • planeCoord (partialParam (partialParam (F.plane x.1)) (u, x.2)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_curves, deriv_smul_planeCoord c2]
    simp only [two_pi_inv_mul]
    rfl
  have d3 : iteratedDeriv 3 (curves F u x.1) (2 * π * x.2) = (w * w * w) •
      planeCoord (partialParam (partialParam (partialParam (F.plane x.1))) (u, x.2)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, deriv_curves,
      deriv_smul_planeCoord c2, deriv_smul_planeCoord c3]
    simp only [two_pi_inv_mul]
    rfl
  have dt : deriv (fun v => deriv (curves F v x.1) (2 * π * x.2)) u =
      w • planeCoord (partialTime (partialParam (F.plane x.1)) (u, x.2)) := by
    simp only [deriv_curves_two_pi_mul]
    exact deriv_time_smul_planeCoord c2 w x.2 u
  have hcross : ∀ a b : ℝ × ℝ, Link.planeCross a b = -Link.planeCross b a := fun a b => by
    simp only [Link.planeCross]
    ring
  constructor
  · intro h
    have h3 := h.planeDet_cusp
    have ht := h.planeDet_time
    rw [d2, d3, planeDet_smul_planeCoord] at h3
    rw [dt, d2, planeDet_smul_planeCoord, hcross, mul_neg, neg_ne_zero] at ht
    have h0 := (deriv_curves_eq_zero_iff _ _).1 h.deriv_eq_zero
    exact
      { eq_zero := h0
        sameParam := fun p hp => (sameParam_iff x p).1
          (h.sameParam_of_deriv_eq_zero _ _ ((deriv_curves_eq_zero_iff _ _).2 hp))
        third_ne := right_ne_zero_of_mul h3
        speed_ne := right_ne_zero_of_mul ht
        not_isMeeting := fun q hq => transversal_iff.1 h.transversal x q hq (by
          rw [cross, h0, Link.planeCross]
          simp)
        cross_ne := transversal_iff.1 h.transversal
        noTriple := noTriple_iff.1 h.no_triple }
  · intro h
    exact
      { deriv_eq_zero := (deriv_curves_eq_zero_iff _ _).2 h.eq_zero
        planeDet_time := by
          rw [dt, d2, planeDet_smul_planeCoord, hcross, mul_neg, neg_ne_zero]
          exact mul_ne_zero (by positivity) h.speed_ne
        planeDet_cusp := by
          rw [d2, d3, planeDet_smul_planeCoord]
          exact mul_ne_zero (by positivity) h.third_ne
        sameParam_of_deriv_eq_zero := fun j t hj => by
          obtain ⟨t, rfl⟩ := exists_two_pi_mul t
          exact (sameParam_iff x (j, t)).2
            (h.sameParam (j, t) ((deriv_curves_eq_zero_iff _ _).1 hj))
        transversal := transversal_iff.2 h.cross_ne
        no_triple := noTriple_iff.2 h.noTriple }

/-! ### Linear algebra in the plane -/

/-- A vector parallel to a nonzero vector is a multiple of it. -/
theorem exists_smul_eq_of_planeCross {v w : ℝ × ℝ} (hv : v ≠ 0) (h : Link.planeCross v w = 0) :
    ∃ c : ℝ, w = c • v := by
  rw [Link.planeCross, sub_eq_zero] at h
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
    refine ⟨w.2 / v.2, Prod.ext ?_ ?_⟩
    · rw [h1, zero_mul, eq_comm, mul_eq_zero, or_iff_right h2] at h
      simp [h, h1]
    · simp [h2]
  · refine ⟨w.1 / v.1, Prod.ext ?_ ?_⟩
    · simp [h1]
    · rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1]
      linarith

/-- The linear system of a tangency has only the zero solution exactly when the two branches
separate with nonzero speed and have different curvatures. -/
theorem tangency_iff {a b D α β : ℝ × ℝ} (hb : b ≠ 0) (hab : Link.planeCross a b = 0) (K : ℝ) :
    (∀ δ σ ρ : ℝ, δ • D + (σ • a - ρ • b) = 0 →
        δ * K + σ * Link.planeCross α b + ρ * Link.planeCross a β = 0 → δ = 0 ∧ σ = 0 ∧ ρ = 0) ↔
      Link.planeCross b D ≠ 0 ∧ ∀ c : ℝ, a = c • b → Link.planeCross b (α - c ^ 2 • β) ≠ 0 := by
  have hab' : Link.planeCross b a = 0 := by
    rw [Link.planeCross] at hab ⊢
    linarith
  have hcr : ∀ c : ℝ, Link.planeCross α b + c * Link.planeCross (c • b) β =
      -Link.planeCross b (α - c ^ 2 • β) := fun c => by
    simp only [Link.planeCross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_planeCross hb hab'
  constructor
  · intro h
    refine ⟨fun hD => ?_, fun c' hc' h0 => ?_⟩
    · obtain ⟨m, rfl⟩ := exists_smul_eq_of_planeCross hb hD
      set L := Link.planeCross α b + c * Link.planeCross (c • b) β with hL
      set M := K + m * Link.planeCross (c • b) β with hM
      by_cases hL0 : L = 0
      · have := (h 0 1 c (by module) (by linarith)).2.1
        exact one_ne_zero this
      · exact hL0 (h L (-M) (m * L - c * M) (by module) (by rw [hM, hL]; ring)).1
    · have h1 := hcr c'
      rw [h0, neg_zero] at h1
      have := (h 0 1 c' (by rw [hc']; module) (by rw [hc']; linarith)).2.1
      exact one_ne_zero this
  · rintro ⟨h1, h2⟩ δ σ ρ e1 e2
    have e3 : δ * Link.planeCross b D = 0 := by
      have e := congrArg (Link.planeCross b) e1
      simp only [Link.planeCross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at e ⊢
      linarith
    have hδ : δ = 0 := (mul_eq_zero.1 e3).resolve_right h1
    subst hδ
    have e4 : (σ * c - ρ) • b = 0 := by
      rw [← e1]
      module
    have hρ : ρ = σ * c := by linarith [(smul_eq_zero.1 e4).resolve_right hb]
    subst hρ
    have e5 : σ * (Link.planeCross α b + c * Link.planeCross (c • b) β) = 0 := by linarith
    rw [hcr] at e5
    have hσ : σ = 0 := (mul_eq_zero.1 e5).resolve_right (neg_ne_zero.2 (h2 c rfl))
    exact ⟨rfl, hσ, by rw [hσ, zero_mul]⟩

/-- The linear system of a triple point has only the zero solution exactly when the triple point
does not persist to first order. -/
theorem triple_iff {a b d p q r : ℝ × ℝ} (hab : Link.planeCross a b ≠ 0)
    (hbd : Link.planeCross b d ≠ 0) :
    (∀ δ σ ρ κ : ℝ, δ • (p - q) + (σ • a - ρ • b) = 0 → δ • (q - r) + (ρ • b - κ • d) = 0 →
        δ = 0 ∧ σ = 0 ∧ ρ = 0 ∧ κ = 0) ↔
      ¬ ∃ α β γ : ℝ, p + α • a = q + β • b ∧ p + α • a = r + γ • d := by
  have hind : ∀ {v w : ℝ × ℝ}, Link.planeCross v w ≠ 0 → ∀ x y : ℝ, x • v - y • w = 0 →
      x = 0 ∧ y = 0 := fun {v w} h x y e => by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
      Prod.snd_zero] at e1 e2
    rw [Link.planeCross] at h
    constructor
    · refine (mul_eq_zero.1 (?_ : x * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_right h
      linear_combination w.2 * e1 - w.1 * e2
    · refine (mul_eq_zero.1 (?_ : y * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_right h
      linear_combination v.2 * e1 - v.1 * e2
  constructor
  · rintro h ⟨α, β, γ, e1, e2⟩
    refine one_ne_zero (h 1 α β γ ?_ ?_).1
    · rw [one_smul, ← sub_eq_zero.2 e1]
      abel
    · rw [one_smul, ← sub_eq_zero.2 (e1.symm.trans e2)]
      abel
  · intro h δ σ ρ κ e1 e2
    have hδ : δ = 0 := by
      by_contra hδ
      refine h ⟨σ / δ, ρ / δ, κ / δ, ?_, ?_⟩
      · refine smul_right_injective _ hδ (sub_eq_zero.1 ?_)
        rw [← e1]
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ hδ]
        module
      · refine smul_right_injective _ hδ (sub_eq_zero.1 (Eq.trans ?_
          ((congrArg₂ (· + ·) e1 e2).trans (add_zero 0))))
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ hδ]
        module
    subst hδ
    rw [zero_smul, zero_add] at e1 e2
    exact ⟨rfl, (hind hab _ _ e1).1, hind hbd _ _ e2⟩

/-! ### Tangencies -/

/-- The derivative of the system `same image and parallel velocities`. -/
theorem fderiv_tangency (a b : Fin F.numComponents × ℝ) (δ σ ρ : ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ => (curves F x.1 a.1 x.2.1 - curves F x.1 b.1 x.2.2,
        planeDet (deriv (curves F x.1 a.1) x.2.1) (deriv (curves F x.1 b.1) x.2.2)))
        (u, 2 * π * a.2, 2 * π * b.2) (δ, 2 * π * σ, 2 * π * ρ) =
      (planeCoord (δ • (partialTime (F.plane a.1) (u, a.2) - partialTime (F.plane b.1) (u, b.2)) +
          (σ • partialParam (F.plane a.1) (u, a.2) - ρ • partialParam (F.plane b.1) (u, b.2))),
        (2 * π)⁻¹ * (2 * π)⁻¹ * (δ * (Link.planeCross (partialTime (partialParam (F.plane a.1))
          (u, a.2)) (partialParam (F.plane b.1) (u, b.2)) +
            Link.planeCross (partialParam (F.plane a.1) (u, a.2))
              (partialTime (partialParam (F.plane b.1)) (u, b.2))) +
          σ * Link.planeCross (partialParam (partialParam (F.plane a.1)) (u, a.2))
            (partialParam (F.plane b.1) (u, b.2)) +
          ρ * Link.planeCross (partialParam (F.plane a.1) (u, a.2))
            (partialParam (partialParam (F.plane b.1)) (u, b.2)))) := by
  set w : ℝ := (2 * π)⁻¹ with hw
  have hfun : (fun x : ℝ × ℝ × ℝ => (curves F x.1 a.1 x.2.1 - curves F x.1 b.1 x.2.2,
      planeDet (deriv (curves F x.1 a.1) x.2.1) (deriv (curves F x.1 b.1) x.2.2))) =
      fun x => (planeCoord (F.plane a.1 (x.1, w * x.2.1) - F.plane b.1 (x.1, w * x.2.2)),
        w * w * ((partialParam (F.plane a.1) (x.1, w * x.2.1)).1 *
          (partialParam (F.plane b.1) (x.1, w * x.2.2)).2 -
            (partialParam (F.plane a.1) (x.1, w * x.2.1)).2 *
              (partialParam (F.plane b.1) (x.1, w * x.2.2)).1)) := by
    funext x
    rw [deriv_curves, deriv_curves, planeDet_smul_planeCoord, curves, curves, map_sub]
    rfl
  let F₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let S₁ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := F₁.prod (w • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp S₁)
  let B : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := F₁.prod (w • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp S₁)
  set p : ℝ × ℝ × ℝ := (u, 2 * π * a.2, 2 * π * b.2) with hp
  have hA : A p = (u, a.2) := Prod.ext rfl (two_pi_inv_mul a.2)
  have hB : B p = (u, b.2) := Prod.ext rfl (two_pi_inv_mul b.2)
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
      (_ : ContDiff ℝ ∞ f) (T : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ),
      HasFDerivAt (fun x => f (T x)) ((fderiv ℝ f (T p)).comp T) p := fun hf T =>
    (hf.differentiable (by simp) _).hasFDerivAt.comp p T.hasFDerivAt
  have ha := F.contDiff_plane a.1
  have hb := F.contDiff_plane b.1
  have h1 := planeCoord.hasFDerivAt.comp p ((key ha A).fun_sub (key hb B))
  have ha' := key (contDiff_partialParam ha) A
  have hb' := key (contDiff_partialParam hb) B
  have h2 := ((ha'.fst.fun_mul hb'.snd).fun_sub (ha'.snd.fun_mul hb'.fst)).const_mul (w * w)
  rw [hfun]
  refine (congrArg (fun T => T (δ, 2 * π * σ, 2 * π * ρ)) (h1.prodMk h2).fderiv).trans ?_
  have hAv : A (δ, 2 * π * σ, 2 * π * ρ) = (δ, σ) := Prod.ext rfl (two_pi_inv_mul σ)
  have hBv : B (δ, 2 * π * σ, 2 * π * ρ) = (δ, ρ) := Prod.ext rfl (two_pi_inv_mul ρ)
  refine Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, sub_apply, hAv, hBv,
      hA, hB, fderiv_apply_eq]
    congr 1
    module
  · simp only [ContinuousLinearMap.prod_apply, smul_apply, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      hAv, hBv, hA, hB, fderiv_apply_eq, Link.planeCross, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd]
    ring

/-- A tangency of the projections is a tangency of the moving link. -/
theorem isTangencyTime_iff (a b : Fin F.numComponents × ℝ) :
    Diagram.IsTangencyTime (curves F) u a.1 b.1 (2 * π * a.2) (2 * π * b.2) ↔
      F.IsTangencyAt u a b := by
  have hinj := injective_iff_map_eq_zero (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
    (curves F x.1 a.1 x.2.1 - curves F x.1 b.1 x.2.2,
      planeDet (deriv (curves F x.1 a.1) x.2.1) (deriv (curves F x.1 b.1) x.2.2)))
      (u, 2 * π * a.2, 2 * π * b.2))
  have hlin : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
      (curves F x.1 a.1 x.2.1 - curves F x.1 b.1 x.2.2,
        planeDet (deriv (curves F x.1 a.1) x.2.1) (deriv (curves F x.1 b.1) x.2.2)))
        (u, 2 * π * a.2, 2 * π * b.2)) ↔ ∀ δ σ ρ : ℝ,
      δ • (partialTime (F.plane a.1) (u, a.2) - partialTime (F.plane b.1) (u, b.2)) +
        (σ • partialParam (F.plane a.1) (u, a.2) - ρ • partialParam (F.plane b.1) (u, b.2)) = 0 →
      δ * (Link.planeCross (partialTime (partialParam (F.plane a.1)) (u, a.2))
          (partialParam (F.plane b.1) (u, b.2)) + Link.planeCross (partialParam (F.plane a.1)
            (u, a.2)) (partialTime (partialParam (F.plane b.1)) (u, b.2))) +
        σ * Link.planeCross (partialParam (partialParam (F.plane a.1)) (u, a.2))
          (partialParam (F.plane b.1) (u, b.2)) +
        ρ * Link.planeCross (partialParam (F.plane a.1) (u, a.2))
          (partialParam (partialParam (F.plane b.1)) (u, b.2)) = 0 →
      δ = 0 ∧ σ = 0 ∧ ρ = 0 := by
    rw [hinj]
    constructor
    · intro h δ σ ρ e1 e2
      have h0 := h (δ, 2 * π * σ, 2 * π * ρ) (by
        rw [fderiv_tangency, e1, e2, map_zero, mul_zero]
        rfl)
      simp only [Prod.mk_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self,
        false_or] at h0
      exact h0
    · rintro h ⟨δ, σ, ρ⟩ h0
      obtain ⟨σ, rfl⟩ := exists_two_pi_mul σ
      obtain ⟨ρ, rfl⟩ := exists_two_pi_mul ρ
      rw [fderiv_tangency, Prod.mk_eq_zero, map_eq_zero_iff _ planeCoord_injective, mul_eq_zero,
        or_iff_right (by positivity)] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h δ σ ρ h0.1 h0.2
      simp
  have hw : (2 * π)⁻¹ * (2 * π)⁻¹ ≠ (0 : ℝ) := by positivity
  have hdet : ∀ p q : Fin F.numComponents × ℝ, planeDet (deriv (curves F u p.1) (2 * π * p.2))
      (deriv (curves F u q.1) (2 * π * q.2)) = 0 ↔ F.cross u p q = 0 := fun p q => by
    rw [planeDet_deriv_curves, mul_eq_zero, or_iff_right hw]
  constructor
  · intro h
    have him := immersed_iff.1 h.deriv_ne_zero
    have hab := (hdet a b).1 h.planeDet_eq_zero
    have ht := (tangency_iff (him b.1 b.2) hab _).1 (hlin.1 h.injective_fderiv)
    exact
      { immersed := him
        isMeeting := (isMeeting_iff a b).2 ⟨h.eq, h.not_sameParam⟩
        cross_eq_zero := hab
        sameParam := fun p q hpq h0 => by
          obtain ⟨h1, h2⟩ := (isMeeting_iff p q).1 hpq
          refine (h.sameParam_of_planeDet_eq_zero _ _ _ _ h1 h2 ((hdet p q).2 h0)).imp ?_ ?_
          · exact And.imp (sameParam_iff a p).1 (sameParam_iff b q).1
          · exact And.imp (sameParam_iff b p).1 (sameParam_iff a q).1
        curvature_ne := ht.2
        speed_ne := ht.1
        noTriple := noTriple_iff.1 h.no_triple }
  · intro h
    obtain ⟨h1, h2⟩ := (isMeeting_iff a b).1 h.isMeeting
    exact
      { not_sameParam := h2
        eq := h1
        planeDet_eq_zero := (hdet a b).2 h.cross_eq_zero
        injective_fderiv := hlin.2 ((tangency_iff (h.immersed b.1 b.2) h.cross_eq_zero _).2
          ⟨h.speed_ne, h.curvature_ne⟩)
        deriv_ne_zero := immersed_iff.2 h.immersed
        sameParam_of_planeDet_eq_zero := fun k l r r' e1 e2 e3 => by
          obtain ⟨r, rfl⟩ := exists_two_pi_mul r
          obtain ⟨r', rfl⟩ := exists_two_pi_mul r'
          refine (h.sameParam (k, r) (l, r') ((isMeeting_iff (k, r) (l, r')).2 ⟨e1, e2⟩)
            ((hdet (k, r) (l, r')).1 e3)).imp ?_ ?_
          · exact And.imp (sameParam_iff a (k, r)).2 (sameParam_iff b (l, r')).2
          · exact And.imp (sameParam_iff b (k, r)).2 (sameParam_iff a (l, r')).2
        no_triple := noTriple_iff.2 h.noTriple }

/-! ### Triple points -/

/-- The derivative of the system `the three images coincide`. -/
theorem fderiv_triple (a b d : Fin F.numComponents × ℝ) (δ σ ρ κ : ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ => (curves F x.1 a.1 x.2.1 - curves F x.1 b.1 x.2.2.1,
        curves F x.1 b.1 x.2.2.1 - curves F x.1 d.1 x.2.2.2))
        (u, 2 * π * a.2, 2 * π * b.2, 2 * π * d.2) (δ, 2 * π * σ, 2 * π * ρ, 2 * π * κ) =
      (planeCoord (δ • (partialTime (F.plane a.1) (u, a.2) - partialTime (F.plane b.1) (u, b.2)) +
          (σ • partialParam (F.plane a.1) (u, a.2) - ρ • partialParam (F.plane b.1) (u, b.2))),
        planeCoord (δ • (partialTime (F.plane b.1) (u, b.2) - partialTime (F.plane d.1) (u, d.2)) +
          (ρ • partialParam (F.plane b.1) (u, b.2) -
            κ • partialParam (F.plane d.1) (u, d.2)))) := by
  set w : ℝ := (2 * π)⁻¹ with hw
  let F₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let S₁ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  let S₂ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp S₁
  let A : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := F₁.prod (w • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp S₁)
  let B : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := F₁.prod (w • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp S₂)
  let D : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := F₁.prod (w • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp S₂)
  set p : ℝ × ℝ × ℝ × ℝ := (u, 2 * π * a.2, 2 * π * b.2, 2 * π * d.2) with hp
  have hA : A p = (u, a.2) := Prod.ext rfl (two_pi_inv_mul a.2)
  have hB : B p = (u, b.2) := Prod.ext rfl (two_pi_inv_mul b.2)
  have hD : D p = (u, d.2) := Prod.ext rfl (two_pi_inv_mul d.2)
  have key : ∀ (i : Fin F.numComponents) (T : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ),
      HasFDerivAt (fun x => planeCoord (F.plane i (T x)))
        (planeCoord.comp ((fderiv ℝ (F.plane i) (T p)).comp T)) p := fun i T =>
    planeCoord.hasFDerivAt.comp p
      (((F.contDiff_plane i).differentiable (by simp) _).hasFDerivAt.comp p T.hasFDerivAt)
  refine (congrArg (fun T => T (δ, 2 * π * σ, 2 * π * ρ, 2 * π * κ))
    (((key a.1 A).fun_sub (key b.1 B)).prodMk ((key b.1 B).fun_sub (key d.1 D))).fderiv).trans ?_
  have hAv : A (δ, 2 * π * σ, 2 * π * ρ, 2 * π * κ) = (δ, σ) := Prod.ext rfl (two_pi_inv_mul σ)
  have hBv : B (δ, 2 * π * σ, 2 * π * ρ, 2 * π * κ) = (δ, ρ) := Prod.ext rfl (two_pi_inv_mul ρ)
  have hDv : D (δ, 2 * π * σ, 2 * π * ρ, 2 * π * κ) = (δ, κ) := Prod.ext rfl (two_pi_inv_mul κ)
  refine Prod.ext ?_ ?_ <;>
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, sub_apply, hAv, hBv,
      hDv, hA, hB, hD, fderiv_apply_eq, ← map_sub]
    congr 1
    module

/-- A triple point of the projections, with its branches listed from the top to the bottom, is a
triple point of the moving link. -/
theorem isTripleTime_iff (a b d : Fin F.numComponents × ℝ) :
    Diagram.IsTripleTime (curves F) u a.1 b.1 d.1 (2 * π * a.2) (2 * π * b.2) (2 * π * d.2) ∧
      F.height b.1 (u, b.2) < F.height a.1 (u, a.2) ∧
      F.height d.1 (u, d.2) < F.height b.1 (u, b.2) ↔ F.IsTripleAt u a b d := by
  have hlin : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
      (curves F x.1 a.1 x.2.1 - curves F x.1 b.1 x.2.2.1,
        curves F x.1 b.1 x.2.2.1 - curves F x.1 d.1 x.2.2.2))
        (u, 2 * π * a.2, 2 * π * b.2, 2 * π * d.2)) ↔ ∀ δ σ ρ κ : ℝ,
      δ • (partialTime (F.plane a.1) (u, a.2) - partialTime (F.plane b.1) (u, b.2)) +
        (σ • partialParam (F.plane a.1) (u, a.2) - ρ • partialParam (F.plane b.1) (u, b.2)) = 0 →
      δ • (partialTime (F.plane b.1) (u, b.2) - partialTime (F.plane d.1) (u, d.2)) +
        (ρ • partialParam (F.plane b.1) (u, b.2) - κ • partialParam (F.plane d.1) (u, d.2)) = 0 →
      δ = 0 ∧ σ = 0 ∧ ρ = 0 ∧ κ = 0 := by
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h δ σ ρ κ e1 e2
      have h0 := h (δ, 2 * π * σ, 2 * π * ρ, 2 * π * κ) (by
        rw [fderiv_triple, e1, e2, map_zero]
        rfl)
      simp only [Prod.mk_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self,
        false_or] at h0
      exact h0
    · rintro h ⟨δ, σ, ρ, κ⟩ h0
      obtain ⟨σ, rfl⟩ := exists_two_pi_mul σ
      obtain ⟨ρ, rfl⟩ := exists_two_pi_mul ρ
      obtain ⟨κ, rfl⟩ := exists_two_pi_mul κ
      rw [fderiv_triple, Prod.mk_eq_zero, map_eq_zero_iff _ planeCoord_injective,
        map_eq_zero_iff _ planeCoord_injective] at h0
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h δ σ ρ κ h0.1 h0.2
      simp
  constructor
  · rintro ⟨h, h1, h2⟩
    have him := immersed_iff.1 h.deriv_ne_zero
    have hcr := transversal_iff.1 h.transversal
    have hab := (isMeeting_iff a b).2 ⟨h.eq₁₂, h.not_sameParam₁₂⟩
    have had := (isMeeting_iff a d).2 ⟨h.eq₁₂.trans h.eq₂₃, h.not_sameParam₁₃⟩
    have hbd := (isMeeting_iff b d).2 ⟨h.eq₂₃, h.not_sameParam₂₃⟩
    have hall : ∀ p : Fin F.numComponents × ℝ,
        curves F u p.1 (2 * π * p.2) = curves F u a.1 (2 * π * a.2) →
        SameParam a p ∨ SameParam b p ∨ SameParam d p := fun p hp =>
      (h.sameParam_of_eq _ _ hp).imp (sameParam_iff a p).1
        (Or.imp (sameParam_iff b p).1 (sameParam_iff d p).1)
    exact
      { immersed := him
        cross_ne := hcr
        isMeeting_top_middle := hab
        isMeeting_top_bottom := had
        isMeeting_middle_bottom := hbd
        middle_lt_top := h1
        bottom_lt_middle := h2
        sameParam := fun p q r hpq hpr hqr => by
          obtain ⟨e1, n1⟩ := (isMeeting_iff q p).1 hpq.symm
          obtain ⟨e2, n2⟩ := (isMeeting_iff p r).1 hpr
          exact hall p (e1.symm.trans (h.eq_of_triple _ _ _ _ _ _ e1 e2 n1 n2
            fun h' => hqr ((sameParam_iff q r).1 h')))
        sameParam_of_isMeeting := fun q hq =>
          (hall q ((isMeeting_iff a q).1 hq).1.symm).resolve_left hq.2
        speed_ne := (triple_iff (hcr _ _ hab) (hcr _ _ hbd)).1 (hlin.1 h.injective_fderiv) }
  · intro h
    obtain ⟨e1, n1⟩ := (isMeeting_iff a b).1 h.isMeeting_top_middle
    obtain ⟨e2, n2⟩ := (isMeeting_iff b d).1 h.isMeeting_middle_bottom
    refine ⟨?_, h.middle_lt_top, h.bottom_lt_middle⟩
    exact
      { not_sameParam₁₂ := n1
        not_sameParam₁₃ := ((isMeeting_iff a d).1 h.isMeeting_top_bottom).2
        not_sameParam₂₃ := n2
        eq₁₂ := e1
        eq₂₃ := e2
        injective_fderiv := hlin.2 ((triple_iff (h.cross_ne _ _ h.isMeeting_top_middle)
          (h.cross_ne _ _ h.isMeeting_middle_bottom)).2 h.speed_ne)
        deriv_ne_zero := immersed_iff.2 h.immersed
        transversal := transversal_iff.2 h.cross_ne
        sameParam_of_eq := fun l q hq => by
          obtain ⟨q, rfl⟩ := exists_two_pi_mul q
          by_cases hs : Diagram.SameParam a.1 l (2 * π * a.2) (2 * π * q)
          · exact .inl hs
          · exact .inr ((h.sameParam_of_isMeeting (l, q)
              ((isMeeting_iff a (l, q)).2 ⟨hq.symm, hs⟩)).imp (sameParam_iff b (l, q)).2
                (sameParam_iff d (l, q)).2)
        eq_of_triple := fun l m o q q' q'' e3 e4 n3 n4 n5 => by
          obtain ⟨q, rfl⟩ := exists_two_pi_mul q
          obtain ⟨q', rfl⟩ := exists_two_pi_mul q'
          obtain ⟨q'', rfl⟩ := exists_two_pi_mul q''
          have m1 := (isMeeting_iff (l, q) (m, q')).2 ⟨e3, n3⟩
          have m2 := (isMeeting_iff (l, q) (o, q'')).2 ⟨e3.trans e4, n5⟩
          refine (curves_eq_iff (l, q) a).2 ?_
          rcases h.sameParam (l, q) (m, q') (o, q'') m1 m2
            (fun h' => n4 ((sameParam_iff (m, q') (o, q'')).2 h')) with h' | h' | h'
          · exact plane_eq_of_sameParam h' u
          · exact (plane_eq_of_sameParam h' u).trans h.isMeeting_top_middle.1.symm
          · exact (plane_eq_of_sameParam h' u).trans h.isMeeting_top_bottom.1.symm }

/-- The branches through a triple point can be listed from the top to the bottom. -/
theorem exists_isTripleTime_iff (hu : u ∈ Icc (0 : ℝ) 1) :
    (∃ i j k s t r, Diagram.IsTripleTime (curves F) u i j k s t r) ↔
      ∃ a b d, F.IsTripleAt u a b d := by
  constructor
  · rintro ⟨i, j, k, s, t, r, h⟩
    obtain ⟨s, rfl⟩ := exists_two_pi_mul s
    obtain ⟨t, rfl⟩ := exists_two_pi_mul t
    obtain ⟨r, rfl⟩ := exists_two_pi_mul r
    have h12 := height_ne_of_isMeeting hu
      ((isMeeting_iff (i, s) (j, t)).2 ⟨h.eq₁₂, h.not_sameParam₁₂⟩)
    have h23 := height_ne_of_isMeeting hu
      ((isMeeting_iff (j, t) (k, r)).2 ⟨h.eq₂₃, h.not_sameParam₂₃⟩)
    have h13 := height_ne_of_isMeeting hu
      ((isMeeting_iff (i, s) (k, r)).2 ⟨h.eq₁₂.trans h.eq₂₃, h.not_sameParam₁₃⟩)
    rcases lt_or_gt_of_ne h12 with h1 | h1 <;> rcases lt_or_gt_of_ne h23 with h2 | h2 <;>
      rcases lt_or_gt_of_ne h13 with h3 | h3
    · exact ⟨_, _, _, (isTripleTime_iff (k, r) (j, t) (i, s)).1
        ⟨h.swap₁₂.swap₂₃.swap₁₂, h2, h1⟩⟩
    · linarith
    · exact ⟨_, _, _, (isTripleTime_iff (j, t) (k, r) (i, s)).1 ⟨h.swap₁₂.swap₂₃, h2, h3⟩⟩
    · exact ⟨_, _, _, (isTripleTime_iff (j, t) (i, s) (k, r)).1 ⟨h.swap₁₂, h1, h3⟩⟩
    · exact ⟨_, _, _, (isTripleTime_iff (k, r) (i, s) (j, t)).1 ⟨h.swap₂₃.swap₁₂, h3, h1⟩⟩
    · exact ⟨_, _, _, (isTripleTime_iff (i, s) (k, r) (j, t)).1 ⟨h.swap₂₃, h3, h2⟩⟩
    · linarith
    · exact ⟨_, _, _, (isTripleTime_iff (i, s) (j, t) (k, r)).1 ⟨h, h1, h2⟩⟩
  · rintro ⟨a, b, d, h⟩
    exact ⟨_, _, _, _, _, _, ((isTripleTime_iff a b d).2 h).1⟩

/-! ### The official predicates -/

/-- The projections have period `2π`. -/
theorem periodic_curves (i : Fin F.numComponents) : Function.Periodic (curves F u i) (2 * π) :=
  fun t => by
    rw [curves, mul_add, inv_mul_cancel₀ (by positivity), F.periodic_plane]
    rfl

variable (F) in
/-- The projections of a moving link are a smooth family at all times. -/
theorem isSmoothOn_curves (U : Set ℝ) : PlaneHomotopy.IsSmoothOn (curves F) U := fun i =>
  ⟨(planeCoord.contDiff.comp ((F.contDiff_plane i).comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))).contDiffOn,
    fun _ _ => periodic_curves i⟩

/-- A moving link has a cusp at a time exactly when its projections have one. -/
theorem isCuspAt_iff : PlaneHomotopy.IsCuspAt (curves F) u ↔ ∃ x, F.IsCuspAt u x := by
  rw [PlaneHomotopy.IsCuspAt, and_iff_right ⟨univ, Filter.univ_mem, isSmoothOn_curves F _⟩]
  constructor
  · rintro ⟨i, t, h⟩
    obtain ⟨t, rfl⟩ := exists_two_pi_mul t
    exact ⟨(i, t), (isCuspTime_iff (i, t)).1 h⟩
  · rintro ⟨x, h⟩
    exact ⟨_, _, (isCuspTime_iff x).2 h⟩

/-- A moving link has a tangency at a time exactly when its projections have one. -/
theorem isTangencyAt_iff :
    PlaneHomotopy.IsTangencyAt (curves F) u ↔ ∃ a b, F.IsTangencyAt u a b := by
  rw [PlaneHomotopy.IsTangencyAt, and_iff_right ⟨univ, Filter.univ_mem, isSmoothOn_curves F _⟩]
  constructor
  · rintro ⟨i, j, s, t, h⟩
    obtain ⟨s, rfl⟩ := exists_two_pi_mul s
    obtain ⟨t, rfl⟩ := exists_two_pi_mul t
    exact ⟨(i, s), (j, t), (isTangencyTime_iff (i, s) (j, t)).1 h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨_, _, _, _, (isTangencyTime_iff a b).2 h⟩

/-- A moving link has a triple point at a time between `0` and `1` exactly when its projections
have one. -/
theorem isTripleAt_iff (hu : u ∈ Icc (0 : ℝ) 1) :
    PlaneHomotopy.IsTripleAt (curves F) u ↔ ∃ a b d, F.IsTripleAt u a b d := by
  rw [PlaneHomotopy.IsTripleAt, and_iff_right ⟨univ, Filter.univ_mem, isSmoothOn_curves F _⟩]
  exact exists_isTripleTime_iff hu

/-- The link at a time between `0` and `1` is in general position exactly when its projection is. -/
theorem isGeneric_link_iff (hu : u ∈ Icc (0 : ℝ) 1) :
    (F.link hu).IsGeneric ↔ Reidemeister.IsGeneric (2 * π) (curves F u) := by
  constructor
  · intro h
    have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hs : ∀ p : Fin F.numComponents × ℝ, SameParam (p.1, Int.fract p.2) p := fun p =>
      (F.link hu).sameParam_fract' p
    have h3 : F.HasNoTriple u := fun p q r hpq hpr => by
      have m1 := hpq.congr (hs p).symm (hs q).symm
      have m2 := hpr.congr (hs p).symm (hs r).symm
      rcases h.double (p.1, Int.fract p.2) (q.1, Int.fract q.2) (r.1, Int.fract r.2) (hI _) (hI _)
        (hI _) ((link_shadow_eq_iff hu _ _).2 m1.1) ((link_shadow_eq_iff hu _ _).2 m2.1)
        with e | e | e
      · exact absurd (e ▸ ⟨rfl, 0, by simp⟩) m1.2
      · exact absurd (e ▸ ⟨rfl, 0, by simp⟩) m2.2
      · exact (hs q).symm.trans (e ▸ hs r)
    exact
      { period_pos := by positivity
        contDiff := fun i => ((planeCoord.contDiff.comp ((F.contDiff_plane i).comp
          (contDiff_const.prodMk (contDiff_const.mul contDiff_id)))).of_le (by simp))
        periodic := periodic_curves
        deriv_ne_zero := immersed_iff.2 fun i t => (deriv_link_shadow hu i t) ▸ h.immersed i t
        transversal := fun i j s t hc =>
          transversal_iff.2 (cross_ne_zero_of_isGeneric h) i j s t hc.1 hc.2
        no_triple := noTriple_iff.2 h3 }
  · intro h
    exact isGeneric_link_of_hasNoTriple hu (immersed_iff.1 h.deriv_ne_zero)
      (transversal_iff.1 fun i j s t e n => h.transversal i j s t ⟨e, n⟩)
      (noTriple_iff.1 h.no_triple)

/-- A moving link is in general position exactly when its projections are. -/
theorem isInGeneralPosition_iff :
    PlaneHomotopy.IsInGeneralPosition (curves F) ↔ F.IsInGeneralPosition := by
  rw [PlaneHomotopy.IsInGeneralPosition, and_iff_right (isSmoothOn_curves F _)]
  refine forall₂_congr fun u hu => ?_
  rw [isGeneric_link_iff, isCuspAt_iff, isTangencyAt_iff, isTripleAt_iff hu]

end Published3.Links.MovingLink
