import Canon.Lemmas.GaussDiagram.Long.Cusp
import Canon.Lemmas.GaussDiagram.Long.Isotopy
import Canon.Lemmas.Links.Proofs.PlaneCurve.Window
import Canon.Published.PlaneCurve.Events

/-!
# Cusp events on an interval and on the line

For a smooth family `F` of space curves, `LongLine.IsCuspEvent F a b e t₀` says that the shadow of
the curve of the time `e` has, on the interval `[a, b]`, one versally unfolded cusp, at the
parameter `t₀`, and is otherwise generic. `Published.PlaneCurve.IsCuspEvent` says this for a family
of plane curves that are parametrised by the line. The two agree: the second notion is applied to
the shadow on a small open interval around `[a, b]`, parametrised by the line.

## Main results

* `Published.Links.PlaneCurve.isCuspEvent_comp_iff`: the agreement, for every interval.
* `Published.Links.PlaneCurve.isCuspEvent_longLine_iff`: the same with the parameter of the cusp.
* `Published.Links.PlaneCurve.isCuspEvent_iff`: the case of curves whose shadow has all its double
  points and all zeros of its velocity inside the interval.
* `Published.Links.PlaneCurve.exists_forall_isCuspEvent_iff`: the case of long knots.
-/

open Set
open scoped ContDiff
open LongLine (shadow contDiff_shadow)
open Diagram (planeDet)

namespace Published.Links.PlaneCurve

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e : ℝ} {φ : ℝ → ℝ}

/-- The second and the third derivative of a curve composed with a change of parameter, at a zero of
the velocity. -/
theorem iterate_deriv_comp {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (h0 : deriv f (φ t) = 0) :
    deriv^[2] (f ∘ φ) t = deriv φ t ^ 2 • iteratedDeriv 2 f (φ t) ∧
      deriv^[3] (f ∘ φ) t = deriv φ t ^ 3 • iteratedDeriv 3 f (φ t) +
        (3 * deriv φ t * deriv (deriv φ) t) • iteratedDeriv 2 f (φ t) := by
  have hf1 : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := hf1.deriv'
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hφ2 : ContDiff ℝ ∞ (deriv (deriv φ)) := hφ1.deriv'
  have df {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g) (x : ℝ) :
      HasDerivAt (fun y => g (φ y)) (deriv φ x • deriv g (φ x)) x :=
    HasDerivAt.scomp x (hg.differentiable (by simp) _).hasDerivAt
      (hφ.differentiable (by simp) x).hasDerivAt
  have dφ {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ) : HasDerivAt g (deriv g x) x :=
    (hg.differentiable (by simp) x).hasDerivAt
  have e2 := deriv_deriv_comp hf hφ
  have e3 := (((dφ hφ1 t).smul ((dφ hφ1 t).smul (df hf2 t))).add
    ((dφ hφ2 t).smul (df hf1 t))).deriv
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
  constructor
  · change deriv (deriv (f ∘ φ)) t = deriv φ t ^ 2 • deriv (deriv f) (φ t)
    simp only [e2, h0, smul_zero, add_zero, smul_smul, sq]
  · change deriv (deriv (deriv (f ∘ φ))) t = deriv φ t ^ 3 • deriv (deriv (deriv f)) (φ t) +
      (3 * deriv φ t * deriv (deriv φ) t) • deriv (deriv f) (φ t)
    rw [e2]
    refine e3.trans ?_
    rw [h0, Pi.smul_apply']
    module

/-- **Cusp events on an interval and on the line.** Let the space curve of the time `e` be injective
on `[a, b]`, and let `φ` parametrise by the line a small open interval around `[a, b]`, in which the
shadow has no further double points and no further zeros of the velocity. Then the shadow,
parametrised by `φ`, has a cusp event `Published.PlaneCurve.IsCuspEvent` exactly when the family has
a cusp event `LongLine.IsCuspEvent` on `[a, b]`, at some parameter. -/
theorem isCuspEvent_comp_iff (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hinj : InjOn (F e) (Icc a b)) (h : IsWindow F a b e φ) :
    PlaneCurve.IsCuspEvent (fun u t => shadow F u (φ t)) e ↔
      ∃ t₀, LongLine.IsCuspEvent F a b e t₀ := by
  have hd0 (t : ℝ) : deriv (fun t => shadow F e (φ t)) t = 0 ↔ deriv (shadow F e) (φ t) = 0 := by
    rw [h.deriv_comp hF, smul_eq_zero, or_iff_right (h.deriv_pos t).ne']
  have hcusp {t : ℝ} (h0 : deriv (shadow F e) (φ t) = 0) :
      (LinearIndependent ℝ ![deriv^[2] (fun t => shadow F e (φ t)) t,
        deriv^[3] (fun t => shadow F e (φ t)) t] ↔
        planeDet (iteratedDeriv 2 (shadow F e) (φ t)) (iteratedDeriv 3 (shadow F e) (φ t)) ≠ 0) ∧
      (LinearIndependent ℝ ![deriv^[2] (fun t => shadow F e (φ t)) t,
        deriv (fun u => deriv (fun t => shadow F u (φ t)) t) e] ↔
        planeDet (deriv (fun u => deriv (shadow F u) (φ t)) e)
          (iteratedDeriv 2 (shadow F e) (φ t)) ≠ 0) := by
    obtain ⟨h2, h3⟩ := iterate_deriv_comp (contDiff_shadow_apply hF e) h.contDiff h0
    have hp := (h.deriv_pos t).ne'
    have h4 : deriv (fun u => deriv (fun t => shadow F u (φ t)) t) e =
        deriv φ t • deriv (fun u => deriv (shadow F u) (φ t)) e := by
      simp_rw [h.deriv_comp hF]
      exact deriv_fun_const_smul_field _ _
    change deriv^[2] (fun t => shadow F e (φ t)) t = _ at h2
    change deriv^[3] (fun t => shadow F e (φ t)) t = _ at h3
    rw [h2, h3, h4, linearIndependent_iff_planeDet_ne_zero, linearIndependent_iff_planeDet_ne_zero]
    constructor
    · have h5 : planeDet (deriv φ t ^ 2 • iteratedDeriv 2 (shadow F e) (φ t))
          (deriv φ t ^ 3 • iteratedDeriv 3 (shadow F e) (φ t) +
            (3 * deriv φ t * deriv (deriv φ) t) • iteratedDeriv 2 (shadow F e) (φ t)) =
          deriv φ t ^ 5 *
            planeDet (iteratedDeriv 2 (shadow F e) (φ t)) (iteratedDeriv 3 (shadow F e) (φ t)) := by
        simp only [planeDet, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        ring
      rw [h5, mul_ne_zero_iff, and_iff_right (pow_ne_zero 5 hp)]
    · have h5 : planeDet (deriv φ t ^ 2 • iteratedDeriv 2 (shadow F e) (φ t))
          (deriv φ t • deriv (fun u => deriv (shadow F u) (φ t)) e) = -deriv φ t ^ 3 *
            planeDet (deriv (fun u => deriv (shadow F u) (φ t)) e)
              (iteratedDeriv 2 (shadow F e) (φ t)) := by
        simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h5, mul_ne_zero_iff, and_iff_right (neg_ne_zero.2 (pow_ne_zero 3 hp))]
  constructor
  · rintro ⟨-, htr, htriple, t, ht, hc, hc'⟩
    have h0 : deriv (shadow F e) (φ t) = 0 := (hd0 t).1 ((ht t).2 rfl)
    refine ⟨φ t, ⟨hinj, fun s hs s' hs' h1 => ?_⟩,
      Ioo_subset_Icc_self (h.mem_Ioo_of_deriv_eq_zero h0), h0, (hcusp h0).2.1 hc',
      (hcusp h0).1.1 hc, fun s hs h1 => ?_, (h.forall_linearIndependent_iff hF hinj).1 htr,
      h.forall_eq_or_iff.1 htriple⟩
    · obtain ⟨s, rfl⟩ := h.exists_eq hs
      obtain ⟨s', rfl⟩ := h.exists_eq hs'
      exact h.interior s s' h1
    · obtain ⟨s, rfl⟩ := h.exists_eq hs
      rw [(ht s).1 ((hd0 s).2 h1)]
  · rintro ⟨t₀, hp, hmem, h0, htime, hcu, huniq, htr, htriple⟩
    obtain ⟨t, rfl⟩ := h.exists_eq hmem
    refine ⟨h.contDiff_comp hF, (h.forall_linearIndependent_iff hF hinj).2 htr,
      h.forall_eq_or_iff.2 htriple, t, fun s => ⟨fun hs => ?_, ?_⟩, (hcusp h0).1.2 hcu,
      (hcusp h0).2.2 htime⟩
    · have hs' := (hd0 s).1 hs
      exact h.injective (huniq _ (Ioo_subset_Icc_self (h.mem_Ioo_of_deriv_eq_zero hs')) hs')
    · rintro rfl
      exact (hd0 s).2 h0

/-- The same for a given parameter: this is the only zero of the velocity on `[a, b]`. -/
theorem isCuspEvent_longLine_iff (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hinj : InjOn (F e) (Icc a b)) (h : IsWindow F a b e φ) {t₀ : ℝ} :
    LongLine.IsCuspEvent F a b e t₀ ↔ t₀ ∈ Icc a b ∧ deriv (shadow F e) t₀ = 0 ∧
      PlaneCurve.IsCuspEvent (fun u t => shadow F u (φ t)) e := by
  rw [isCuspEvent_comp_iff hF hinj h]
  refine ⟨fun h0 => ⟨h0.mem, h0.deriv_eq_zero, _, h0⟩, ?_⟩
  rintro ⟨hm, h0, t, ht⟩
  rwa [ht.eq_of_deriv t₀ hm h0]

/-- If the space curve of the time `e` is injective on `[a, b]` and its shadow has all its double
points and all zeros of its velocity between `a` and `b`, the shadow has a cusp event
`Published.PlaneCurve.IsCuspEvent` exactly when the family has a cusp event `LongLine.IsCuspEvent`
on `[a, b]`. -/
theorem isCuspEvent_iff (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hinj : InjOn (F e) (Icc a b))
    (h : ∀ s t, dslope (shadow F e) s t = 0 → s ∈ Ioo a b ∧ t ∈ Ioo a b) :
    PlaneCurve.IsCuspEvent (shadow F) e ↔ ∃ t₀, LongLine.IsCuspEvent F a b e t₀ :=
  isCuspEvent_comp_iff hF hinj (isWindow_id h)

/-- **Cusp events of long knots.** For an isotopy of long knots there is an interval of parameters
such that, at every time of the isotopy, the cusp events `Published.PlaneCurve.IsCuspEvent` of the
projections are the cusp events `LongLine.IsCuspEvent` on this interval. -/
theorem exists_forall_isCuspEvent_iff {F : ℝ → Knot.LongKnot}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {R : ℝ}
    (hR : ∀ u t, R ≤ |t| → F u t = Knot.LongKnot.line t) :
    ∃ M : ℝ, ∀ e ∈ Icc (0 : ℝ) 1, PlaneCurve.IsCuspEvent (fun u => (F u).proj) e ↔
      ∃ t₀, LongLine.IsCuspEvent (fun u => F u) (-M) M e t₀ := by
  obtain ⟨M, -, hM⟩ := Knot.LongKnot.exists_bound hF hR
  refine ⟨M, fun e he => isCuspEvent_iff hF (F e).injective'.injOn fun s t h0 => ?_⟩
  rcases eq_or_ne s t with rfl | hst
  · have h := abs_lt.1 ((hM e he).2 s ((dslope_same _ _).symm.trans h0))
    exact ⟨h, h⟩
  · have h := (LongLine.dslope_eq_zero_iff_of_ne hst).1 h0
    exact ⟨abs_lt.1 ((hM e he).1 s t hst h), abs_lt.1 ((hM e he).1 t s hst.symm h.symm)⟩

end Published.Links.PlaneCurve
