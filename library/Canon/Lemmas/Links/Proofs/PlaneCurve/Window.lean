import Canon.Lemmas.GaussDiagram.Long.Local
import Canon.Lemmas.Links.PlaneCurve.PolynomialCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Curves on an interval as curves on the line

Let `F` be a family of space curves with the vertical projection `LongLine.shadow F`. Some notions
look at the curve of a time `e` on an interval `[a, b]` only, where its shadow has no double point
and no zero of the velocity at the ends (`LongLine.IsProperTime`). To compare them with notions for
curves that are parametrised by the whole line, one parametrises by the line an open interval around
`[a, b]` that is so small that the shadow has no further double points and no further zeros of the
velocity there.

## Main definitions

* `Published.Links.PlaneCurve.IsWindow F a b e φ`: the function `φ` is such a parametrisation.

## Main results

* `Published.Links.PlaneCurve.isWindow_id`: if the whole curve has its double points and the zeros
  of the velocity inside the interval, as a long knot has, the identity is such a parametrisation.
* `Published.Links.PlaneCurve.exists_isWindow`: there is always one.
* `Published.Links.PlaneCurve.IsWindow.forall_linearIndependent_iff`,
  `Published.Links.PlaneCurve.IsWindow.forall_eq_or_iff`: the curve on the line has only transverse
  double points, or no triple points, exactly when this holds on the interval.
-/

open Set Filter Topology
open scoped ContDiff
open LongLine (shadow crossAt IsProperTime contDiff_shadow dslope_eq_zero_iff_of_ne)
open Diagram (planeDet)

namespace Published.Links.PlaneCurve

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e : ℝ} {φ : ℝ → ℝ}

/-- The smooth function `φ` parametrises by the line an open interval which contains `[a, b]` and in
which all pairs of parameters with the same image under the shadow of the time `e`, and all zeros of
its velocity, lie between `a` and `b`. -/
structure IsWindow (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b e : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The parametrisation is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The parametrisation has positive speed. -/
  deriv_pos : ∀ t, 0 < deriv φ t
  /-- The interval is covered. -/
  subset_range : Icc a b ⊆ range φ
  /-- The defects of the shadow lie inside the interval. -/
  interior : ∀ s t, dslope (shadow F e) (φ s) (φ t) = 0 → φ s ∈ Ioo a b ∧ φ t ∈ Ioo a b

/-- If all double points of the shadow and all zeros of its velocity lie between `a` and `b`, the
identity parametrises a window. -/
theorem isWindow_id (h : ∀ s t, dslope (shadow F e) s t = 0 → s ∈ Ioo a b ∧ t ∈ Ioo a b) :
    IsWindow F a b e id :=
  ⟨contDiff_id, fun t => by simp, fun x _ => ⟨x, rfl⟩, h⟩

/-- **Every interval without defects at its ends has a window.** -/
theorem exists_isWindow (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) (hab : a ≤ b)
    (hp : IsProperTime F a b e) : ∃ φ, IsWindow F a b e φ := by
  have hc : Continuous fun z : ℝ × ℝ => dslope (shadow F e) z.1 z.2 :=
    (Reidemeister.continuous_dslope_of_contDiff
      ((contDiff_shadow hF).of_le (m := 1) (by simp))).comp
        (by fun_prop : Continuous fun z : ℝ × ℝ => (e, z.1, z.2))
  let U : Set (ℝ × ℝ) := {z | dslope (shadow F e) z.1 z.2 ≠ 0} ∪ Ioo a b ×ˢ Ioo a b
  have hU : IsOpen U := (isOpen_ne_fun hc continuous_const).union (isOpen_Ioo.prod isOpen_Ioo)
  have hsub : Icc a b ×ˢ Icc a b ⊆ U := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    by_cases h0 : dslope (shadow F e) s t = 0
    · exact Or.inr (hp.interior s hs t ht h0)
    · exact Or.inl h0
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.prod isCompact_Icc).exists_thickening_subset_open hU hsub
  have hnear : ∀ s t, s ∈ Ioo (a - δ) (b + δ) → t ∈ Ioo (a - δ) (b + δ) →
      dslope (shadow F e) s t = 0 → s ∈ Ioo a b ∧ t ∈ Ioo a b := by
    intro s t hs ht h0
    have hclamp : ∀ x ∈ Ioo (a - δ) (b + δ), ∃ y ∈ Icc a b, |x - y| < δ := by
      intro x hx
      refine ⟨max a (min b x), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ?_⟩
      rcases le_total x a with h1 | h1
      · rw [min_eq_right (h1.trans hab), max_eq_left h1, abs_lt]
        constructor <;> linarith [hx.1]
      · rcases le_total x b with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
          exact hδ
        · rw [min_eq_left h2, max_eq_right hab, abs_lt]
          constructor <;> linarith [hx.2]
    obtain ⟨s', hs', hss⟩ := hclamp s hs
    obtain ⟨t', ht', htt⟩ := hclamp t ht
    have hmem : (s, t) ∈ Metric.thickening δ (Icc a b ×ˢ Icc a b) := by
      refine Metric.mem_thickening_iff.2 ⟨(s', t'), ⟨hs', ht'⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hss, htt⟩
    exact (hthick hmem).resolve_left fun h => h h0
  let m : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 2 + δ
  have hr : 0 < r := by
    have : 0 ≤ (b - a) / 2 := by linarith
    positivity
  have hπ := Real.pi_pos
  let φ : ℝ → ℝ := fun t => m + r * (2 / Real.pi) * Real.arctan t
  have hφ : ∀ t, φ t ∈ Ioo (a - δ) (b + δ) := by
    intro t
    have h1 := Real.arctan_lt_pi_div_two t
    have h2 := Real.neg_pi_div_two_lt_arctan t
    have h3 : r * (2 / Real.pi) * Real.arctan t < r := by
      calc r * (2 / Real.pi) * Real.arctan t < r * (2 / Real.pi) * (Real.pi / 2) := by gcongr
        _ = r := by field_simp
    have h4 : -r < r * (2 / Real.pi) * Real.arctan t := by
      calc -r = r * (2 / Real.pi) * (-(Real.pi / 2)) := by field_simp
        _ < r * (2 / Real.pi) * Real.arctan t := by gcongr
    simp only [φ, m, r] at h3 h4 ⊢
    constructor <;> linarith
  refine ⟨φ, ?_, fun t => ?_, fun x hx => ?_, fun s t => hnear _ _ (hφ s) (hφ t)⟩
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  · have h1 : HasDerivAt φ (r * (2 / Real.pi) * (1 / (1 + t ^ 2))) t :=
      ((Real.hasDerivAt_arctan t).const_mul _).const_add _
    rw [h1.deriv]
    positivity
  · refine ⟨Real.tan ((x - m) * (Real.pi / 2) / r), ?_⟩
    have h1 : |x - m| < r := by
      rw [abs_lt]
      simp only [m, r]
      constructor <;> linarith [hx.1, hx.2]
    rw [abs_lt] at h1
    have h2 : Real.arctan (Real.tan ((x - m) * (Real.pi / 2) / r)) =
        (x - m) * (Real.pi / 2) / r := by
      refine Real.arctan_tan ?_ ?_
      · rw [lt_div_iff₀ hr]
        nlinarith [h1.1]
      · rw [div_lt_iff₀ hr]
        nlinarith [h1.2]
    simp only [φ, h2]
    field_simp
    ring

/-- Two vectors of the plane are linearly independent exactly when `Diagram.planeDet` does not
vanish on them. -/
theorem linearIndependent_iff_planeDet_ne_zero {x y : EuclideanSpace ℝ (Fin 2)} :
    LinearIndependent ℝ ![x, y] ↔ planeDet x y ≠ 0 :=
  Published.PlaneCurve.linearIndependent_iff_det_ne_zero

/-- The linear independence of two vectors does not change when they are multiplied by nonzero
numbers. -/
theorem linearIndependent_smul_smul_iff {x y : EuclideanSpace ℝ (Fin 2)} {p q : ℝ} (hp : p ≠ 0)
    (hq : q ≠ 0) : LinearIndependent ℝ ![p • x, q • y] ↔ LinearIndependent ℝ ![x, y] := by
  rw [linearIndependent_iff_planeDet_ne_zero, linearIndependent_iff_planeDet_ne_zero]
  have h : planeDet (p • x) (q • y) = p * q * planeDet x y := by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, mul_ne_zero_iff, and_iff_right (mul_ne_zero hp hq)]

/-- The second derivative of a curve composed with a change of parameter. -/
theorem deriv_deriv_comp {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) : deriv (deriv (f ∘ φ)) = fun t =>
      deriv φ t • deriv φ t • deriv (deriv f) (φ t) + deriv (deriv φ) t • deriv f (φ t) := by
  have df {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
      HasDerivAt (fun y => g (φ y)) (deriv φ t • deriv g (φ t)) t :=
    HasDerivAt.scomp t (hg.differentiable (by simp) _).hasDerivAt
      (hφ.differentiable (by simp) t).hasDerivAt
  have e1 : deriv (f ∘ φ) = fun t => deriv φ t • deriv f (φ t) := funext fun t => (df hf t).deriv
  have dφ (t : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
    ((contDiff_infty_iff_deriv.1 hφ).2.differentiable (by simp) t).hasDerivAt
  rw [e1]
  exact funext fun t => ((dφ t).smul (df hf.deriv' t)).deriv

/-- The shadow of one time is smooth. -/
theorem contDiff_shadow_apply (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) (u : ℝ) :
    ContDiff ℝ ∞ (shadow F u) :=
  (contDiff_shadow hF).comp (contDiff_const.prodMk contDiff_id)

namespace IsWindow

/-- The parametrisation of a window is injective. -/
theorem injective (h : IsWindow F a b e φ) : Function.Injective φ :=
  (strictMono_of_deriv_pos h.deriv_pos).injective

/-- Every parameter of the interval is a parameter of the window. -/
theorem exists_eq (h : IsWindow F a b e φ) {s : ℝ} (hs : s ∈ Icc a b) : ∃ s', φ s' = s :=
  h.subset_range hs

/-- Different parameters of the window with the same image lie between `a` and `b`. -/
theorem mem_Ioo (h : IsWindow F a b e φ) {s t : ℝ} (hst : s ≠ t)
    (heq : shadow F e (φ s) = shadow F e (φ t)) : φ s ∈ Ioo a b ∧ φ t ∈ Ioo a b :=
  h.interior s t ((dslope_eq_zero_iff_of_ne (h.injective.ne hst)).2 heq)

/-- A zero of the velocity in the window lies between `a` and `b`. -/
theorem mem_Ioo_of_deriv_eq_zero (h : IsWindow F a b e φ) {t : ℝ}
    (h0 : deriv (shadow F e) (φ t) = 0) : φ t ∈ Ioo a b :=
  (h.interior t t (by rw [dslope_same, h0])).1

/-- The shadow, parametrised by the line, is smooth. -/
theorem contDiff_comp (h : IsWindow F a b e φ) (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => shadow F p.1 (φ p.2) :=
  (contDiff_shadow hF).comp (contDiff_fst.prodMk (h.contDiff.comp contDiff_snd))

/-- The velocity of the shadow, parametrised by the line. -/
theorem deriv_comp (h : IsWindow F a b e φ) (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (u t : ℝ) : deriv (fun t => shadow F u (φ t)) t = deriv φ t • deriv (shadow F u) (φ t) :=
  deriv.scomp t ((contDiff_shadow_apply hF u).differentiable (by simp) _)
    (h.contDiff.differentiable (by simp) _)

/-- **Transverse double points** on the line and on the interval. -/
theorem forall_linearIndependent_iff (h : IsWindow F a b e φ)
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) (hinj : InjOn (F e) (Icc a b)) :
    (∀ s t, s ≠ t → shadow F e (φ s) = shadow F e (φ t) →
      LinearIndependent ℝ ![deriv (fun t => shadow F e (φ t)) s,
        deriv (fun t => shadow F e (φ t)) t]) ↔
      ∀ s t, crossAt F a b e s t → planeDet (deriv (shadow F e) s) (deriv (shadow F e) t) ≠ 0 := by
  have hd (s t : ℝ) : LinearIndependent ℝ ![deriv (fun t => shadow F e (φ t)) s,
      deriv (fun t => shadow F e (φ t)) t] ↔
        planeDet (deriv (shadow F e) (φ s)) (deriv (shadow F e) (φ t)) ≠ 0 := by
    rw [h.deriv_comp hF, h.deriv_comp hF,
      linearIndependent_smul_smul_iff (h.deriv_pos s).ne' (h.deriv_pos t).ne',
      linearIndependent_iff_planeDet_ne_zero]
  simp_rw [hd]
  constructor
  · intro h' s t hc
    obtain ⟨s, rfl⟩ := h.exists_eq hc.1
    obtain ⟨t, rfl⟩ := h.exists_eq hc.2.1
    exact h' s t (fun hst => hc.ne (by rw [hst])) hc.2.2.1
  · intro h' s t hst heq
    obtain ⟨hs, ht⟩ := h.mem_Ioo hst heq
    have hs' := Ioo_subset_Icc_self hs
    have ht' := Ioo_subset_Icc_self ht
    rcases lt_trichotomy (F e (φ t) 2) (F e (φ s) 2) with h1 | h1 | h1
    · exact h' _ _ ⟨hs', ht', heq, h1⟩
    · have h2 := Diagram.eq_of_vertProj_eq_of_apply_two_eq heq h1.symm
      exact absurd (h.injective (hinj hs' ht' h2)) hst
    · have h2 := h' _ _ ⟨ht', hs', heq.symm, h1⟩
      simp only [planeDet] at h2 ⊢
      contrapose! h2
      linarith

/-- **No triple points** on the line and on the interval. -/
theorem forall_eq_or_iff (h : IsWindow F a b e φ) :
    (∀ s t u, shadow F e (φ s) = shadow F e (φ t) → shadow F e (φ t) = shadow F e (φ u) →
      s = t ∨ t = u ∨ s = u) ↔
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, shadow F e s = shadow F e t →
        shadow F e t = shadow F e r → s = t ∨ t = r ∨ s = r := by
  constructor
  · intro h' s hs t ht r hr h1 h2
    obtain ⟨s, rfl⟩ := h.exists_eq hs
    obtain ⟨t, rfl⟩ := h.exists_eq ht
    obtain ⟨r, rfl⟩ := h.exists_eq hr
    exact (h' s t r h1 h2).imp (congrArg φ) (Or.imp (congrArg φ) (congrArg φ))
  · intro h' s t u h1 h2
    by_cases hst : s = t
    · exact Or.inl hst
    by_cases htu : t = u
    · exact Or.inr (Or.inl htu)
    have h3 := h.mem_Ioo hst h1
    exact (h' _ (Ioo_subset_Icc_self h3.1) _ (Ioo_subset_Icc_self h3.2) _
      (Ioo_subset_Icc_self (h.mem_Ioo htu h2).2) h1 h2).imp (fun e => h.injective e)
        (Or.imp (fun e => h.injective e) (fun e => h.injective e))

end IsWindow

end Published.Links.PlaneCurve
