import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.GaussDiagram.Long.Isotopy
import Canon.Lemmas.Links.Proofs.PlaneCurve.Window
import Canon.Lemmas.Reidemeister.Smooth.PlaneDet
import Canon.Published.PlaneCurve.Events

/-!
# Tangency events of long curves

Let `F` be a smooth family of curves in space. `LongLine.IsTangencyEvent F a b e t₁ t₂` says that at
the time `e` the shadow of the curve, with its parameter in `[a, b]`, has one nondegenerate
tangency, with the upper branch at `t₁` and the lower branch at `t₂`, and is regular otherwise.
`Published.PlaneCurve.IsTangencyEvent` says this of a family of plane curves that are defined on the
whole line. The two agree: the second notion is applied to the shadow on a small open interval
around `[a, b]`, parametrised by the line.

The first notion expresses that the tangency is nondegenerate by the derivative of the system
"common point and parallel velocities", and the second one by the curvatures and the motion of the
two branches.

## Main results

* `Published.Links.TangencyEvent.injective_fderiv_iff`: the two forms of nondegeneracy.
* `Published.Links.TangencyEvent.isTangencyEvent_iff`: the event over `[a, b]` with its branches.
* `Published.Links.TangencyEvent.isTangencyEvent_comp_iff`: the same for some two branches.
* `Published.Links.TangencyEvent.exists_forall_isTangencyEvent_iff`: the case of long knots.
-/

open Set
open scoped ContDiff
open Diagram (planeDet)
open LongLine (shadow crossAt)
open Published.Links.PlaneCurve (IsWindow isWindow_id deriv_deriv_comp contDiff_shadow_apply
  linearIndependent_smul_smul_iff)

namespace Published.Links.TangencyEvent

/-- Two vectors of the plane are linearly independent when their determinant is not zero. -/
theorem linearIndependent_iff {v w : EuclideanSpace ℝ (Fin 2)} :
    LinearIndependent ℝ ![v, w] ↔ planeDet v w ≠ 0 :=
  ⟨Diagram.planeDet_ne_zero_of_linearIndependent, Diagram.linearIndependent_of_planeDet_ne_zero⟩

/-- The derivative of a function of three real variables is given by its partial derivatives. -/
theorem fderiv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × ℝ × ℝ → V}
    {e s t : ℝ} (hG : DifferentiableAt ℝ G (e, s, t)) (x : ℝ × ℝ × ℝ) :
    fderiv ℝ G (e, s, t) x = x.1 • deriv (fun u => G (u, s, t)) e +
      x.2.1 • deriv (fun u => G (e, u, t)) s + x.2.2 • deriv (fun u => G (e, s, u)) t := by
  have h1 : HasDerivAt (fun u => G (u, s, t)) (fderiv ℝ G (e, s, t) (1, 0, 0)) e :=
    hG.hasFDerivAt.comp_hasDerivAt e ((hasDerivAt_id e).prodMk (hasDerivAt_const e (s, t)))
  have h2 : HasDerivAt (fun u => G (e, u, t)) (fderiv ℝ G (e, s, t) (0, 1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt s hG.hasFDerivAt
      ((hasDerivAt_const s e).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))
  have h3 : HasDerivAt (fun u => G (e, s, u)) (fderiv ℝ G (e, s, t) (0, 0, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hG.hasFDerivAt
      ((hasDerivAt_const t e).prodMk ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))
  rw [h1.deriv, h2.deriv, h3.deriv, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  simp

/-- The linear algebra of a tangency: two branches with the velocities `v` and `r • v` and the
accelerations `A` and `B` move apart with the velocity `D`, and the determinant of their velocities
changes with the speed `E`. -/
theorem forall_eq_zero_iff {v D A B : EuclideanSpace ℝ (Fin 2)} {r E : ℝ} (hv : v ≠ 0) :
    (∀ x : ℝ × ℝ × ℝ, x.1 • D + x.2.1 • v + x.2.2 • -(r • v) = 0 →
        x.1 * E + x.2.1 * planeDet A (r • v) + x.2.2 * planeDet v B = 0 → x = 0) ↔
      planeDet v (B - r ^ 2 • A) ≠ 0 ∧ planeDet v D ≠ 0 := by
  have key : planeDet v (B - r ^ 2 • A) = r * planeDet A (r • v) + planeDet v B := by
    simp only [planeDet, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    have h1 : planeDet v (B - r ^ 2 • A) ≠ 0 := fun h0 => by
      have := h (0, r, 1) (by simp) (by simp only; linear_combination h0 - key)
      simpa using congrArg (fun x => x.2.2) this
    refine ⟨h1, fun h0 => ?_⟩
    obtain ⟨l, rfl⟩ := Reidemeister.Smooth.exists_eq_smul_of_planeDet_eq_zero hv
      ((Diagram.planeDet_swap v D).trans (neg_eq_zero.2 h0))
    have := h (planeDet v (B - r ^ 2 • A), (l * planeDet A (r • v) - E) * r -
      l * planeDet v (B - r ^ 2 • A), l * planeDet A (r • v) - E) (by simp only; module)
      (by simp only [key]; ring)
    exact h1 (congrArg Prod.fst this)
  · rintro ⟨h1, h2⟩ ⟨u, p, q⟩ h3 h4
    have h5 := LinearIndependent.pair_iff.1 (linearIndependent_iff.2 h2) (p - q * r) u
      (by rw [← h3]; module)
    obtain rfl : u = 0 := h5.2
    have h6 : q = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right h1
      rw [key]
      linear_combination h4 - planeDet A (r • v) * h5.1
    have h7 := h5.1
    simp_all

/-- **Nondegenerate tangencies.** At the time `e` let the velocities of a moving plane curve at `s`
and `t` be parallel and different from zero. The system "common point and parallel velocities" in
the time and the two parameters has an injective derivative exactly when the two branches have
different curvatures and the difference of their motions is not tangent to them. -/
theorem injective_fderiv_iff {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e s t r : ℝ} (hs : deriv (c e) s ≠ 0)
    (hr : deriv (c e) t = r • deriv (c e) s) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ => (c x.1 x.2.1 - c x.1 x.2.2,
        planeDet (deriv (c x.1) x.2.1) (deriv (c x.1) x.2.2))) (e, s, t)) ↔
      LinearIndependent ℝ ![deriv (c e) s, deriv^[2] (c e) t - r ^ 2 • deriv^[2] (c e) s] ∧
        LinearIndependent ℝ ![deriv (c e) s, deriv (fun u => c u s - c u t) e] := by
  have h1 := (Reidemeister.Smooth.contDiff_sub_families hc hc).differentiable (by simp) (e, s, t)
  have h2 := (Reidemeister.Smooth.contDiff_planeDet_deriv hc hc).differentiable (by simp) (e, s, t)
  have hce : ContDiff ℝ ∞ (c e) := hc.comp (contDiff_const.prodMk contDiff_id)
  have hd (x : ℝ) : HasDerivAt (deriv (c e)) (deriv^[2] (c e) x) x :=
    ((contDiff_infty_iff_deriv.1 hce).2.differentiable (by simp) x).hasDerivAt
  have h3 : deriv (fun q => planeDet (deriv (c e) s) (deriv (c e) q)) t =
      planeDet (deriv (c e) s) (deriv^[2] (c e) t) := by
    simpa [Function.comp_def] using
      ((Reidemeister.Smooth.planeDetL (deriv (c e) s)).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  have h4 : deriv (fun p => planeDet (deriv (c e) p) (deriv (c e) t)) s =
      planeDet (deriv^[2] (c e) s) (deriv (c e) t) := by
    simpa [Function.comp_def] using ((Reidemeister.Smooth.planeDetL.flip
      (deriv (c e) t)).hasFDerivAt.comp_hasDerivAt s (hd s)).deriv
  rw [hr] at h4
  rw [linearIndependent_iff, linearIndependent_iff, ← forall_eq_zero_iff
    (E := deriv (fun u => planeDet (deriv (c u) s) (deriv (c u) t)) e) hs,
    injective_iff_map_eq_zero]
  refine forall_congr' fun x => ?_
  rw [h1.fderiv_prodMk h2, ContinuousLinearMap.prod_apply, fderiv_apply h1, fderiv_apply h2,
    Prod.mk_eq_zero, and_imp]
  simp only [deriv_sub_const, deriv_const_sub, h3, h4, hr, smul_eq_mul]

/-- The condition on the curvatures of two tangent branches does not depend on the parameter. -/
theorem exists_curvature_comp_iff {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ ∞ f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 < deriv φ t) (s t : ℝ) :
    (∃ r : ℝ, deriv (f ∘ φ) t = r • deriv (f ∘ φ) s ∧ LinearIndependent ℝ
        ![deriv (f ∘ φ) s, deriv^[2] (f ∘ φ) t - r ^ 2 • deriv^[2] (f ∘ φ) s]) ↔
      ∃ r : ℝ, deriv f (φ t) = r • deriv f (φ s) ∧ LinearIndependent ℝ
        ![deriv f (φ s), deriv^[2] f (φ t) - r ^ 2 • deriv^[2] f (φ s)] := by
  have hd (x : ℝ) : deriv (f ∘ φ) x = deriv φ x • deriv f (φ x) :=
    deriv.scomp x (hf.differentiable (by simp) _) (hφ.differentiable (by simp) _)
  have hd2 (x : ℝ) : deriv^[2] (f ∘ φ) x = _ := congrFun (deriv_deriv_comp hf hφ) x
  have hs := (h0 s).ne'
  have ht := (h0 t).ne'
  refine ((Equiv.mulRight₀ (deriv φ t / deriv φ s) (div_ne_zero ht hs)).exists_congr
    fun r => ?_).symm
  have h1 : (r * (deriv φ t / deriv φ s)) • deriv φ s • deriv f (φ s) =
      deriv φ t • r • deriv f (φ s) := by
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  rw [show Equiv.mulRight₀ (deriv φ t / deriv φ s) (div_ne_zero ht hs) r =
    r * (deriv φ t / deriv φ s) from rfl, hd, hd, h1, smul_right_inj ht, hd2, hd2]
  refine and_congr_right fun hr => ?_
  have h2 : planeDet (deriv φ s • deriv f (φ s))
      (deriv φ t • deriv φ t • deriv (deriv f) (φ t) + deriv (deriv φ) t • deriv f (φ t) -
        (r * (deriv φ t / deriv φ s)) ^ 2 •
          (deriv φ s • deriv φ s • deriv (deriv f) (φ s) + deriv (deriv φ) s • deriv f (φ s))) =
      deriv φ s * deriv φ t ^ 2 *
        planeDet (deriv f (φ s)) (deriv (deriv f) (φ t) - r ^ 2 • deriv (deriv f) (φ s)) := by
    simp only [hr, planeDet, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [linearIndependent_iff, linearIndependent_iff, h2]
  exact (mul_ne_zero_iff_left (mul_ne_zero hs (pow_ne_zero 2 ht))).symm

/-- The two branches of a tangency have equal rights in the condition on their curvatures. -/
theorem exists_curvature_swap {v w A B : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0)
    (h : ∃ r : ℝ, w = r • v ∧ LinearIndependent ℝ ![v, B - r ^ 2 • A]) :
    ∃ r : ℝ, v = r • w ∧ LinearIndependent ℝ ![w, A - r ^ 2 • B] := by
  obtain ⟨r, rfl, h⟩ := h
  have hr : r ≠ 0 := fun h0 => hw (by rw [h0, zero_smul])
  refine ⟨r⁻¹, (inv_smul_smul₀ hr v).symm, ?_⟩
  rw [linearIndependent_iff] at h ⊢
  refine fun h0 => h ?_
  simp only [planeDet, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
  field_simp at h0
  linear_combination -h0

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e : ℝ} {φ : ℝ → ℝ}

/-- Let the space curve of the time `e` have no self-intersections on `[a, b]`, and let `φ`
parametrise an open interval around `[a, b]` on which its shadow has no further double points and
singular points.  The family has a `LongLine.IsTangencyEvent` on `[a, b]` with the upper branch `t₁`
and the lower branch `t₂` exactly if these lie over one point and have parallel velocities, and the
shadow on the open interval has a `Published.PlaneCurve.IsTangencyEvent`. -/
theorem isTangencyEvent_iff (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hinj : InjOn (F e) (Icc a b)) (hφ : IsWindow F a b e φ) {t₁ t₂ : ℝ} :
    LongLine.IsTangencyEvent F a b e t₁ t₂ ↔ crossAt F a b e t₁ t₂ ∧
      planeDet (deriv (shadow F e) t₁) (deriv (shadow F e) t₂) = 0 ∧
        PlaneCurve.IsTangencyEvent (fun u x => shadow F u (φ x)) e := by
  have hc : ContDiff ℝ ∞ (Function.uncurry (shadow F)) := LongLine.contDiff_shadow hF
  have hce := contDiff_shadow_apply hF e
  have hd (x : ℝ) := hφ.deriv_comp hF e x
  have h0 (x : ℝ) : deriv (fun x => shadow F e (φ x)) x = 0 ↔ deriv (shadow F e) (φ x) = 0 := by
    rw [hd, smul_eq_zero, or_iff_right (hφ.deriv_pos x).ne']
  have hli (x y : ℝ) : LinearIndependent ℝ ![deriv (fun x => shadow F e (φ x)) x,
      deriv (fun x => shadow F e (φ x)) y] ↔
        planeDet (deriv (shadow F e) (φ x)) (deriv (shadow F e) (φ y)) ≠ 0 := by
    rw [hd, hd, linearIndependent_smul_smul_iff (hφ.deriv_pos x).ne' (hφ.deriv_pos y).ne',
      linearIndependent_iff]
  have hD (x : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
      LinearIndependent ℝ ![deriv (fun x => shadow F e (φ x)) x, w] ↔
        LinearIndependent ℝ ![deriv (shadow F e) (φ x), w] := by
    simpa only [one_smul, hd] using linearIndependent_smul_smul_iff (y := w)
      (x := deriv (shadow F e) (φ x)) (hφ.deriv_pos x).ne' one_ne_zero
  constructor
  · intro h
    have hcr := h.isCrossing
    refine ⟨hcr, h.planeDet_eq_zero, hφ.contDiff_comp hF, fun x hx => ?_,
      hφ.forall_eq_or_iff.2 h.no_triple, ?_⟩
    · have hx' := (h0 x).1 hx
      exact h.deriv_ne_zero _ (Ioo_subset_Icc_self (hφ.mem_Ioo_of_deriv_eq_zero hx')) hx'
    obtain ⟨x₁, rfl⟩ := hφ.exists_eq hcr.1
    obtain ⟨x₂, rfl⟩ := hφ.exists_eq hcr.2.1
    have hv := h.deriv_ne_zero _ hcr.1
    obtain ⟨r, hr⟩ := Reidemeister.Smooth.exists_eq_smul_of_planeDet_eq_zero hv
      ((Diagram.planeDet_swap _ _).trans (neg_eq_zero.2 h.planeDet_eq_zero))
    obtain ⟨hr2, hD'⟩ := (injective_fderiv_iff hc hv hr).1 h.injective_fderiv
    refine ⟨x₁, x₂, fun h' => hcr.ne (congrArg φ h'), hcr.2.2.1, fun x y hxy heq => ?_,
      (exists_curvature_comp_iff hce hφ.contDiff hφ.deriv_pos x₁ x₂).2 ⟨r, hr, hr2⟩,
      (hD _ _).2 hD'⟩
    rw [hli, or_iff_not_imp_right, not_not]
    intro h1
    obtain ⟨hx, hy⟩ := hφ.mem_Ioo hxy heq
    rcases h.toIsProperTime.crossAt_or (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
      (hφ.injective.ne hxy) heq with h2 | h2
    · exact congrArg (shadow F e) (h.eq_of_planeDet _ _ h2 h1).1
    · refine (congrArg (shadow F e) (h.eq_of_planeDet _ _ h2 ?_).2).trans hcr.2.2.1.symm
      rw [Diagram.planeDet_swap, h1, neg_zero]
  · rintro ⟨hcr, hdet, -, himm, htr, y₁, y₂, hne, heq, hdbl, hA, hB⟩
    obtain ⟨x₁, rfl⟩ := hφ.exists_eq hcr.1
    obtain ⟨x₂, rfl⟩ := hφ.exists_eq hcr.2.1
    have hx : x₁ ≠ x₂ := fun h' => hcr.ne (congrArg φ h')
    have key (x y : ℝ) (hxy : x ≠ y) (h : shadow F e (φ x) = shadow F e (φ y))
        (h' : planeDet (deriv (shadow F e) (φ x)) (deriv (shadow F e) (φ y)) = 0) :
        x = y₁ ∧ y = y₂ ∨ x = y₂ ∧ y = y₁ := by
      have h1 := (hdbl x y hxy h).resolve_right fun h1 => (hli x y).1 h1 h'
      have h2 := htr x y₁ y₂ h1 heq
      have h3 := htr y y₁ y₂ (h.symm.trans h1) heq
      grind
    have hAB : (∃ r : ℝ, deriv (fun x => shadow F e (φ x)) x₂ =
        r • deriv (fun x => shadow F e (φ x)) x₁ ∧ LinearIndependent ℝ
          ![deriv (fun x => shadow F e (φ x)) x₁, deriv^[2] (fun x => shadow F e (φ x)) x₂ -
            r ^ 2 • deriv^[2] (fun x => shadow F e (φ x)) x₁]) ∧
        LinearIndependent ℝ ![deriv (fun x => shadow F e (φ x)) x₁,
          deriv (fun u => shadow F u (φ x₁) - shadow F u (φ x₂)) e] := by
      rcases key x₁ x₂ hx hcr.2.2.1 hdet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hA, hB⟩
      · refine ⟨exists_curvature_swap (himm _) hA, ?_⟩
        obtain ⟨r, hr, -⟩ := hA
        have hr0 : r ≠ 0 := fun h1 => himm x₁ (by rw [hr, h1, zero_smul])
        have h1 : deriv (fun u => shadow F u (φ x₁) - shadow F u (φ x₂)) e =
            (-1 : ℝ) • deriv (fun u => shadow F u (φ x₂) - shadow F u (φ x₁)) e := by
          rw [neg_one_smul, ← deriv.fun_neg]
          simp
        rw [hr, h1]
        exact (linearIndependent_smul_smul_iff hr0 (by simp)).2 hB
    obtain ⟨r, hr, hr2⟩ :=
      (exists_curvature_comp_iff hce hφ.contDiff hφ.deriv_pos x₁ x₂).1 hAB.1
    have hv : deriv (shadow F e) (φ x₁) ≠ 0 := fun h => himm _ ((h0 _).2 h)
    refine ⟨⟨hinj, fun s hs t ht h1 => ?_⟩, hcr, hdet,
      (injective_fderiv_iff hc hv hr).2 ⟨hr2, (hD _ _).1 hAB.2⟩, fun t ht h1 => ?_,
      fun s t hst h1 => ?_, hφ.forall_eq_or_iff.1 htr⟩
    · obtain ⟨x, rfl⟩ := hφ.exists_eq hs
      obtain ⟨y, rfl⟩ := hφ.exists_eq ht
      exact hφ.interior x y h1
    · obtain ⟨x, rfl⟩ := hφ.exists_eq ht
      exact himm x ((h0 x).2 h1)
    · obtain ⟨x, rfl⟩ := hφ.exists_eq hst.1
      obtain ⟨y, rfl⟩ := hφ.exists_eq hst.2.1
      have h2 := key x y (fun h' => hst.ne (congrArg φ h')) hst.2.2.1 h1
      have h3 := key x₁ x₂ hx hcr.2.2.1 hdet
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨rfl, rfl⟩, (hst.2.2.2.trans hcr.2.2.2).false.elim,
        (hst.2.2.2.trans hcr.2.2.2).false.elim, ⟨rfl, rfl⟩]

/-- Let the space curve of the time `e` have no self-intersections on `[a, b]`, and let `φ`
parametrise an open interval around `[a, b]` on which its shadow has no further double points and
singular points.  The shadow on this interval has a `Published.PlaneCurve.IsTangencyEvent` exactly
if the family has a `LongLine.IsTangencyEvent` on `[a, b]`. -/
theorem isTangencyEvent_comp_iff (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hinj : InjOn (F e) (Icc a b)) (hφ : IsWindow F a b e φ) :
    PlaneCurve.IsTangencyEvent (fun u x => shadow F u (φ x)) e ↔
      ∃ t₁ t₂, LongLine.IsTangencyEvent F a b e t₁ t₂ := by
  refine ⟨fun h => ?_, fun ⟨t₁, t₂, h⟩ => ((isTangencyEvent_iff hF hinj hφ).1 h).2.2⟩
  obtain ⟨-, -, -, x, y, hne, heq, -, ⟨r, hr, -⟩, -⟩ := id h
  have h0 : planeDet (deriv (shadow F e) (φ x)) (deriv (shadow F e) (φ y)) = 0 := by
    have h1 : deriv φ y • deriv (shadow F e) (φ y) = r • deriv φ x • deriv (shadow F e) (φ x) := by
      rw [← hφ.deriv_comp hF, ← hφ.deriv_comp hF]
      exact hr
    refine (mul_eq_zero.1 ?_).resolve_left (hφ.deriv_pos y).ne'
    rw [← Reidemeister.planeDet_smul_right, h1, Reidemeister.planeDet_smul_right,
      Reidemeister.planeDet_smul_right, Reidemeister.planeDet_self, mul_zero, mul_zero]
  have hp : LongLine.IsProperTime F a b e := ⟨hinj, fun s hs t ht h1 => by
    obtain ⟨s, rfl⟩ := hφ.exists_eq hs
    obtain ⟨t, rfl⟩ := hφ.exists_eq ht
    exact hφ.interior s t h1⟩
  obtain ⟨hx, hy⟩ := hφ.mem_Ioo hne heq
  rcases hp.crossAt_or (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) (hφ.injective.ne hne) heq
    with h1 | h1
  · exact ⟨_, _, (isTangencyEvent_iff hF hinj hφ).2 ⟨h1, h0, h⟩⟩
  · exact ⟨_, _, (isTangencyEvent_iff hF hinj hφ).2
      ⟨h1, (Diagram.planeDet_swap _ _).trans (neg_eq_zero.2 h0), h⟩⟩

/-- **Tangency events of long knots.** For an isotopy of long knots there is an interval of
parameters such that, at every time of the isotopy, the tangency events
`Published.PlaneCurve.IsTangencyEvent` of the projections are the tangency events
`LongLine.IsTangencyEvent` on this interval. -/
theorem exists_forall_isTangencyEvent_iff {F : ℝ → Knot.LongKnot}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {R : ℝ}
    (hR : ∀ u t, R ≤ |t| → F u t = Knot.LongKnot.line t) :
    ∃ M : ℝ, ∀ e ∈ Icc (0 : ℝ) 1, PlaneCurve.IsTangencyEvent (fun u => (F u).proj) e ↔
      ∃ t₁ t₂, LongLine.IsTangencyEvent (fun u => F u) (-M) M e t₁ t₂ := by
  obtain ⟨M, -, hM⟩ := Knot.LongKnot.exists_bound hF hR
  refine ⟨M, fun e he => isTangencyEvent_comp_iff hF (F e).injective'.injOn
    (isWindow_id fun s t h0 => ?_)⟩
  rcases eq_or_ne s t with rfl | hst
  · have h := abs_lt.1 ((hM e he).2 s ((dslope_same _ _).symm.trans h0))
    exact ⟨h, h⟩
  · have h := (LongLine.dslope_eq_zero_iff_of_ne hst).1 h0
    exact ⟨abs_lt.1 ((hM e he).1 s t hst h), abs_lt.1 ((hM e he).1 t s hst.symm h.symm)⟩

end Published.Links.TangencyEvent
