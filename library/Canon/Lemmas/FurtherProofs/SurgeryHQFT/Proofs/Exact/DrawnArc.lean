/-
Drawn arcs as local diffeomorphisms, off the components of the link.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Arc
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxLoop

/-!
# Drawn arcs and components

* `FieldTheoryResults.SurgeryHQFT.Exact.injective_fderiv_drawnArc`: drawn arcs are local diffeomorphisms.
* `FieldTheoryResults.SurgeryHQFT.Exact.drawnArc_ne_drawnLoop`: they keep off the other components.
-/

open Set Function
open Braid Braid.ClosedBraid
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- On the margin the differential of a drawn arc is injective. -/
theorem injective_fderiv_drawnArc (k : Fin n) {r : ℕ} (hr : 0 < r) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ arcDomain) : Injective (fderiv ℝ (drawnArc w k r) q) := by
  set θ := drawnAngle r (1 - q.2.1) with hθdef
  set p' := deriv (drawnPoint w k) θ
  set a := deriv (drawnAngle r) (1 - q.2.1) with hadef
  have ha : 0 < a := deriv_drawnAngle_pos hr _
  let S : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hθ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => drawnAngle r (1 - x.2.1)) ((-a) • S) q := by
    refine ((((contDiff_drawnAngle r).differentiable (by simp)) (1 - q.2.1)).hasDerivAt
      |>.comp_hasFDerivAt q ((S.hasFDerivAt (x := q)).const_sub 1)).congr_fderiv ?_
    ext <;> simp [a, S]
  have hp : HasFDerivAt (fun x : ℝ × ℝ × ℝ => drawnPoint w k (drawnAngle r (1 - x.2.1)))
      (((-a) • S).smulRight p') q :=
    (HasFDerivAt.comp (g := drawnPoint w k) (f := fun x : ℝ × ℝ × ℝ => drawnAngle r (1 - x.2.1)) q
      ((((contDiff_drawnPoint w k).differentiable (by simp)) θ).hasDerivAt.hasFDerivAt)
      hθ).congr_fderiv (by ext <;> simp [S, p', θ])
  have hρ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (n : ℝ) -
      (drawnPoint w k (drawnAngle r (1 - x.2.1))).re - (x.1 - 1 / 2) / 4)
      (-(Complex.reCLM.comp (((-a) • S).smulRight p')) -
        (1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q := by
    refine (((Complex.reCLM.hasFDerivAt.comp q hp).const_sub (n : ℝ)).sub
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.sub_const (1 / 2)).const_mul
        (1 / 4))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp
    ring
  have hh : HasFDerivAt (fun x : ℝ × ℝ × ℝ =>
      -(drawnPoint w k (drawnAngle r (1 - x.2.1))).im + x.2.2 / 8)
      (-(Complex.imCLM.comp (((-a) • S).smulRight p')) + (1 / 8 : ℝ) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q := by
    refine ((Complex.imCLM.hasFDerivAt.comp q hp).neg.add
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
        ).const_mul (1 / 8))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp
    ring
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hc := ((contDiff_drawnArc w k r).differentiable (by simp) q).hasFDerivAt
  have key : ∀ i : Fin 3, ∀ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun x => drawnArc w k r x i) L q → L v = 0 := fun i L hL => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hc
    rw [hL.unique h]
    simp [hv]
  have h0 := key 0 _ ((hρ.mul ((Real.hasDerivAt_cos θ).comp_hasFDerivAt q hθ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [drawnArc_eq_cyl, cyl_apply_zero]))
  have h1 := key 1 _ ((hρ.mul ((Real.hasDerivAt_sin θ).comp_hasFDerivAt q hθ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [drawnArc_eq_cyl, cyl_apply_one]))
  have h2 := key 2 _ (hh.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [drawnArc_eq_cyl, cyl_apply_two]))
  have hρ0 := drawnArc_radius_pos w k θ hq
  set ρ := (n : ℝ) - (drawnPoint w k θ).re - (q.1 - 1 / 2) / 4 with hρdef
  set A := a * v.2.1 * p'.re - v.1 / 4 with hA
  have hsc := Real.sin_sq_add_cos_sq θ
  simp [S, ← hθdef] at h0 h1 h2
  have e0 : A * Real.cos θ + ρ * (a * v.2.1) * Real.sin θ = 0 := by linear_combination h0
  have e1 : A * Real.sin θ - ρ * (a * v.2.1) * Real.cos θ = 0 := by linear_combination h1
  have eA : A = 0 := by linear_combination Real.cos θ * e0 + Real.sin θ * e1 - A * hsc
  have eB : ρ * (a * v.2.1) = 0 := by
    linear_combination Real.sin θ * e0 - Real.cos θ * e1 - ρ * (a * v.2.1) * hsc
  have ev : v.2.1 = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 eB).resolve_left hρ0.ne')).resolve_left ha.ne'
  refine Prod.ext ?_ (Prod.ext ev ?_)
  · simp only [hA, ev] at eA
    show v.1 = 0
    linarith
  · simp [ev] at h2
    show v.2.2 = 0
    linarith

/-- A drawn arc keeps off a component whose cycle is not its own. -/
theorem drawnArc_ne_drawnLoop {k c : Fin n} (h : ¬ (strandPerm w).SameCycle c k) (r : ℕ)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ arcDomain) (t : ℝ) : drawnArc w k r q ≠ drawnLoop w c t := by
  intro e
  rw [drawnArc_eq_cyl, drawnLoop, spacePoint] at e
  set ψ := (minimalPeriod (strandPerm w) c : ℝ) * t
  have hpos : 0 < (pagePos n (drawnPoint w c ψ)).1 := by
    simp only [pagePos]
    linarith [(drawnPoint_re_mem w c ψ).2]
  obtain ⟨e', m, hm⟩ := cyl_eq_cyl (drawnArc_radius_pos w _ _ hq) hpos e
  simp only [pagePos, Prod.mk.injEq] at e'
  have hψ : ψ = drawnAngle r (1 - q.2.1) + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; linarith
  rw [hψ, drawnPoint_add_int_mul] at e'
  have hk := eq_of_drawnPoint_near w (k := k) (k' := (strandPerm w ^ (-m)) c)
    (θ := drawnAngle r (1 - q.2.1))
    (abs_lt.2 ⟨by linarith [e'.1, hq.1.2], by linarith [e'.1, hq.1.1]⟩)
    (abs_le.2 ⟨by linarith [e'.2, hq.2.2.1, hq.2.2.2], by linarith [e'.2, hq.2.2.1, hq.2.2.2]⟩)
  exact h ⟨-m, hk.symm⟩

end FieldTheoryResults.SurgeryHQFT.Exact

end
