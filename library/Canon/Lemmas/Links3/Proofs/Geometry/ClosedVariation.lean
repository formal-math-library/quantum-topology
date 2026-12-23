import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.SmallShift
import Canon.Published3.Geometry.ClosedVariation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Shifts of a closed curve

`Canon.IsShift δ w P` says that the curves `P (·, s)` leave the closed curve `δ` of space with the
velocity `w`.  They form a variation of `δ` with the variation field `w`.

## Main results

* `isShift_iff`: the shifts are the variations of class `C¹` of a closed curve of period `1` in
  space, all of whose curves, and not only those near `s = 0`, have the period `1`.
-/

open Function Set
open scoped Manifold ContDiff Topology

namespace Published3.Links.ClosedVariation

/-- **Shifts are variations.**  The family `P` leaves the curve `δ` of space with velocity `w`
exactly when it is a variation of class `C¹` of the closed curve `δ`, with the variation field `w`,
all curves of which have the period `1`. -/
theorem isShift_iff {δ w : ℝ → EuclideanSpace ℝ (Fin 3)}
    {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.IsShift δ w P ↔ (∀ s, Periodic (fun t => P (t, s)) 1) ∧
      IsClosedVariation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 1 δ (fun s t => P (t, s)) ∧
      ∀ t, variationField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun s t => P (t, s)) t = w t := by
  have hv {t : ℝ} (h : DifferentiableAt ℝ P (t, 0)) :
      variationField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun s t => P (t, s)) t =
        fderiv ℝ P (t, 0) (0, 1) := by
    have h1 := h.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (t, s)) (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
    rw [variationField, mfderiv_eq_fderiv]
    exact h1.deriv
  constructor
  · intro h
    refine ⟨h.periodic, ⟨one_pos, funext h.start, ?_⟩, fun t =>
      (hv ((h.smoothAt t).differentiableAt one_ne_zero)).trans (h.velocity t)⟩
    have hU : IsOpen {p | ContDiffAt ℝ 1 P p} :=
      isOpen_iff_mem_nhds.2 fun p hp => ContDiffAt.eventually hp (by simp)
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_singleton (x := (0 : ℝ))) hU (by
        rintro ⟨t, s⟩ ⟨-, rfl : s = 0⟩
        exact h.smoothAt t)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    refine ⟨ε, hε, fun s _ => h.periodic s, contMDiffOn_iff_contDiffOn.2 ?_⟩
    rintro ⟨s, t⟩ ⟨hs, -⟩
    have h1 : ContDiffAt ℝ 1 P (Int.fract t, s) :=
      huv ⟨hu ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hball (by simpa [abs_lt] using hs)⟩
    have h2 : (uncurry fun s t => P (t, s)) = fun p : ℝ × ℝ => P (p.2 - ⌊t⌋, p.1) := by
      funext p
      change P (p.2, p.1) = _
      simpa using ((h.periodic p.1).sub_int_mul_eq ⌊t⌋ (x := p.2)).symm
    rw [h2]
    exact (h1.comp (s, t) ((contDiffAt_snd.sub contDiffAt_const).prodMk
      contDiffAt_fst)).contDiffWithinAt
  · rintro ⟨hp, ⟨-, h0, ε, hε, -, hs⟩, hw⟩
    have hc (t : ℝ) : ContDiffAt ℝ 1 P (t, 0) := by
      have h1 : ContDiffOn ℝ 1 (uncurry fun s t => P (t, s)) (Ioo (-ε) ε ×ˢ univ) :=
        contMDiffOn_iff_contDiffOn.1 hs
      have h2 := h1.contDiffAt (x := (0, t)) ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨neg_neg_of_pos hε, hε⟩, mem_univ t⟩)
      exact h2.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) (t, 0)
        (contDiffAt_snd.prodMk contDiffAt_fst)
    exact ⟨hc, hp, fun t => congrFun h0 t, fun t =>
      (hv ((hc t).differentiableAt one_ne_zero)).symm.trans (hw t)⟩

end Published3.Links.ClosedVariation
