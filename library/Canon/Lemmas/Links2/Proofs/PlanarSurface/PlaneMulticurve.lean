/-
The plane curves that form a transverse multicurve on the marked disc, and the official transverse
multicurves.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CurveDiagram
import Canon.Lemmas.Links2.Proofs.PlanarSurface.Disc
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Curves
import Canon.Published2.MarkedSurface.MulticurveMap

/-!
# Transverse multicurves on the marked disc in plane coordinates

The proofs describe diagrams on the closed unit disc by smooth plane curves. The curves lie inside
the circle, where they may only meet at transverse double points, and their ends are marked points
of the circle, which they meet transversely (`Canon.discSurface.IsPlaneMulticurve`). These are
exactly the families of such plane curves that form an official transverse multicurve
(`Published2.TransverseMulticurve`) on the official marked disc
(`Published2.PlanarSurface.markedDisc`).

## Main definitions and results

* `Published2.Links.PlanarSurface.IsDiscCurve`: one plane curve that lies in the disc as described.
* `Published2.Links.PlanarSurface.isPlaneMulticurve_iff`: the two notions agree.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open TopologicalFour (ClosedDisc)
open Surface.CircleDomain (planeEquiv)
open Skein.HomotopicMulticurves (MarkedCurve)
open Canon (SmoothDisc discSurface)
open Canon.SmoothDisc (clamp chartJac cross)
open Canon.MarkedSurface (paramDomain innerDomain endParam endVelocity curveVelocityWithin)

namespace Published2.Links.PlanarSurface

/-- A smooth curve in the closed unit disc whose inner points are in the open disc, and which meets
the unit circle transversely at its ends if it is an arc. -/
structure IsDiscCurve (isArc : Bool) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The curve is smooth. -/
  smooth : ContDiff ℝ ∞ γ
  /-- A loop has period one. -/
  periodic : isArc = false → Function.Periodic γ 1
  /-- Inner points are inside. -/
  inner : ∀ t ∈ innerDomain isArc, ‖γ t‖ < 1
  /-- The ends of an arc are on the circle. -/
  end_norm : isArc = true → ∀ b, ‖γ (endParam b)‖ = 1
  /-- There an arc is not tangent to the circle. -/
  end_radial : isArc = true → ∀ b, γ (endParam b) 0 * deriv γ (endParam b) 0 +
    γ (endParam b) 1 * deriv γ (endParam b) 1 ≠ 0

namespace IsDiscCurve

variable {isArc : Bool} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {P : Finset SmoothDisc}

/-- The curve is in the closed disc. -/
theorem norm_le (h : IsDiscCurve isArc γ) {t : ℝ} (ht : t ∈ paramDomain isArc) : ‖γ t‖ ≤ 1 := by
  rcases Canon.MarkedSurface.mem_innerDomain_or_eq_endParam ht with hi | ⟨hi, b, rfl⟩
  exacts [(h.inner t hi).le, (h.end_norm hi b).le]

/-- The velocity on the disc is the derivative, read through the derivative of the chart. -/
theorem velocity (h : IsDiscCurve isArc γ) {t : ℝ} (ht : t ∈ paramDomain isArc) :
    curveVelocityWithin (discSurface P) isArc (clamp ∘ γ) t =
      chartJac (clamp (γ t)) (deriv γ t) := by
  refine Canon.SmoothDisc.mfderivWithin_clamp h.smooth (fun u hu => h.norm_le hu) ht ?_
  revert ht
  cases isArc <;> intro ht
  exacts [uniqueDiffWithinAt_univ, uniqueDiffOn_Icc one_pos t ht]

/-- The velocity into an arc at an end. -/
theorem endVelocity_eq (h : IsDiscCurve true γ) (b : Bool) :
    endVelocity (discSurface P) (clamp ∘ γ) b =
      chartJac (clamp (γ (endParam b))) ((bif b then (-1 : ℝ) else 1) • deriv γ (endParam b)) := by
  rw [endVelocity, h.velocity (Canon.MarkedSurface.endParam_mem_paramDomain b), map_smul]

end IsDiscCurve

variable {P : Finset SmoothDisc} {n : ℕ} {a : Fin n → Bool}
  {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- Independent vectors have a determinant that is not zero. -/
private theorem cross_ne_zero {v w : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![v, w]) :
    cross v w ≠ 0 := by
  intro h0
  simp only [cross] at h0
  obtain ⟨-, h1⟩ := LinearIndependent.pair_iff.1 h (w 0) (-v 0)
    (by ext i; fin_cases i <;> simp <;> linarith)
  obtain ⟨-, h2⟩ := LinearIndependent.pair_iff.1 h (w 1) (-v 1)
    (by ext i; fin_cases i <;> simp <;> linarith)
  exact h.ne_zero 0 (by ext i; fin_cases i <;> simp <;> linarith)

/-- Plane curves satisfy the conditions in plane coordinates exactly when they are curves in the
disc and form a transverse multicurve on it in the sense of the proofs. -/
theorem isPlaneMulticurve_iff_isTransverseMulticurve : discSurface.IsPlaneMulticurve P a γ ↔
    (∀ i, IsDiscCurve (a i) (γ i)) ∧
      Canon.MarkedSurface.IsTransverseMulticurve (discSurface P) a fun i => clamp ∘ γ i := by
  constructor
  · exact fun h => ⟨fun i => ⟨h.smooth i, h.periodic i, h.inner_norm i, h.end_norm i,
      h.end_radial i⟩, h.isTransverse⟩
  · rintro ⟨h, -, -, h3, h4, h5, h6, h7, h8⟩
    have hin := fun i => Canon.MarkedSurface.innerDomain_subset (a i)
    refine ⟨fun i => (h i).smooth, fun i => (h i).periodic, fun i t ht h0 => h3 i t ht ?_,
      fun i => (h i).end_norm, fun i hi b => (h4 i hi b).1, fun i => (h i).end_radial,
      fun i => (h i).inner, fun i t ht => (h5 i t ht).2, fun i j s hs t ht e hne => ?_,
      fun i j k r hr s hs t ht e e' => h7 i j k r hr s hs t ht (congrArg clamp e)
        (congrArg clamp e'), fun i j hi hj b b' e hne r hr he => ?_⟩
    · rw [(h i).velocity ht, h0, map_zero]
    · have := cross_ne_zero (h6 i j s hs t ht (congrArg clamp e) hne)
      rwa [(h i).velocity (hin i hs), (h j).velocity (hin j ht), ← e,
        Canon.SmoothDisc.cross_chartJac] at this
    · refine h8 i j hi hj b b' (congrArg clamp e) hne r hr ?_
      rw [(hi ▸ h i : IsDiscCurve true _).endVelocity_eq,
        (hj ▸ h j : IsDiscCurve true _).endVelocity_eq, he, ← e, map_smul]

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **Plane multicurves.**  Plane curves satisfy the conditions of the proofs for a transverse
multicurve on the disc with the marked points `P` exactly when they are curves in the disc, which
meet the circle transversely at their ends, and are the curves of an official transverse multicurve
on the official marked disc, read in plane coordinates. -/
theorem isPlaneMulticurve_iff : discSurface.IsPlaneMulticurve P a γ ↔
    (∀ i, IsDiscCurve (a i) (γ i)) ∧
      ∃ (X : TransverseMulticurve (𝓡∂ 2) ((Published2.PlanarSurface.markedDisc
          (P.map discDiffeomorph.toEquiv.toEmbedding)).marked : Set ClosedDisc))
        (c : Fin n → _), X.curves = Finset.univ.val.map c ∧ ∀ i, (c i).loop = !a i ∧
          ∀ t ∈ paramDomain (a i), planeEquiv ((c i).toFun t).val = γ i t := by
  have he : discDiffeomorph '' (P : Set SmoothDisc) = ((Published2.PlanarSurface.markedDisc
      (P.map discDiffeomorph.toEquiv.toEmbedding)).marked : Set ClosedDisc) :=
    (Finset.coe_map discDiffeomorph.toEquiv.toEmbedding P).symm
  have he' : discDiffeomorph.symm '' ((Published2.PlanarSurface.markedDisc
      (P.map discDiffeomorph.toEquiv.toEmbedding)).marked : Set ClosedDisc) = P := by
    rw [← he, ← image_comp]
    simp
  rw [isPlaneMulticurve_iff_isTransverseMulticurve]
  refine and_congr_right fun h => ?_
  rw [MarkedSurface.isTransverseMulticurve_iff_exists]
  constructor
  · rintro ⟨-, X, c, hX, hc⟩
    refine ⟨X.map discDiffeomorph he, TransverseMulticurve.mapCurve discDiffeomorph he ∘ c,
      (congrArg (Multiset.map _) hX).trans (Multiset.map_map ..),
      fun i => ⟨(hc i).2.1, fun t ht => ?_⟩⟩
    show planeEquiv (planeEquiv.symm ((c i).toFun t).val) = γ i t
    rw [(hc i).2.2 ht, planeEquiv.apply_symm_apply]
    exact Canon.SmoothDisc.val_clamp ((h i).norm_le ht)
  · rintro ⟨X, c, hX, hc⟩
    have heq : ∀ i, EqOn (TransverseMulticurve.mapCurve discDiffeomorph.symm he' (c i)).toFun
        (clamp ∘ γ i) (paramDomain (a i)) := fun i t ht => by
      refine Canon.SmoothDisc.val_injective (((hc i).2 t ht).trans ?_)
      exact (Canon.SmoothDisc.val_clamp ((h i).norm_le ht)).symm
    refine ⟨fun i hi t => congrArg clamp ((h i).periodic hi t), X.map discDiffeomorph.symm he',
      TransverseMulticurve.mapCurve discDiffeomorph.symm he' ∘ c,
      (congrArg (Multiset.map _) hX).trans (Multiset.map_map ..),
      fun i => ⟨⟨fun t ht => ?_, fun hi b _ => ?_⟩, (hc i).1, heq i⟩⟩
    · have hti : t ∈ innerDomain (a i) := by
        rw [← Bool.not_not (a i), ← (hc i).1]
        exact Export.mem_innerDomain_iff.2 ht
      refine (congrArg _ (heq i (Canon.MarkedSurface.innerDomain_subset _ hti))).mpr
        (discSurface.mem_interior_iff (P := P).2 ?_)
      show ‖(clamp (γ i t)).val‖ < 1
      rw [Canon.SmoothDisc.val_clamp ((h i).inner t hti).le]
      exact (h i).inner t hti
    · have hai : a i = true := by
        rw [← Bool.not_not (a i), ← (hc i).1]
        exact congrArg not hi
      have hv := MarkedSurface.curveVelocityWithin_congr (S := discSurface P) (hai ▸ heq i) _
        (Canon.MarkedSurface.endParam_mem_paramDomain b)
      have hn := (h i).end_norm hai b
      rw [MarkedSurface.outward_endParam _ hi, endVelocity]
      refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        ((congrArg _ hv).trans ((hai ▸ h i : IsDiscCurve true _).endVelocity_eq b))).trans_ne ?_
      refine Canon.SmoothDisc.chartJac_zero_ne ?_ ?_ <;> rw [Canon.SmoothDisc.val_clamp hn.le]
      · exact hn
      · have hr := (h i).end_radial hai b
        cases b
        · simpa using hr
        · simpa using fun e => hr (by linear_combination -e)

end Published2.Links.PlanarSurface
