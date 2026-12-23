/-
Automorphisms of the bundle of a closed three-manifold from maps to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LinePhases
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections

/-!
# Automorphisms from maps to the circle

The bundle of a closed three-manifold with data of instanton homology consists of a complex line.  A
map to the circle turns this line.  Done twice, this is conjugation by a section of norm one.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceIso.phase h hc`: the automorphism over the identity for the
  map `c` to the circle.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.exists_isLineBy`: the line.
* `FurtherProofs.InstantonKnot.SliceIso.exists_turn_phase_phase`: the automorphism, done twice.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N : FloerSlice} {m : ℕ} {P : N.Space → Matrix (Fin m) (Fin m) ℂ}
  {U : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : N.Space → Circle}

/-- The bundle of a slice consists of a line which is dual to the curve. -/
theorem FloerSlice.exists_isLineBy (N : FloerSlice) :
    ∃ P U, IsLineOf (𝓡 3) N.marked.curve P ∧ N.bundle.IsLineBy P U := by
  obtain ⟨P, hP⟩ := Official.exists_isLineOf N.marked.orientation N.marked.isTransverseCurve
  obtain ⟨U, hU⟩ := (N.isOfLine hP).exists_isLineBy
  exact ⟨P, U, hP, hU⟩

/-- The automorphism of the bundle of a slice which turns a line. -/
def SliceIso.phase (h : N.bundle.IsLineBy P U)
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (c x : ℂ)) : SliceIso N N where
  map := .refl (𝓡 3) N.Space ∞
  turn x := (U x).symm.trans ((lineTurn (c x)).trans (U x))
  turn_mul x p q := by
    obtain ⟨p, rfl⟩ := (U x).surjective p
    obtain ⟨q, rfl⟩ := (U x).surjective q
    simp only [← h.map_mul, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      lineTurn_mul]
  isCovered := h.isCovered_phase hc

namespace SliceIso

variable (h : N.bundle.IsLineBy P U) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (c x : ℂ))

theorem hasSign_phase : (phase h hc).HasSign true := hasSign_refl N

variable {K : FloerSlice} (e : SliceIso K N)

/-- Isomorphisms carry gauge transformations to gauge transformations. -/
theorem comp_mem_gaugeGroup {u : N.Space → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) :
    (fun y => (e.turn y).symm (u (e.map y))) ∈ K.bundle.gaugeGroup := by
  refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y =>
    (LinearIsometryEquiv.norm_map _ _).trans (hu.2 _)⟩
  have h1 := e.symm.isCovered.isSmoothAt (f := u) (y := y) e.map.contMDiff.contMDiffOn trivial
    (hu.1.isSmoothAt _)
  exact h1.congr_of_eventuallyEq (.of_forall fun y =>
    (congrArg (fun z => (e.turn z).symm (u (e.map y))) (e.map.symm_apply_apply y)).symm)

/-- The square of the automorphism is a conjugation. -/
theorem exists_turn_phase_phase : ∃ g ∈ K.bundle.gaugeGroup, ∀ y p,
    ((e.trans (phase h hc)).trans (phase h hc)).turn y p = e.turn y (g y * p * (g y)⁻¹) := by
  have hu := h.phase_mem_gaugeGroup hc
  have hg := e.comp_mem_gaugeGroup hu
  refine ⟨_, hg, fun y p => ?_⟩
  have h1 := h.apply_lineTurn_mul_self (c := c) (e.map y) ((U (e.map y)).symm (e.turn y p))
  rw [LinearIsometryEquiv.apply_symm_apply, ← lineTurn_lineTurn] at h1
  have h2 : ((e.trans (phase h hc)).trans (phase h hc)).turn y p =
      U (e.map y) (lineTurn (c (e.map y)) ((U (e.map y)).symm (U (e.map y)
        (lineTurn (c (e.map y)) ((U (e.map y)).symm (e.turn y p)))))) := rfl
  rw [h2, LinearIsometryEquiv.symm_apply_apply, h1, eq_comm,
    eq_mul_inv_iff_mul_eq₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu _)]
  have h3 := (e.turn y).apply_symm_apply (U (e.map y) (ofPair (c (e.map y)) 0))
  refine Eq.trans ?_ (congrArg (· * e.turn y p) h3)
  refine (congrArg (_ * ·) h3.symm).trans ?_
  rw [← e.turn_mul, ← e.turn_mul]
  exact congrArg _ (inv_mul_cancel_right₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup hg y) _)

end SliceIso

end FurtherProofs.InstantonKnot
