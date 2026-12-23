/-
The orientation of the surface in the ball of a link cobordism.
-/
import Canon.Lemmas.Knot.BallSurfaceChart
import Canon.Lemmas.FurtherNotions.PositiveFrames

/-!
# The orientation of the surface in the ball of a cobordism to the empty link

The closed unit ball less a smaller open ball is the product of the 3-sphere with an interval.  A
link cobordism `C` to the empty link becomes a surface in the ball, and its orientation is carried
along: the positive frames of the surface are the images of those of `C`.  This does not depend on
parametrizations.

## Main results

* `Knot.LinkCobordism.mem_frames_orientedBallSurface_iff`
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace Knot

/-- The velocity of a curve in a surface is tangent to it. -/
theorem IsPositiveChart.deriv_mem_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E}
    (hφ : IsPositiveChart S c V φ) {q : ℝ × ℝ} (hq : q ∈ V) {α : ℝ → E}
    (hα : DifferentiableAt ℝ α 0) (h0 : α 0 = φ q) (hS : ∀ᶠ t in 𝓝 0, α t ∈ S) :
    ∃ a b : ℝ, deriv α 0 = a • fderiv ℝ φ q (1, 0) + b • fderiv ℝ φ q (0, 1) := by
  have h : HasFDerivAt (α ∘ Prod.fst) ((fderiv ℝ α 0).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      ((0 : ℝ), (0 : ℝ)) := HasFDerivAt.comp (0, 0) hα.hasFDerivAt hasFDerivAt_fst
  obtain ⟨⟨a, b⟩, e⟩ := hφ.fderiv_mem_range_of_eventually_mem (q := (0, 0)) h.differentiableAt
    ((continuous_fst.tendsto (0, 0)).eventually hS) hq h0 (1, 0)
  refine ⟨a, b, ?_⟩
  rw [← continuousLinearMap_apply_prodMk, ← fderiv_apply_one_eq_deriv]
  rw [h.fderiv] at e
  exact e.symm

namespace LinkCobordism

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}

/-- **The surface in the ball carries the orientation of the cobordism.**  The positive frames at a
point are the velocities of the images of two curves in the cobordism `C` that pass through the
corresponding point with velocities that are a positive frame of `C`. -/
theorem mem_frames_orientedBallSurface_iff (C : LinkCobordism L E)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} :
    f ∈ C.orientedBallSurface.frames ↔ ∃ α β : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
      DifferentiableAt ℝ α 0 ∧ DifferentiableAt ℝ β 0 ∧ α 0 ∈ C.surface ∧ α 0 = β 0 ∧
        (∀ᶠ t in 𝓝 0, α t ∈ C.carrier ∧ β t ∈ C.carrier) ∧
        0 < wedge (C.coframe (α 0)) (deriv α 0) (deriv β 0) ∧
        f = (slabToBall (α 0), deriv (slabToBall ∘ α) 0, deriv (slabToBall ∘ β) 0) := by
  have hd (p) : DifferentiableAt ℝ slabToBall p := contDiff_slabToBall.differentiable (by simp) p
  have hd' {α : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hα : DifferentiableAt ℝ α 0) :
      deriv (slabToBall ∘ α) 0 = fderiv ℝ slabToBall (α 0) (deriv α 0) :=
    ((hd _).hasFDerivAt.comp_hasDerivAt 0 hα.hasDerivAt).deriv
  have hc {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
      (hφ : IsPositiveChart C.carrier C.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V) (w : ℝ × ℝ) :
      fderiv ℝ (slabToBall ∘ φ) q w = fderiv ℝ slabToBall (φ q) (fderiv ℝ φ q w) := by
    rw [fderiv_comp q (hd _) (hφ.differentiableAt hq), ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨V, φ, q, hφ, hq, hI, rfl⟩
    have hline (w : ℝ × ℝ) : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have hφ' (w : ℝ × ℝ) : HasDerivAt (fun t : ℝ => φ (q + t • w)) (fderiv ℝ φ q w) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := φ) 0 (by simpa using (hφ.differentiableAt hq).hasFDerivAt)
        (hline w)
    have hmem (w : ℝ × ℝ) : ∀ᶠ t : ℝ in 𝓝 0, φ (q + t • w) ∈ C.carrier := by
      filter_upwards [(hline w).continuousAt.eventually_mem (hφ.isOpen.mem_nhds (by simpa))]
        with t ht using hφ.mapsTo ht
    refine ⟨fun t => φ (q + t • (1, 0)), fun t => φ (q + t • (0, 1)), (hφ' _).differentiableAt,
      (hφ' _).differentiableAt, ?_, by simp, (hmem _).and (hmem _), ?_, ?_⟩
    · simpa using ⟨hφ.mapsTo hq, hI⟩
    · rw [(hφ' _).deriv, (hφ' _).deriv]
      simpa using hφ.wedge_pos hq
    · rw [hd' (hφ' _).differentiableAt, hd' (hφ' _).differentiableAt, (hφ' _).deriv, (hφ' _).deriv,
        hc hφ hq, hc hφ hq]
      simp
  · rintro ⟨α, β, hα, hβ, h0, h1, hm, hw, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, e⟩ := C.exists_chart' _ h0.1
    obtain ⟨a, c, ha⟩ := hφ.deriv_mem_range hq hα e.symm (hm.mono fun _ => And.left)
    obtain ⟨b, d, hb⟩ := hφ.deriv_mem_range hq hβ (h1.symm.trans e.symm)
      (hm.mono fun _ => And.right)
    have hdet : 0 < a * d - b * c := by
      have hq := hφ.wedge_pos hq
      rw [ha, hb, ← e] at hw
      simp only [wedge, map_add, map_smul, smul_eq_mul] at hw hq
      exact pos_of_mul_pos_left (hw.trans_eq (by ring)) hq.le
    obtain ⟨W, ξ, r, hξ, hr, e', h₁, h₂⟩ :=
      FurtherNotions.PositiveFrames.exists_isPositiveChart hφ hq hdet
    refine ⟨W, ξ, r, hξ, hr, ?_, ?_⟩
    · rw [e', e]
      exact h0.2
    · rw [hc hξ hr, hc hξ hr, h₁, h₂, e', e, ← ha, ← hb, hd' hα, hd' hβ, ← h1]

end LinkCobordism

end Knot

end
