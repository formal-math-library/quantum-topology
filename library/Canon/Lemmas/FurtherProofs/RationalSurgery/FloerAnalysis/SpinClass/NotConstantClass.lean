/-
A circle between the lower and the upper circles keeps constant fields out of the classes.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.CapTurning
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A circle that keeps the constant fields out

On the surface of a diagram let a circle miss all lower and upper circles, let a connected part of
the surface off the lower circles hold the base point and lie on one side of the circle, and let a
connected part off the upper circles hold the base point and lie on the other side.  Then for
every compatible field the circle flows backwards to a loop about the source and forwards to a
loop about the sink, and a lift of the field to spinors turns its velocity once in opposite senses
at the two ends.  So no tuple with one point on each circle has the class of a field which is
constant in a trivialisation of the tangent bundle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

namespace SpinClass

/-- A curve with limits at both ends and its limits make a closed set. -/
theorem closure_range_subset {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℝ → X} {p p' : X}
    (hγ : Continuous γ) (hp : Tendsto γ atBot (𝓝 p)) (hp' : Tendsto γ atTop (𝓝 p')) :
    closure (range γ) ⊆ range γ ∪ {p, p'} := by
  have habs : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop : Tendsto (norm : ℝ → ℝ) (cocompact ℝ) atTop)
  have hneg : Tendsto (fun t : ℝ => -|t|) (cocompact ℝ) atBot :=
    tendsto_neg_atTop_atBot.comp habs
  have h1 := (hp.comp hneg).isCompact_insert_range_of_cocompact
    (f := fun t => γ (-|t|)) (hγ.comp (by fun_prop))
  have h2 := (hp'.comp habs).isCompact_insert_range_of_cocompact
    (f := fun t => γ |t|) (hγ.comp (by fun_prop))
  refine (closure_minimal ?_ (h1.union h2).isClosed).trans ?_
  · rintro _ ⟨t, rfl⟩
    rcases le_total t 0 with h | h
    · exact Or.inl (Or.inr ⟨t, by simp [abs_of_nonpos h]⟩)
    · exact Or.inr (Or.inr ⟨t, by simp [abs_of_nonneg h]⟩)
  · rintro q ((rfl | ⟨t, rfl⟩) | (rfl | ⟨t, rfl⟩))
    exacts [Or.inr (Or.inl rfl), Or.inl ⟨_, rfl⟩, Or.inr (Or.inr rfl), Or.inl ⟨_, rfl⟩]

/-- The three axes have determinant one, so an injective linear image of them has a determinant
other than zero. -/
theorem triple_ne_zero (f : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℂ) (hf : Injective f) :
    triple (f (1, 0, 0)) (f (0, 1, 0)) (f (0, 0, 1)) ≠ 0 := by
  let ι : ℝ × ℂ →ₗ[ℝ] ℝ × ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℂ).prod ((Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)).prod
      (Complex.imLm.comp (LinearMap.snd ℝ ℝ ℂ)))
  have hι : Injective ι := fun u v h => by
    simp [ι] at h
    exact Prod.ext h.1 (Complex.ext h.2.1 h.2.2)
  have h := triple_map (f.comp ι) (1, 0) (0, 1) (0, Complex.I)
  have e : triple ((1, 0) : ℝ × ℂ) (0, 1) (0, Complex.I) = 1 := by simp [triple]
  rw [e, mul_one] at h
  have hdet : LinearMap.det (f.comp ι) ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 ((hf.comp hι) ((LinearMap.mem_ker.1 hv).trans (map_zero _).symm))
  rw [← h] at hdet
  simpa [ι] using hdet

end SpinClass

end FurtherProofs.RationalSurgery.FloerAnalysis
