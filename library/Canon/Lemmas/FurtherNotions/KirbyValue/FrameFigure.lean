/-
The ribbons of a picture given by frames in space.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameMap
import Canon.Lemmas.FurtherNotions.KirbyValue.Outer

/-!
# Ribbons given by frames in space

The ribbons of the pictures of framed links over 1-handles are given by points of space with
velocities and framing vectors.  Only the oriented planes of these vectors matter.

## Main definitions

* `FurtherNotions.RelativeHandlebody.frameFigure`: the ribbons in the cube given by frames in space.

## Main results

* `FurtherNotions.RelativeHandlebody.frameFigure_subset`: comparison of the ribbons of two sets of
  frames.
* `FurtherNotions.RelativeHandlebody.Region.isFrame_apply_iff`: frames of the cores in a ball of a foot.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

section

variable {C : Type*} (h : ℝ) (X : C) (S S' : Space → Space → Space → Prop)

/-- The ribbons of colour `X` in the cube that are given by the set `S` of points of space with
velocities and framing vectors. -/
def frameFigure : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ p τ ν, S p τ ν ∧ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ,
    z = (toCube h p, a • fderiv ℝ (toCube h) p τ,
      b • fderiv ℝ (toCube h) p ν + k • fderiv ℝ (toCube h) p τ, X)}

variable {h X S S'}

/-- Frames that span the same oriented planes give the same ribbons. -/
theorem mem_frameFigure {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ frameFigure h X S) (H : ∀ p τ ν, S p τ ν → toCube h p = z.1 →
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ, S' p (a • τ) (b • ν + k • τ)) :
    z ∈ frameFigure h X S' := by
  obtain ⟨p, τ, ν, hS, a, ha, b, hb, k, rfl⟩ := hz
  obtain ⟨a', ha', b', hb', k', hS'⟩ := H p τ ν hS rfl
  refine ⟨p, _, _, hS', a / a', div_pos ha ha', b / b', div_pos hb hb', (k - b / b' * k') / a', ?_⟩
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · simp only [map_smul, smul_smul, div_mul_cancel₀ _ ha'.ne']
  · simp only [map_smul, map_add, smul_add, smul_smul, div_mul_cancel₀ _ ha'.ne',
      div_mul_cancel₀ _ hb'.ne', sub_smul]
    abel

/-- A set of frames has at least the ribbons of another one if it has all its frames up to a change
that keeps their oriented planes. -/
theorem frameFigure_subset (H : ∀ p τ ν, S p τ ν →
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ, S' p (a • τ) (b • ν + k • τ)) :
    frameFigure h X S ⊆ frameFigure h X S' :=
  fun _ hz => mem_frameFigure hz fun p τ ν hS _ => H p τ ν hS

end

/-- The frames of the cores in a ball of a foot, read in space and in the coordinates of the
ball. -/
theorem Region.isFrame_apply_iff {R : Region} {n : ℕ} {g : Fin n → ℝ × ℝ → R.Front}
    {φ : AttachingMap} (hφ : φ ∈ R.feet) {e : Bool} {v : Space} (hv : v ∈ closedBall (0 : Space) 2)
    {τ ν : Space} : R.IsFrame id g (φ e v) τ ν ↔ ∃ τ' ν', R.IsFrame (φ e) g v τ' ν' ∧
      fderiv ℝ (φ e) v τ' = τ ∧ fderiv ℝ (φ e) v ν' = ν := by
  have hc := R.isFeet.contDiff φ hφ e
  constructor
  · rintro ⟨i, s, k, hk, hkg, hks, rfl, rfl⟩
    obtain ⟨κ, h1, h2, h3⟩ := exists_ball_lift hφ e hv hk hks
    have h4 : k =ᶠ[𝓝 (s, 0)] φ e ∘ κ := h3.mono fun _ h => h.symm
    have h5 : fderiv ℝ k (s, 0) = (fderiv ℝ (φ e) v).comp (fderiv ℝ κ (s, 0)) := by
      rw [h4.fderiv_eq, fderiv_comp _ (hc.differentiable (by simp) _)
        (h1.differentiableAt (by simp)), h2]
    exact ⟨_, _, ⟨i, s, κ, h1, (h3.and hkg).mono fun z hz => by rw [hz.1]; exact hz.2, h2, rfl,
      rfl⟩, by rw [h5]; rfl, by rw [h5]; rfl⟩
  · rintro ⟨τ', ν', hf, rfl, rfl⟩
    exact hf.apply (a := id) hc

end FurtherNotions.RelativeHandlebody

end
