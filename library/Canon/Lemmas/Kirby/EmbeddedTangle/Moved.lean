/-
Framed tangles with disks, moved by isotopies of their box.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.StatementNotions.DrawnTangle

/-!
# Framed tangles with disks up to isotopy

The framing of a tangle matters only up to positive multiples and up to multiples of the velocity:
it chooses a half plane at each point.  An isotopy of the box moves the half planes and the disks.

## Main definitions

* `Kirby.halfPlanes T`: the half planes of a framed tangle.
* `Kirby.IsMoved T 𝒟 T' 𝒟'`: an isotopy of the box carries `T` with the disks `𝒟` to `T'` with `𝒟'`.
* `Kirby.IsDrawable T 𝒟`: it is carried to a Kirby tangle that is drawn by a diagram.
-/

open Function Metric Set TangleB Manifold StatementNotions

noncomputable section

namespace Kirby

variable {a c a₁ c₁ a₂ c₂ : ℕ} {T : FramedTangleB a c} {T₁ : FramedTangleB a₁ c₁}
  {T₂ : FramedTangleB a₂ c₂} {𝒟 𝒟₁ 𝒟₂ : Set (Set (ℝ × ℝ × ℝ))}

/-- The half planes of a framed tangle: the points of the tangle, with the vectors there which are
positive multiples of the framing vector up to multiples of the velocity. -/
def halfPlanes (T : FramedTangleB a c) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ ν v, (q.1, ν) ∈ T.framing ∧ (q.1, v) ∈ T.orientedCarrier ∧
    ∃ s r : ℝ, 0 < s ∧ q.2 = s • ν + r • v}

/-- An isotopy with compact support in the open box carries the framed tangle `T` to `T₁`, up to the
parametrisation and to the choice of the framing vectors in their half planes, and the sets in `𝒟`
to those in `𝒟₁`. -/
def IsMoved (T : FramedTangleB a c) (𝒟 : Set (Set (ℝ × ℝ × ℝ))) (T₁ : FramedTangleB a₁ c₁)
    (𝒟₁ : Set (Set (ℝ × ℝ × ℝ))) : Prop :=
  T₁.width = T.width ∧ T₁.height = T.height ∧ ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
    IsSupportedFamily (openBox T.width T.height) Θ ∧
      pushPair (Θ 1) '' T.orientedCarrier = T₁.orientedCarrier ∧
      pushPair (Θ 1) '' halfPlanes T = halfPlanes T₁ ∧ (Θ 1 '' ·) '' 𝒟 = 𝒟₁

theorem pushPair_comp {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : pushPair (g ∘ f) = pushPair g ∘ pushPair f := by
  ext1 q
  simp only [pushPair, comp_apply, fderiv_comp q.1 (hg _) (hf _), ContinuousLinearMap.comp_apply]

theorem IsMoved.refl (T : FramedTangleB a c) (𝒟 : Set (Set (ℝ × ℝ × ℝ))) : IsMoved T 𝒟 T 𝒟 := by
  have h : pushPair (fun p => p) = id := by
    ext1 q
    simp [pushPair]
  exact ⟨rfl, rfl, _, .refl _, by simp [h], by simp [h], by simp⟩

theorem IsMoved.trans (h₁ : IsMoved T 𝒟 T₁ 𝒟₁) (h₂ : IsMoved T₁ 𝒟₁ T₂ 𝒟₂) :
    IsMoved T 𝒟 T₂ 𝒟₂ := by
  obtain ⟨hw₁, hh₁, Θ₁, hΘ₁, ho₁, hf₁, hd₁⟩ := h₁
  obtain ⟨hw₂, hh₂, Θ₂, hΘ₂, ho₂, hf₂, hd₂⟩ := h₂
  rw [hw₁, hh₁] at hΘ₂
  have h : pushPair (fun p => Θ₂ 1 (Θ₁ 1 p)) = pushPair (Θ₂ 1) ∘ pushPair (Θ₁ 1) :=
    pushPair_comp ((hΘ₁.contDiff 1).differentiable (by simp))
      ((hΘ₂.contDiff 1).differentiable (by simp))
  refine ⟨hw₂.trans hw₁, hh₂.trans hh₁, fun t p => Θ₂ t (Θ₁ t p), hΘ₂.comp hΘ₁, ?_, ?_, ?_⟩
  · rw [h, image_comp, ho₁, ho₂]
  · rw [h, image_comp, hf₁, hf₂]
  · rw [← hd₂, ← hd₁, image_image]
    simp only [image_image]

/-- The framed tangle `T` with the disks `𝒟` is carried, by an isotopy of the box, to a Kirby tangle
with vertical ends which is drawn by a diagram. -/
def IsDrawable (T : FramedTangleB a c) (𝒟 : Set (Set (ℝ × ℝ × ℝ))) : Prop :=
  ∃ (k l : ℕ) (D : KirbyDiagram k l) (a₁ c₁ m : ℕ) (K : KirbyTangle a₁ c₁ m), Draws D K ∧
    K.toTangleB.HasVerticalEnds ∧
      IsMoved T 𝒟 K.toFramedTangleB (range fun i => K.disk i '' closedBall 0 1)

end Kirby

end
