/-
Kuperberg's extension of the combing of a diagram, in the steps of the source.
-/
import Canon.Kuperberg.Presentation

/-!
# The extension of a combing in five steps

Kuperberg extends the combing of a Heegaard diagram to the 3-manifold in five steps. At the base
point of a circle it points towards the disc of the circle; on every disc it is a fan which leaves
the base point; the corners of the two balls that remain are smoothed; on these balls it is a fan
which leaves a small ball `B₂` around the singularity of index `2`; and `B₂` is filled by the
ambidextrous combing, the mean of the left-invariant and the right-invariant combing of the
3-sphere. Where a fan meets vectors which are given before, the two are interpolated.

A framed diagram presents a framing (`Kuperberg.IsPresentedFraming`) if the first vector nowhere
points against the fans of the two balls. Here it is equal to the fans, away from the places of the
interpolations.

## Main definitions

* `Kuperberg.IsSteppedFan F B S γ ε χ Θ N V`: the steps on the handlebody `B`.
* `Kuperberg.IsFiveStepExtension o F G H₁ H₂ α β χ Θ₁ Θ₂ N V`: the mean of the framings `F` and `G`
  is the extension of its values on the Heegaard surface in five steps.

## Main result

* `Kuperberg.IsFiveStepExtension.isPresentedFraming`: it is presented by the diagram.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Kuperberg

open IsPresentedFraming

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- The first four steps of the extension of a combing, on the handlebody `B`: off the surface the
first vector field of the frame field `F = (b₁, b₂, b₃)` is made of fans. As in
`Kuperberg.IsPresentedFraming.IsFan`, the surface is `B ∩ S`, the circles `γ` bound discs in `B`,
and the sign `ε` is `1` for the upper handlebody and `-1` for the lower one. The unit ball of the
chart `χ` is the ball `B₂` around the singularity of index `2`.

The interpolations take place in `N` and `V`. The two sets are free here, but the extension exists
for every neighbourhood `N` of the surface and of `B₂`, and every neighbourhood `V` of these and of
the discs (`Kuperberg.IsPresentedFraming.exists_isFiveStepExtension`).

See more: kuperberg-noninvolutory-hopf p.10
See more: kuperberg-noninvolutory-hopf p.11 -/
structure IsSteppedFan (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (B S : Set M)
    {g : ℕ} (γ : Fin g → Circle → M) (ε : ℝ) (χ Θ : EuclideanSpace ℝ (Fin 3) → M) (N V : Set M) :
    Prop where
  /-- The map `Θ` spreads a half space over the handlebody, cut along discs; its vertical lines form
  a fan which leaves `B₂` and arrives at the discs and the surface from the inside. Between this fan
  and the vectors on the discs, on the surface and in `B₂` there is an interpolation, so `b₁`
  nowhere points against the fan. -/
  isFan : IsFan F B S γ ε (fun q => χ (!₂[0, ε / 2, 0] + q)) Θ
  /-- On every disc, outside `N`, the vector field `b₁` is the fan which leaves the base point. -/
  disc : ∃ d : Fin g → ℂ → M,
    (∀ j, (∀ z, ‖z‖ ≤ 1 → ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (d j) z ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (d j) z)) ∧
      InjOn (d j) (closedBall 0 1) ∧ d j '' sphere 0 1 = range (γ j) ∧ d j 1 = γ j 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → d j z ∉ N → ∃ c : ℝ, 0 < c ∧
        F (d j z) (EuclideanSpace.single 0 1) = c • mfderiv 𝓘(ℝ, ℂ) I (d j) z (z - 1 : ℂ)) ∧
    Θ '' {v | 0 < ε * v 2} = (B \ S) \ ⋃ j, d j '' closedBall 0 1
  /-- On the ball that remains, outside `V`, the vector field `b₁` is the fan which leaves `B₂`. -/
  ball : ∀ v, 0 < ε * v 2 → Θ v ∉ V → ∃ c : ℝ, 0 < c ∧
    F (Θ v) (EuclideanSpace.single 0 1) =
      -(ε * c) • mfderiv (𝓡 3) I Θ v (EuclideanSpace.single 2 1)

/-- The formal mean `(F + G) / 2` of two framings of the 3-manifold `M` with orientation `o` is the
extension of its values on the Heegaard surface which Kuperberg constructs in five steps, for the
framed Heegaard diagram `(α, β)` on the splitting of `M` into the lower handlebody `H₁` and the
upper handlebody `H₂`. On each of the two handlebodies the first vector field `b₁` of `F` is made of
the fans of the first four steps, along the map `Θ₁` or `Θ₂` and with interpolations in `N` and `V`;
the ball `B₂` around the singularity of index `2`, the unit ball of the chart `χ`, is filled by the
ambidextrous combing. The sets `N` and `V` are free here; every presented mean is homotopic to such
an extension for arbitrarily small ones (`Kuperberg.IsPresentedFraming.exists_isFiveStepExtension`).

See more: kuperberg-noninvolutory-hopf p.10
See more: kuperberg-noninvolutory-hopf p.11
See more: kuperberg-noninvolutory-hopf p.12 -/
structure IsFiveStepExtension [T2Space M] (o : Manifold.Orientation I M)
    (F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (χ Θ₁ Θ₂ : EuclideanSpace ℝ (Fin 3) → M) (N V : Set M) : Prop where
  isFraming_fst : Manifold.IsFraming o F
  isFraming_snd : Manifold.IsFraming o G
  /-- The restriction of `F` to the surface frames the diagram. -/
  exists_code : ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ),
    IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t
  /-- The ball `B₂` holds the singularity of index `2`. -/
  isSingularBall : IsSingularBall F H₁ H₂ α β χ
  contMDiff_chart : ContMDiff (𝓡 3) I ∞ χ
  injective_chart : Function.Injective χ
  preserves_chart : (Manifold.Orientation.euclidean 3).Preserves o χ
  /-- In the chart the surface is a plane, and the upper handlebody is above it. -/
  mem_iff : ∀ v, (χ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (χ v ∈ H₂ ↔ 0 ≤ v 2)
  /-- The ball `B₂` meets no circle of the diagram. -/
  ne_circle : ∀ v, ‖v‖ ≤ 1 → ∀ (i : Fin g) (z : Circle), χ v ≠ α i z ∧ χ v ≠ β i z
  /-- The steps on the lower handlebody. -/
  lower : IsSteppedFan F H₁ H₂ α (-1) χ Θ₁ N V
  /-- The steps on the upper handlebody. -/
  upper : IsSteppedFan F H₂ H₁ β 1 χ Θ₂ N V
  /-- In `B₂` the first vector field of `F` is the left-invariant field of the 3-sphere. -/
  left_combing : ∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧
    F (χ v) (EuclideanSpace.single 0 1) = c • mfderiv (𝓡 3) I χ v (modelCombing v)
  /-- In `B₂` the first vector field of `G` is the right-invariant field of the 3-sphere, joined to
  that of `F` near the boundary; outside `B₂` the framings `F` and `G` agree. -/
  right_combing : IsPartner o F G χ

/-- The extension in five steps is presented by the diagram. -/
theorem IsFiveStepExtension.isPresentedFraming [T2Space M] {o : Manifold.Orientation I M}
    {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {χ Θ₁ Θ₂ : EuclideanSpace ℝ (Fin 3) → M} {N V : Set M}
    (h : IsFiveStepExtension o F G H₁ H₂ α β χ Θ₁ Θ₂ N V) : IsPresentedFraming o F G H₁ H₂ α β :=
  ⟨h.isFraming_fst, h.isFraming_snd, h.exists_code, χ, h.isSingularBall, ⟨h.contMDiff_chart,
    h.injective_chart, h.preserves_chart, h.mem_iff, h.ne_circle, h.left_combing,
    ⟨Θ₂, h.upper.isFan⟩, Θ₁, by simpa only [neg_div] using h.lower.isFan⟩, h.right_combing⟩

end Kuperberg
