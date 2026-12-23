/-
Fields of complex lines along a curve in a symplectisation, their degrees and their frames.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.FloerApplications.Taubes.SurfaceOperator

/-!
# Fields of complex lines along a curve

The normal planes of an immersed curve in a symplectisation and the contact planes along it are
complex lines in the tangent spaces of the symplectisation.  Such a field of lines is given by
projections that commute with the complex structure.  A section `ψ` of the contact planes
trivialises it near the punctures, and its degree is the number of zeros of a section that is the
projection of `ψ` there.

## Main definitions

* `FarFloer.Taubes.IsLineField α J v Q`: the projections `Q` give a field of complex lines along
  `v`.
* `FarFloer.Taubes.HasLineDegree α J ψ v Q n`: its degree in the trivialisation `ψ` of the ends.
* `FarFloer.Taubes.IsLineFrame α J ψ v Q σ k e`: the section `e` has no zeros, and at the end `p`
  it turns `k p` times against `ψ`.
* `FarFloer.Taubes.contactPart α v`: the projections to the contact planes.
* `FarFloer.Taubes.frameSection`, `frameForm`: functions as sections and forms of type `(0,1)`.
-/

universe u

open BorderedFloer.Strips.Adjunction EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (ψ : (x : M) → TangentSpace (𝓡 3) x) (v : Parametrisation M)
  (Q : v.Domain → ℝ × Space →L[ℝ] ℝ × Space)

/-- The complex multiples of the vector `w` at a point over `x`. -/
def complexLine (x : M) (w : ℝ × Space) : ℂ →L[ℝ] ℝ × Space :=
  Complex.reCLM.smulRight w + Complex.imCLM.smulRight (complexStructure α J x w)

/-- The complex number `c` with `w = c e`, for `w` in the complex line of `e`. -/
def complexQuotient (x : M) (e w : ℝ × Space) : ℂ :=
  ⟨metricForm α J x e w / metricForm α J x e e,
    metricForm α J x (complexStructure α J x e) w / metricForm α J x e e⟩

/-- The section `η` along `v` is smooth on the set `U`. -/
def IsSmoothAlong (η : v.Domain → ℝ × Space) (U : Set v.Domain) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => (η z).1) U ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨(v.map z).2, (η z).2⟩ : TangentBundle (𝓡 3) M)) U

/-- The projections `Q` give a smooth *field of complex lines* along the punctured surface. -/
structure IsLineField : Prop where
  isSmoothAlong {η : v.Domain → ℝ × Space} {U : Set v.Domain} : IsOpen U → U ⊆ v.interior →
    IsSmoothAlong v η U → IsSmoothAlong v (fun z => Q z (η z)) U
  apply_apply {z : v.Domain} : z ∈ v.interior → ∀ w, Q z (Q z w) = Q z w
  apply_complexStructure {z : v.Domain} : z ∈ v.interior → ∀ w,
    Q z (complexStructure α J (v.map z).2 w) = complexStructure α J (v.map z).2 (Q z w)
  finrank_range {z : v.Domain} : z ∈ v.interior → Module.finrank ℝ (Q z).range = 2

/-- The section `η` of the field of lines has the order `n` at `z`, in a frame near `z`. -/
def HasSectionOrder (η : v.Domain → ℝ × Space) (z : v.Domain) (n : ℤ) : Prop :=
  ∃ (e : v.Domain → ℝ × Space) (U : Set v.Domain), IsOpen U ∧ z ∈ U ∧ IsSmoothAlong v e U ∧
    (∀ w ∈ U, e w ≠ 0 ∧ Q w (e w) = e w) ∧
    HasOrder (fun ζ => complexQuotient α J (v.map ((chartAt ℂ z).symm ζ)).2
      (e ((chartAt ℂ z).symm ζ)) (η ((chartAt ℂ z).symm ζ))) (chartAt ℂ z z) n

/-- The integer `n` is the *degree* of the field of lines in the trivialisation `ψ` of the ends: the
orders of a section that is the projection of `ψ` near the punctures add up to `n`. -/
def HasLineDegree (n : ℤ) : Prop :=
  ∃ (η : v.Domain → ℝ × Space) (Z : Finset v.Domain) (d : v.Domain → ℤ), ↑Z ⊆ v.interior ∧
    IsSmoothAlong v η v.interior ∧ (∀ z ∈ v.interior, Q z (η z) = η z) ∧
    (∀ z ∈ v.interior \ Z, η z ≠ 0) ∧ (∀ z ∈ Z, HasSectionOrder α J v Q η z (d z)) ∧
    (∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, η z = Q z (0, ψ (v.map z).2)) ∧
    n = ∑ z ∈ Z, d z

/-- The section `e` of the field of lines is smooth and has no zeros, and near each puncture `p` it
is `exp (2πi k t)` times the projection of `ψ`, where `S + i t` is the coordinate of the end and `k`
the number of turns at `p`. -/
structure IsLineFrame (σ : v.Domain → ℤˣ) (k : v.Domain → ℤ) (e : v.Domain → ℝ × Space) :
    Prop where
  isSmoothAlong : IsSmoothAlong v e v.interior
  apply_eq (z : v.Domain) : z ∈ v.interior → Q z (e z) = e z
  ne_zero (z : v.Domain) : z ∈ v.interior → e z ≠ 0
  eventually_eq (p : v.Domain) : p ∈ v.punctures → ∀ᶠ z in 𝓝[≠] p,
    e z = complexLine α J (v.map z).2 (Q z (0, ψ (v.map z).2)) (endTurn v p (σ p) (k p) z)

/-- The projection to the contact plane at a point of the curve. -/
def contactPart (z : v.Domain) : ℝ × Space →L[ℝ] ℝ × Space :=
  (0 : ℝ × Space →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Space -
    (contactCovector α (v.map z).2).smulRight (reebVector α (v.map z).2)).comp
      (ContinuousLinearMap.snd ℝ ℝ Space))

/-- The section `f e` along `v`, for a function `f` and a section `e`. -/
def frameSection (e : v.Domain → ℝ × Space) (f : v.Domain → ℂ) :
    SectionAlong fun _ : Unit => v := fun _ z =>
  complexLine α J (v.map z).2 (e z) (f z)

/-- The form of type `(0,1)` along `v` with the value `g e` on the vector field `X`. -/
def frameForm (e : v.Domain → ℝ × Space) (X g : v.Domain → ℂ) :
    FormAlong fun _ : Unit => v := fun _ z =>
  (complexLine α J (v.map z).2 (e z)).comp
    ((g z • (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp ((X z)⁻¹ • ContinuousLinearMap.id ℝ ℂ))

/-- The loop `S` in the frame that turns `k` times in a period. -/
def turnedLoop (k : ℤ) (S : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.exp (-(2 * Real.pi * k * t * Complex.I)) •
      (S t).comp (Complex.exp (2 * Real.pi * k * t * Complex.I) • ContinuousLinearMap.id ℝ ℂ) -
    (2 * Real.pi * k) • ContinuousLinearMap.id ℝ ℂ

end FarFloer.Taubes
