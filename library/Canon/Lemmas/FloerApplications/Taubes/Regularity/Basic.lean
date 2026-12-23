/-
Holomorphic curves in a symplectisation near a given one, for almost complex structures near a
given one.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerApplications.Taubes.LineField

/-!
# Curves near a curve

Let `v` be an immersed holomorphic curve in the symplectisation of a contact three-manifold, with a
frame `e` of its normal bundle.  A curve near it is, up to a reparametrisation, the curve `v` moved
along a section `h e` by a local addition, a map `E` like the exponential map of a metric.  It is
holomorphic for a structure near the given one exactly when the function `h` solves a differential
equation of first order, whose linear part is the normal operator.  The structures are changed by
fields of endomorphisms of the contact planes with trace zero.

If `v` has critical points, then `e` is a section that is nowhere tangent to `v`.  The curves near
`v` with critical points of the same orders are of the same form, once `v` is moved near its
critical points along finitely many other sections.

## Main definitions

* `FarFloer.Taubes.jetSize X f`: the size of a function on the surface and of its derivatives.
* `FarFloer.Taubes.chartPairing z₀ θ f`: the integral of a function against a density in a chart.
* `FarFloer.Taubes.IsEndFrame α J v σ ψ`: the section `ψ` of the contact planes has area one along
  the orbits at the ends of the curve.
* `FarFloer.Taubes.IsFramedCurve α J v σ l e X T A`: an immersed curve with a frame of its normal
  bundle and a vector field, in which the normal operator acts on functions.
* `FarFloer.Taubes.moved E v η`: the curve `v` moved along the section `η`.
* `FarFloer.Taubes.immersedPart v`: the points at which `v` is an immersion.
* `FarFloer.Taubes.IsNear ι v w b`: the map `w` is near the curve `v`.
* `FarFloer.Taubes.IsSmallFunction α J v b h`: the function `h` and its derivatives are small,
  compared with the derivative of the curve.
* `FarFloer.Taubes.IsCarried w v φ`: the map `w` is the curve `v`, reparametrised by `φ`.
* `FarFloer.Taubes.IsNearlyHolomorphic α J w X b`: the tangent planes of `w` are complex up to an
  error `b`.
* `FarFloer.Taubes.sectionVariation`, `structureVariation`: the changes of the equation of `v` under
  a section and under a field of endomorphisms.
* `FarFloer.Taubes.IsTransverseFrame α J v σ l e X T A`: a curve with a section `e` that is nowhere
  tangent to it and a vector field, in which the normal operator acts on functions.
* `FarFloer.Taubes.IsCriticalFamily α J v e X τ`: finitely many sections that move the critical
  values.
* `FarFloer.Taubes.IsStructureField α B`: the field `B` changes the compatible structures.
-/

universe u

open Complex EmbeddedContact HeegaardFloer Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

section Functions

variable {M : Type u} {v : Parametrisation M}

/-- The size of the function `f` on the surface and of its derivatives along `X` and `i X`. -/
def jetSize (X f : v.Domain → ℂ) (z : v.Domain) : ℝ :=
  let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  ‖f z‖ + ‖df (X z)‖ + ‖df (I * X z)‖

/-- The integral of the real part of `θ f` over the chart at `z₀`. -/
def chartPairing (z₀ : v.Domain) (θ : ℂ → ℂ) (f : v.Domain → ℂ) : ℝ :=
  ∫ w, (θ w * f ((chartAt ℂ z₀).symm w)).re

/-- The function `exp (-δ |s|)` of the height `s` of the curve. -/
def heightWeight (v : Parametrisation M) (δ : ℝ) (z : v.Domain) : ℝ :=
  Real.exp (-δ * |(v.map z).1|)

end Functions

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The points of the punctured surface at which the map `v` is an immersion. -/
def immersedPart (v : Parametrisation M) : Set v.Domain :=
  {z ∈ v.interior | Function.Injective (curveDeriv v z)}

/-- The map `w` of the surface of `v` and its derivative differ from `v` and its derivative by at
most `b`, in the vector space in which `M` lies by `ι`; the derivatives are compared with that of
`v`. -/
structure IsNear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : M → F)
    (v : Parametrisation M) (w : v.Domain → ℝ × M) (b : v.Domain → ℝ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w v.interior
  norm_sub_le (z : v.Domain) : z ∈ v.interior →
    ‖((w z).1 - (v.map z).1, ι (w z).2 - ι (v.map z).2)‖ ≤ b z
  norm_mfderiv_le (z : v.Domain) (a : ℂ) : z ∈ v.interior →
    ‖(show ℂ →L[ℝ] ℝ × F from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F)
        (fun z => ((w z).1 - (v.map z).1, ι (w z).2 - ι (v.map z).2)) z) a‖ ≤
      b z * ‖(show ℂ →L[ℝ] ℝ × F from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F)
        (fun z => ((v.map z).1, ι (v.map z).2)) z) a‖

/-- The map `w` of a punctured surface is the map `v` composed with `φ`, and `φ` is smooth where `w`
is an immersion. -/
structure IsCarried (w v : Parametrisation M) (φ : w.Domain → v.Domain) : Prop where
  mapsTo : MapsTo φ w.interior v.interior
  contMDiffAt (z : w.Domain) : z ∈ immersedPart w → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z
  map_apply (z : w.Domain) : z ∈ w.interior → v.map (φ z) = w.map z

variable [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

/-- The smooth section `ψ` of the contact planes spans with `J ψ` the area one at the points of the
orbits to which the ends of `v` tend; `σ` is the sign of the ends. -/
structure IsEndFrame (v : Parametrisation M) (σ : v.Domain → ℤˣ)
    (ψ : (x : M) → TangentSpace (𝓡 3) x) : Prop where
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)
  contact_apply (x : M) : α x (fun _ => ψ x) = 0
  exists_isEnd (p : v.Domain) : p ∈ v.punctures → ∃ C m, v.IsEnd α p (σ p) C m ∧
    ∀ y ∈ C, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1

/-- The immersed holomorphic curve `v` has the frame `e` of its normal bundle and the vector field
`X`, in which the normal operator becomes `f ↦ df(X) + i df(iX) + T f`, with nondegenerate limits
`A` at the punctures. -/
structure IsFramedCurve (v : Parametrisation M) (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ)
    (e : v.Domain → ℝ × Space) (X : v.Domain → ℂ) (T : v.Domain → ℂ →L[ℝ] ℂ)
    (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) : Prop where
  isCurve : v.IsCurve α J
  injective_curveDeriv (z : v.Domain) : z ∈ v.interior → Function.Injective (curveDeriv v z)
  exists_isLineFrame : ∃ (ψ : (x : M) → TangentSpace (𝓡 3) x) (k : v.Domain → ℤ),
    IsEndFrame α J v σ ψ ∧ IsLineFrame α J ψ v (normalPart α J v) σ k e
  isSurfaceField : IsSurfaceField v σ l X
  isSurfacePotential : IsSurfacePotential v σ l T A
  isNondegeneratePotential (p : v.Domain) : p ∈ v.punctures → IsNondegeneratePotential (A p)
  normalOperator_eq (f : v.Domain → ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior →
    normalOperator α J (fun _ : Unit => v) 0 (frameSection α J v e f) =
      frameForm α J v e X (surfaceOperator v X T f)

/-- The map `v` of the surface moved along the section `η`: in the direction of the line by
addition, and in the manifold by the local addition `E`. -/
def moved (E : TangentBundle (𝓡 3) M → M) (v : Parametrisation M) (η : v.Domain → ℝ × Space) :
    Parametrisation M :=
  { v with map := fun z => ((v.map z).1 + (η z).1, E ⟨(v.map z).2, (η z).2⟩) }

/-- The function `h` on the surface of `v` and its derivative have size at most `b`; the derivative
is compared with that of the curve. -/
structure IsSmallFunction (v : Parametrisation M) (b : v.Domain → ℝ) (h : v.Domain → ℂ) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h (immersedPart v)
  norm_le (z : v.Domain) : z ∈ immersedPart v → ‖h z‖ ≤ b z
  norm_mfderiv_le (z : v.Domain) (a : ℂ) : z ∈ immersedPart v →
    ‖(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) a‖ ≤
      b z * metricLength α J (v.map z).2 (curveDeriv v z a)

/-- The section `h e + Σ κ i τ i` along `v`. -/
def motion (v : Parametrisation M) (e : v.Domain → ℝ × Space) {k : ℕ}
    (τ : Fin k → v.Domain → ℝ × Space) (h : v.Domain → ℂ) (κ : EuclideanSpace ℝ (Fin k))
    (z : v.Domain) : ℝ × Space :=
  frameSection α J v e h () z + ∑ i, κ i • τ i z

/-- Where the map `w` is an immersion the structure takes the image of `X` to the tangent plane of
`w`, up to an error `b`.  For `b = 0` the tangent planes are complex lines. -/
def IsNearlyHolomorphic (w : Parametrisation M) (X : w.Domain → ℂ) (b : w.Domain → ℝ) : Prop :=
  ∀ z ∈ immersedPart w, ∃ a : ℂ, metricLength α J (w.map z).2
    (complexStructure α J (w.map z).2 (curveDeriv w z (X z)) - curveDeriv w z a) ≤ b z

/-- The complex number `c` for which the vectors `w` and `c e` at the point `z` of the curve differ
by a tangent vector of the curve. -/
def normalQuotient (v : Parametrisation M) (e : v.Domain → ℝ × Space) (z : v.Domain)
    (w : ℝ × Space) : ℂ :=
  complexQuotient α J (v.map z).2 (normalPart α J v z (e z)) (normalPart α J v z w)

/-- The derivative of the equation `du + J̃ du i = 0` at the curve `v` along the section `η`, on the
vector field `X`, as a multiple of `e` up to tangent vectors of the curve. -/
def sectionVariation (v : Parametrisation M) (e : v.Domain → ℝ × Space) (X : v.Domain → ℂ)
    (η : v.Domain → ℝ × Space) (z : v.Domain) : ℂ :=
  normalQuotient α J v e z (linearisedEquation α J v η z (X z))

/-- The derivative of the same equation when the structure is moved by `exp (t B)`. -/
def structureVariation (v : Parametrisation M) (e : v.Domain → ℝ × Space) (X : v.Domain → ℂ)
    (B : EndomorphismField (𝓡 3) M) (z : v.Domain) : ℂ :=
  let x := (v.map z).2
  let w : Space := v.projDeriv z (I * X z)
  normalQuotient α J v e z (0, B x (J x w) - J x (B x w))

/-- Near `z₀` the section `η` along `v` is a smooth vector field at the points of the curve. -/
def IsPullbackAt (v : Parametrisation M) (η : v.Domain → ℝ × Space) (z₀ : v.Domain) : Prop :=
  ∃ (c : ℝ) (V : (x : M) → TangentSpace (𝓡 3) x),
    (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ᶠ z in 𝓝 z₀, η z = (c, V (v.map z).2)

/-- The holomorphic curve `v` has the section `e`, nowhere tangent to it, and the vector field `X`,
in which the normal operator becomes `f ↦ df(X) + i df(iX) + T f`, with nondegenerate limits `A` at
the punctures. -/
structure IsTransverseFrame (v : Parametrisation M) (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ)
    (e : v.Domain → ℝ × Space) (X : v.Domain → ℂ) (T : v.Domain → ℂ →L[ℝ] ℂ)
    (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) : Prop where
  isCurve : v.IsCurve α J
  isSmoothAlong : IsSmoothAlong v e v.interior
  normalPart_ne_zero (z : v.Domain) : z ∈ immersedPart v → normalPart α J v z (e z) ≠ 0
  isPullbackAt (z₀ : v.Domain) : z₀ ∈ v.interior \ immersedPart v → IsPullbackAt v e z₀ ∧
    ∃ c > 0, ∀ᶠ z in 𝓝[≠] z₀, c ≤ metricLength α J (v.map z).2 (normalPart α J v z (e z))
  exists_turns : ∃ (ψ : (x : M) → TangentSpace (𝓡 3) x) (k : v.Domain → ℤ), IsEndFrame α J v σ ψ ∧
    ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, e z = complexLine α J (v.map z).2
      (normalPart α J v z (0, ψ (v.map z).2)) (endTurn v p (σ p) (k p) z)
  isSurfaceField : IsSurfaceField v σ l X
  isSurfacePotential : IsSurfacePotential v σ l T A
  isNondegeneratePotential (p : v.Domain) : p ∈ v.punctures → IsNondegeneratePotential (A p)
  sectionVariation_eq (f : v.Domain → ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior →
    ∀ z ∈ immersedPart v,
      sectionVariation α J v e X (frameSection α J v e f ()) z = surfaceOperator v X T f z

/-- The sections `τ i` are zero near the punctures, and at the critical points of `v` they and the
multiples of `e` span the tangent spaces. -/
structure IsCriticalFamily (v : Parametrisation M) (e : v.Domain → ℝ × Space) (X : v.Domain → ℂ)
    {k : ℕ} (τ : Fin k → v.Domain → ℝ × Space) : Prop where
  isSmoothAlong (i : Fin k) : IsSmoothAlong v (τ i) v.interior
  tsupport_subset (i : Fin k) : tsupport (τ i) ⊆ v.interior
  isPullbackAt (i : Fin k) (z₀ : v.Domain) : z₀ ∈ v.interior \ immersedPart v →
    IsPullbackAt v (τ i) z₀
  contMDiff_sectionVariation (i : Fin k) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (sectionVariation α J v e X (τ i))
  exists_eq (η : v.Domain → ℝ × Space) : ∃ (κ : Fin k → ℝ) (f : v.Domain → ℂ),
    ∀ z ∈ v.interior \ immersedPart v, η z = frameSection α J v e f () z + ∑ i, κ i • τ i z

/-- The smooth field `B` of endomorphisms of the tangent spaces kills the Reeb vectors, has values
in the contact planes and trace zero.  The structures compatible with the contact form are then
carried to each other by `exp B`. -/
structure IsStructureField (B : EndomorphismField (𝓡 3) M) : Prop where
  contDiffOn (x₀ : M) : ContDiffOn ℝ ∞
    (fun z : Space =>
      let x := (extChartAt (𝓡 3) x₀).symm z
      (tangentCoordChange (𝓡 3) x x₀ x).comp
        ((show Space →L[ℝ] Space from B x).comp (tangentCoordChange (𝓡 3) x₀ x x)))
    (extChartAt (𝓡 3) x₀).target
  apply_reeb (x : M) (w : Space) : Manifold3.IsReebVector α x w → B x w = 0
  contact_apply (x : M) (w : Space) : α x (fun _ => B x w) = 0
  trace_eq_zero (x : M) : LinearMap.trace ℝ Space (show Space →L[ℝ] Space from B x) = 0

end FarFloer.Taubes
