/-
Fillings of the product of two spheres that are straight near the two spheres at infinity.
-/
import Canon.Knot.Framed
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.Stereographic
import Canon.Lasagna.HomologyClass
import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Lasagna.SphereSquare.Coordinates
import Canon.Manifold.Orientation.Prod

/-!
# Normal fillings of `S² × S²` and their links

A normal filling of `S² × S²` has its balls in a bidisc of the plain chart and consists outside
it of flat discs, transverse to the two spheres at infinity, with constant normal vectors.  On
the sphere at infinity of the plain chart the discs cut out the end link: a strand for each disc
through `{north} × S²` and a meridian for each disc through the antidiagonal.

## Main definitions

* `Lasagna.SphereSquare.EndData`: the places, normal vectors and directions of the discs.
* `Lasagna.SphereSquare.EndData.IsNormalFilling`: normal fillings.
* `Lasagna.SphereSquare.EndData.IsEndLink`: end links.
* `Lasagna.SphereSquare.IsShownBy`: the sphere link is, up to a diffeomorphism of the sphere,
  the mirror image of the framed link.
* `Lasagna.SphereSquare.HasFramingNumber`: the total linking number with the push-off.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set

noncomputable section

namespace Lasagna.SphereSquare

/-- The product orientation of `S² × S²`. -/
abbrev productOrientation : Manifold.Orientation ((𝓡 2).prod (𝓡 2))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)

/-- The behaviour of a surface near the two spheres at infinity: beyond the bidisc of radius
`radius` it consists of `k₁` discs `w = fibre a` through `{north} × S²` and `k₂` discs
`x = antidiag b` through the antidiagonal, with normal vectors `fibreVec a` and `antidiagVec b`,
oriented as the complex discs when the sign is `1` and oppositely when it is `-1`. -/
structure EndData (k₁ k₂ : ℕ) where
  /-- The radius of the bidisc. -/
  radius : ℝ
  /-- The values of `w` on the discs through `{north} × S²`. -/
  fibre : Fin k₁ → ℂ
  /-- Their normal vectors, in the direction of `w`. -/
  fibreVec : Fin k₁ → ℂ
  /-- Their signs. -/
  fibreSign : Fin k₁ → ℝ
  /-- The values of `x` on the discs through the antidiagonal. -/
  antidiag : Fin k₂ → ℂ
  /-- Their normal vectors, in the direction of `x`. -/
  antidiagVec : Fin k₂ → ℂ
  /-- Their signs. -/
  antidiagSign : Fin k₂ → ℝ
  /-- Different discs through `{north} × S²` differ. -/
  fibre_injective : Function.Injective fibre
  /-- Different discs through the antidiagonal differ. -/
  antidiag_injective : Function.Injective antidiag
  /-- The normal vectors are not zero. -/
  fibreVec_ne_zero : ∀ a, fibreVec a ≠ 0
  /-- The normal vectors are not zero. -/
  antidiagVec_ne_zero : ∀ b, antidiagVec b ≠ 0
  /-- The signs are `1` or `-1`. -/
  fibreSign_eq : ∀ a, fibreSign a = 1 ∨ fibreSign a = -1
  /-- The signs are `1` or `-1`. -/
  antidiagSign_eq : ∀ b, antidiagSign b = 1 ∨ antidiagSign b = -1
  /-- The radius is large. -/
  four_lt_radius : 4 < radius
  /-- The radius is large against the places of the discs. -/
  fibre_lt : ∀ a, 4 * (‖fibre a‖ + 1) < radius
  /-- The radius is large against the places of the discs. -/
  antidiag_lt : ∀ b, 4 * (‖antidiag b‖ + 1) < radius

namespace EndData

variable {k₁ k₂ : ℕ} (D : EndData k₁ k₂)

/-- The disc through `{north} × S²`, in the chart along it. -/
def fibreDisc (a : Fin k₁) : Set (ℂ × ℂ) := {z | ‖z.1‖ < D.radius⁻¹ ∧ z.2 = D.fibre a}

/-- The disc through the antidiagonal, in the chart along it. -/
def antidiagDisc (b : Fin k₂) : Set (ℂ × ℂ) := {z | z.1 = D.antidiag b ∧ ‖z.2‖ < D.radius⁻¹}

/-- The filling is **normal** with ends `D`: its balls lie in the open bidisc, its surface is
outside the closed bidisc exactly the discs of `D`, with their orientations and normal vectors. -/
structure IsNormalFilling {ι : Type} [Finite ι] {L : ι → SphereLink}
    (F : Filling productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) L) :
    Prop where
  /-- The balls lie in the bidisc. -/
  image_subset : ∀ i, (F.ball i).image ⊆ plainChart '' {z | ‖z.1‖ < D.radius ∧ ‖z.2‖ < D.radius}
  /-- Outside the bidisc the surface consists of the discs. -/
  carrier_diff : F.surface.carrier \ plainChart '' {z | ‖z.1‖ ≤ D.radius ∧ ‖z.2‖ ≤ D.radius} =
    (⋃ a, fibreEndChart '' D.fibreDisc a) ∪ ⋃ b, sectionEndChart '' D.antidiagDisc b
  /-- The orientation of the discs through `{north} × S²`. -/
  fibre_frames : ∀ a, ∀ z ∈ D.fibreDisc a,
    (tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) fibreEndChart ⟨z, ((1, 0) : ℂ × ℂ)⟩,
      tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) fibreEndChart
        ⟨z, (((D.fibreSign a : ℂ) * Complex.I, 0) : ℂ × ℂ)⟩) ∈ F.surface.frames
  /-- The normal vectors of the discs through `{north} × S²`. -/
  fibre_normal : ∀ a, ∀ z ∈ D.fibreDisc a,
    tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) fibreEndChart ⟨z, ((0, D.fibreVec a) : ℂ × ℂ)⟩ ∈
      F.surface.normal
  /-- The orientation of the discs through the antidiagonal. -/
  antidiag_frames : ∀ b, ∀ z ∈ D.antidiagDisc b,
    (tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) sectionEndChart ⟨z, ((0, 1) : ℂ × ℂ)⟩,
      tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) sectionEndChart
        ⟨z, ((0, (D.antidiagSign b : ℂ) * Complex.I) : ℂ × ℂ)⟩) ∈ F.surface.frames
  /-- The normal vectors of the discs through the antidiagonal. -/
  antidiag_normal : ∀ b, ∀ z ∈ D.antidiagDisc b,
    tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) sectionEndChart
      ⟨z, ((D.antidiagVec b, 0) : ℂ × ℂ)⟩ ∈ F.surface.normal

/-- The curves of the end link before projection to the sphere: at `ρ = 1 / radius` the strand of
a disc `w = d` is `(e, ρ y)` with `y` the height at `ξ = ρ ē`, and the meridian of a disc
`x = s` is `(ρ s, e)`, `e` running round the unit circle in the direction of the sign. -/
def endCurve : Fin k₁ ⊕ Fin k₂ → ℝ → ℂ × ℂ
  | .inl a, t => (Complex.exp ((D.fibreSign a * t : ℝ) * Complex.I),
      (D.radius⁻¹ : ℂ) * endHeight
        ((D.radius⁻¹ : ℂ) * conj (Complex.exp ((D.fibreSign a * t : ℝ) * Complex.I))) (D.fibre a))
  | .inr b, t => ((D.radius⁻¹ : ℂ) * D.antidiag b,
      Complex.exp ((D.antidiagSign b * t : ℝ) * Complex.I))

/-- The normal vectors along the curves of the end link: the derivatives of the curves in the
place of the disc, in the direction of its normal vector. -/
def endVec : Fin k₁ ⊕ Fin k₂ → ℝ → ℂ × ℂ
  | .inl a, t => (0,
      let ξ := (D.radius⁻¹ : ℂ) * conj (Complex.exp ((D.fibreSign a * t : ℝ) * Complex.I))
      (D.radius⁻¹ : ℂ) *
        (-(1 + ξ * conj ξ) * conj ξ / (ξ * (D.fibre a * conj ξ + 1) ^ 2)) * D.fibreVec a)
  | .inr b, _ => ((D.radius⁻¹ : ℂ) * D.antidiagVec b, 0)

/-- The link `K` of the sphere is the **end link** of `D`: the radial projections of the curves,
with the images of the normal vectors. -/
def IsEndLink (K : SphereLink) : Prop :=
  K.tangents = {v | ∃ j t, ∃ c : ℝ, 0 < c ∧ v = ⟨unitPoint (D.endCurve j t),
    c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unitPoint (D.endCurve j s)) t (1 : ℝ)⟩} ∧
  K.framing = {v | ∃ j t,
    v = tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint ⟨D.endCurve j t, D.endVec j t⟩}

end EndData

/-- The sphere link `K` is shown by the framed link `L` of `ℝ³`: an orientation-preserving
diffeomorphism of the sphere carries it to the mirror image of `L`, field included. -/
def IsShownBy {n : ℕ} (K : SphereLink)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (K₀ : SphereLink),
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
    K.IsMappedTo g K₀ ∧
    K₀.tangents = {v | ∃ i t, ∃ c : ℝ, 0 < c ∧ v = ⟨L.toLink.mirror.toSphere i t,
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toLink.mirror.toSphere i) t (1 : ℝ)⟩} ∧
    K₀.framing = {v | ∃ i t, v = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
      ⟨L.toLink.mirror i t, Knot.mirrorMap (L.framing i t)⟩}

/-- The total linking number of the framed link `L` with its push-off along the field is `w`. -/
def HasFramingNumber {n : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (w : ℤ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∑ i, ∑ j, Knot.linkingIntegral (L.toFun i) (L.pushoff j δ) = 4 * Real.pi * (w : ℝ)

end Lasagna.SphereSquare

end
