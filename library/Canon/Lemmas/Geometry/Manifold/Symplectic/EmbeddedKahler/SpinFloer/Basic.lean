/-
Signs of holomorphic strips from spin structures of two Lagrangian submanifolds.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.Links5.ModelEnds
import Canon.Manifold.RigidSpinStructure
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Signs of strips from spin structures

Let two Lagrangian submanifolds of a Kähler manifold have spin structures and meet transversely.
Every rigid strip between them then has a sign, once a choice has been made at each common point.

At a common point a frame of the second submanifold is turned, through Lagrangian planes, into a
frame of the first.  Along a strip there is a complex linear frame of the manifold that ends at
these turning frames and consists, on the two edges, of frames of the submanifolds that the spin
structures carry from one common point to the other.  In this frame the linearised equation becomes,
after the almost complex structures have been deformed to the complex structure,
`∂ξ/∂s + i ∂ξ/∂t + S ξ = 0` for functions `ξ` with real boundary values, where the ends of `S` are
known.  A coherent orientation of these operators in the sense of Floer and Hofer orients the
linearised equation, and so gives the strip its sign.

## Main definitions

* `SpinFloer.SpinSubmanifold T`: a spin structure of the submanifold `T`.
* `SpinFloer.Caps`: the choices at the common points.
* `SpinFloer.IsSpinFrame`: the frames along a strip.
* `SpinFloer.HasStripSign`, `SpinFloer.stripCount`: the signs of the rigid strips and their sums.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open Manifold (OrientedFrameBundle RigidSpinStructure IsSmoothEmbedding)
open unitInterval (sigmoid)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

variable (d) in
/-- A spin structure of the subset `T` of the manifold `M`, a submanifold of half the dimension:
`T` is the image of an oriented manifold with a spin structure under a smooth embedding. -/
structure SpinSubmanifold (T : Set M) where
  /-- The manifold. -/
  S : Type
  [topology : TopologicalSpace S]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
  [isManifold : IsManifold (𝓡 d) ∞ S]
  /-- Its embedding. -/
  incl : S → M
  isSmoothEmbedding : IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin d → ℂ) ∞ incl
  range_eq : range incl = T
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡 d) S
  /-- The spin structure. -/
  spin : RigidSpinStructure orientation

namespace SpinSubmanifold

variable {T : Set M} (A : SpinSubmanifold d T)

instance : TopologicalSpace A.S := A.topology

instance : ChartedSpace (EuclideanSpace ℝ (Fin d)) A.S := A.chartedSpace

instance : IsManifold (𝓡 d) ∞ A.S := A.isManifold

/-- The positive frames of the submanifold. -/
abbrev Frame : Type := OrientedFrameBundle A.orientation

/-- The complex linear frame of the manifold `M` that extends a frame of the submanifold. -/
def complexFrame (f : A.Frame) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ∑ k : Fin d, (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ).smulRight
    (mfderiv (𝓡 d) 𝓘(ℝ, Fin d → ℂ) A.incl f.1.1 (f.vec (Fin.cast (by simp) k)) : Fin d → ℂ)

/-- Along the curve `m` in the submanifold the vectors `F t v` are those of positive frames that the
spin structure carries from `f` at the time `-∞` to `g` at the time `+∞`. -/
def IsSpinEdge (f g : A.Frame) (m : ℝ → M) (F : ℝ → (Fin d → ℂ) → Fin d → ℂ) : Prop :=
  ∃ γ : Path f g, A.spin.toFun γ = 1 ∧ ∀ t, A.incl (γ (sigmoid t)).1.1 = m t ∧
    ∀ v, F t v = A.complexFrame (γ (sigmoid t)) v

end SpinSubmanifold

variable {T₀ T₁ : Set M}

/-- The choices at the common points of two Lagrangian submanifolds with spin structures: a frame
of the second turns into a frame of the first, its vectors through the angles `angle`, none a
multiple of `π`.  So a path of Lagrangian planes with frames joins the two tangent spaces.  The spin
structures carry the frames at one point to those at any other along some path of frames. -/
structure Caps (A₀ : SpinSubmanifold d T₀) (A₁ : SpinSubmanifold d T₁) where
  /-- The frame of the first submanifold. -/
  fst : ↥(T₀ ∩ T₁) → A₀.Frame
  /-- The frame of the second submanifold. -/
  snd : ↥(T₀ ∩ T₁) → A₁.Frame
  /-- The angles. -/
  angle : ↥(T₀ ∩ T₁) → Fin d → ℝ
  incl_fst : ∀ x, A₀.incl (fst x).1.1 = x
  incl_snd : ∀ x, A₁.incl (snd x).1.1 = x
  isGeneric : ∀ x, IsGeneric (angle x)
  rotation : ∀ x v,
    A₀.complexFrame (fst x) v = A₁.complexFrame (snd x) (TR.endRotation (angle x) 1 v)
  exists_fst : ∀ x y, ∃ γ : Path (fst x) (fst y), A₀.spin.toFun γ = 1
  exists_snd : ∀ x y, ∃ γ : Path (snd x) (snd y), A₁.spin.toFun γ = 1

/-- The field `G` changes the frame of `r` to a complex linear one that consists, on the edges, of
frames that the spin structures carry from the ones chosen at `x` to those at `y`, and that at the
ends turns from the frame of the second submanifold to that of the first with the chosen angles, at
the right end with `k` full turns more. -/
structure IsSpinFrame {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} (c : Caps A₀ A₁)
    (r : StripRep d M) (x y : ↥(T₀ ∩ T₁)) (k : ℤ)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G strip
  bijective : ∀ p ∈ strip, Bijective (G p)
  map_smul_I : ∀ p ∈ strip, ∀ v,
    r.frame p (G p (Complex.I • v)) = Complex.I • r.frame p (G p v)
  edge_fst : A₀.IsSpinEdge (c.fst x) (c.fst y) (fun t => r.map (1, t))
    fun t v => r.frame (1, t) (G (1, t) v)
  edge_snd : A₁.IsSpinEdge (c.snd x) (c.snd y) (fun t => r.map (0, t))
    fun t v => r.frame (0, t) (G (0, t) v)
  left : ConvergesAtEnd (fun p => (r.frameInChart (x : M) p).comp (G p)) (fun s =>
    ((A₁.complexFrame (c.snd x)).restrictScalars ℝ).comp (TR.endRotation (c.angle x) s)) (-1)
  right : ConvergesAtEnd (fun p => (r.frameInChart (y : M) p).comp (G p)) (fun s =>
    ((A₁.complexFrame (c.snd y)).restrictScalars ℝ).comp
      (TR.endRotation (shiftEnd k (c.angle y)) s)) 1

/-- The framing `b` of the operator of `r` for the path `J` of almost complex structures has the
sign `ε`: the path is deformed to the complex structure, which carries `b` to a framing `f` there up
to the sign `σ`, and in a spin frame `f` has the sign that `sgn` gives to it. -/
def HasFramingSign {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} (c : Caps A₀ A₁)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (x y : ↥(T₀ ∩ T₁)) (r : StripRep d M)
    (b : StripBorder d) (ε : ℤ) : Prop :=
  ∃ k G f σ, IsSpinFrame c r x y k G ∧
    f.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d) (stripForms d) ∧
    TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d) f b σ ∧
    ε = σ * sgn (gaugePotential r G) (changeBorder G (fun p => Ring.inverse (G p)) f)

/-- The orbit `O` of rigid `J`-holomorphic strips in the class `φ` has the sign `ε`: for a strip of
the orbit and a frame along it the linearised operator has a framing with no unknown and one
equation that is positive on the velocity of translation, which spans the kernel, and `ε` is the
sign of this framing.

See more: seidel-smith-link-invariant-symplectic p.30 -/
def HasStripSign {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} (c : Caps A₀ A₁)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) {x y : ↥(T₀ ∩ T₁)} (φ : WhitneyClass T₀ T₁ (x : M) y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, M)) (ε : ℤ) : Prop :=
  O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J T₀ T₁ (x : M) y φ ∧
  ∃ u ∈ O, ∃ (r : StripRep d M) (b : StripBorder d), r.IsSmoothlyOver φ ∧
    (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧ r.IsLinearization J ∧
    b.m = 0 ∧ b.n = 1 ∧
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
    (∃ v ∈ stripSections d, r.IsTranslationVelocity J v ∧ CoherentOrientation.IsPositiveOn b v) ∧
    HasFramingSign c sgn J x y r b ε

open Classical in
/-- The sign of an orbit of strips; zero if it has none. -/
def stripSign {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} (c : Caps A₀ A₁)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) {x y : ↥(T₀ ∩ T₁)} (φ : WhitneyClass T₀ T₁ (x : M) y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, M)) : ℤ :=
  if HasStripSign c sgn J φ O 1 then 1 else if HasStripSign c sgn J φ O (-1) then -1 else 0

/-- The number of the rigid strips from `x` to `y`, counted with their signs. -/
def stripCount {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} (c : Caps A₀ A₁)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (x y : ↥(T₀ ∩ T₁)) : ℤ :=
  ∑ᶠ φ : WhitneyClass T₀ T₁ (x : M) y,
    ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J T₀ T₁ (x : M) y φ, stripSign c sgn J φ O

/-- The Floer differential over the ring `R` with the signs of the spin structures: a common point
`y` goes to the sum of the common points `x` weighted by the signed number of the rigid strips from
`x` at `-∞` to `y` at `+∞`.

See more: seidel-smith-link-invariant-symplectic p.30 -/
def differential {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} (c : Caps A₀ A₁)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (R : Type*) [CommRing R] :
    (↥(T₀ ∩ T₁) →₀ R) →ₗ[R] (↥(T₀ ∩ T₁) →₀ R) :=
  Finsupp.linearCombination R fun y => ∑ᶠ x : ↥(T₀ ∩ T₁),
    Finsupp.single x (stripCount c sgn J x y : R)

end SpinFloer
