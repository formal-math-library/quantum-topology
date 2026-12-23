/-
The faces of the compactified configurations where vertices run together.
-/
import Canon.Lemmas.Jacobi.Invariance.EdgeChart

/-!
# Collisions of vertices

A set `A` of vertices running together, with an anchor `a` that is a leg if `A` has one, gives a
face of the compactified configurations.  A configuration is read as a point of the face: the
entries of the vertices of `A` other than the anchor are the screen, an offset of the parameter
for a leg and a vector for a trivalent vertex, and the other entries are where the vertices are.
The screen counts up to scale, which is fixed by a gauge, a function that grows by `log μ` when
the screen is multiplied by `μ`.

## Main definitions

* `Jacobi.Invariance.Face`: a set of colliding vertices with its anchor.
* `Jacobi.Invariance.Face.config`: the configuration at a scale.
* `Jacobi.Invariance.Face.point`: the same in blow-up coordinates, defined at the scale zero too.
* `Jacobi.Invariance.Face.density`: the form on the face in a gauge.
* `Jacobi.Invariance.Face.window`: one representative of each point of the face.
* `Jacobi.Invariance.tangentForm`: the area swept by the direction of the tangent.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis)
open Compactification (Ambient BlowupSpace contDiff_stereoInv exists_dividedDifference)

variable {t s : ℕ}

/-- A set of colliding vertices with an anchor, a leg if there is one. -/
structure Face (t s : ℕ) where
  /-- The colliding vertices. -/
  A : Finset (Fin t ⊕ Fin s)
  /-- The anchor. -/
  a : Fin t ⊕ Fin s
  a_mem : a ∈ A
  two_le : 2 ≤ A.card
  anchor_leg : ∀ l, Sum.inr l ∈ A → ∃ l', a = Sum.inr l'

/-- A set of at least two vertices is the set of a face. -/
theorem exists_face {A : Finset (Fin t ⊕ Fin s)} (h : 2 ≤ A.card) :
    ∃ F : Face t s, F.A = A := by
  by_cases hl : ∃ l, Sum.inr l ∈ A
  · obtain ⟨l, hl⟩ := hl
    exact ⟨⟨A, Sum.inr l, hl, h, fun _ _ => ⟨l, rfl⟩⟩, rfl⟩
  · obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
    exact ⟨⟨A, a, ha, h, fun l h' => absurd ⟨l, h'⟩ hl⟩, rfl⟩

namespace Face

variable (F : Face t s)

/-- The vertices of the screen. -/
def moving : Finset (Fin t ⊕ Fin s) := F.A.erase F.a

/-- The screen multiplied by a factor. -/
def scale (r : ℝ) (c : Config t s) : Config t s :=
  (fun l => if Sum.inr l ∈ F.moving then r * c.1 l else c.1 l,
    fun i => if Sum.inl i ∈ F.moving then r • c.2 i else c.2 i)

/-- The parameter of an anchor that is a leg. -/
def baseParam (c : Config t s) : ℝ := Sum.elim (fun _ => 0) c.1 F.a

/-- The place of the collision. -/
def basePoint (γ : ℝ → Space) (c : Config t s) : Space := Diagram.knotPosition γ c F.a

/-- The configuration at the scale `r`. -/
def config (γ : ℝ → Space) (r : ℝ) (c : Config t s) : Config t s :=
  (fun l => if Sum.inr l ∈ F.moving then F.baseParam c + r * c.1 l else c.1 l,
    fun i => if Sum.inl i ∈ F.moving then F.basePoint γ c + r • c.2 i else c.2 i)

/-- The vector of a vertex on the screen. -/
def screen (γ : ℝ → Space) (c : Config t s) (v : Fin t ⊕ Fin s) : Space :=
  if v ∈ F.moving then Sum.elim c.2 (fun l => c.1 l • deriv γ (F.baseParam c)) v else 0

/-- The places of the vertices at the scale zero. -/
def collapsed (γ : ℝ → Space) (c : Config t s) (v : Fin t ⊕ Fin s) : Space :=
  if v ∈ F.A then F.basePoint γ c else Diagram.knotPosition γ c v

/-- The points of the face: the screen has distinct points and the places outside the collision
are distinct from it and from one another. -/
def domain (γ : ℝ → Space) : Set (Config t s) :=
  {c | InjOn (F.screen γ c) F.A ∧
    ∀ v w, F.collapsed γ c v = F.collapsed γ c w → v = w ∨ (v ∈ F.A ∧ w ∈ F.A)}

/-- A function that grows by `log μ` when the screen is multiplied by `μ`. -/
structure IsGauge (γ : ℝ → Space) (ρ : Config t s → ℝ) : Prop where
  smooth : ∀ c ∈ F.domain γ, ContDiffAt ℝ ∞ ρ c
  scale : ∀ c ∈ F.domain γ, ∀ μ : ℝ, 0 < μ → ρ (F.scale μ c) = ρ c + Real.log μ

/-- One representative of each point of the face: parameters in one period and the gauge in the
unit interval. -/
def window (γ : ℝ → Space) (ρ : Config t s → ℝ) : Set (Config t s) :=
  {c | c ∈ F.domain γ ∧ (∀ l, Sum.inr l ∉ F.moving → c.1 l ∈ Ico 0 (2 * Real.pi)) ∧
    ρ c ∈ Ioo 0 1}

variable {Γ : CurveFamily} {u₀ : ℝ}

/-- The divided differences of the map into the sphere. -/
def sphereIncr : Space × Space → Space →L[ℝ] Ambient :=
  (exists_dividedDifference contDiff_stereoInv).choose

/-- The divided differences of a curve of the family. -/
def curveIncr (Γ : CurveFamily) (u₀ : ℝ) : ℝ × ℝ → ℝ →L[ℝ] Space :=
  (exists_dividedDifference (Γ.contDiff_curve u₀)).choose

/-- The difference from the anchor divided by the scale. -/
def quotient (Γ : CurveFamily) (u₀ : ℝ) (q : ℝ × Config t s) (v : Fin t ⊕ Fin s) : Space :=
  if v ∈ F.moving then
    Sum.elim q.2.2
      (fun l => curveIncr Γ u₀ (F.baseParam q.2 + q.1 * q.2.1 l, F.baseParam q.2) (q.2.1 l)) v
  else 0

/-- The difference from the anchor in the sphere divided by the scale. -/
def sphereQuotient (Γ : CurveFamily) (u₀ : ℝ) (q : ℝ × Config t s) :
    Option (Fin t ⊕ Fin s) → Ambient
  | none => 0
  | some v => sphereIncr (Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2) v,
      F.basePoint (Γ.curve u₀) q.2) (F.quotient Γ u₀ q v)

/-- The blow-up coordinates at a scale, the scale zero included. -/
def point (Γ : CurveFamily) (u₀ : ℝ) (q : ℝ × Config t s) : BlowupSpace t s :=
  (spherePosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2),
    fun C => if C ⊆ F.A.image some then Compactification.direction C (F.sphereQuotient Γ u₀ q)
      else Compactification.direction C
        (spherePosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2)))

/-- The moved difference of the ends of an edge at a point of the face, divided by the scale if
both ends collide. -/
def edgeDiff (V : Variation Γ u₀) (D : Diagram (Fin t) (Fin s)) (h : HalfEdge (Fin t) (Fin s))
    (q : ℝ × Config t s) : Space :=
  if Diagram.vertexOf h ∈ F.A ∧ Diagram.vertexOf (D.pair h) ∈ F.A then
    fderiv ℝ (V.move q.1) (F.basePoint (Γ.curve u₀) q.2)
      (F.screen (Γ.curve u₀) q.2 (Diagram.vertexOf (D.pair h)) -
        F.screen (Γ.curve u₀) q.2 (Diagram.vertexOf h))
  else
    V.move q.1 (F.collapsed (Γ.curve u₀) q.2 (Diagram.vertexOf (D.pair h))) -
      V.move q.1 (F.collapsed (Γ.curve u₀) q.2 (Diagram.vertexOf h))

/-- The form on a face in a gauge: the form of the moved differences on the vectors of the
coordinates with the differential of the gauge as their components along the parameter. -/
def density (V : Variation Γ u₀) (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) (ρ : Config t s → ℝ)
    (c : Config t s) : ℝ :=
  formValue D hT (fun h => F.edgeDiff V D h (u₀, c))
    (fun h => (fderiv ℝ (F.edgeDiff V D h) (u₀, c) : ℝ × Config t s →ₗ[ℝ] Space))
    (fun b => (fderiv ℝ ρ c (configBasis b), configBasis b))

/-- The weight of a face is the one of the configurations at small scales. -/
def HasWeight (γ : ℝ → Space) (q : (Fin s → ℝ) → ℝ) (qA : Config t s → ℝ) : Prop :=
  ∀ c ∈ F.domain γ, ∀ᶠ r in 𝓝[>] (0 : ℝ), q (F.config γ r c).1 = qA c

end Face

/-- The area form of the sphere on the motions of the direction of the tangent along the curve and
along the family. -/
def tangentForm (Γ : CurveFamily) (u θ : ℝ) : ℝ :=
  Manifold.solidAngleForm (deriv (Γ.curve u) θ)
    ![deriv (deriv (Γ.curve u)) θ, deriv (fun u => deriv (Γ.curve u) θ) u]

end Jacobi.Invariance
