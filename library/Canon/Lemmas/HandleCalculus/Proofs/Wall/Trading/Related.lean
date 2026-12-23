/-
Manifolds related by sums with planes, along chains of diagrams.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Assembly
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.OrientedManifold

/-!
# Manifolds related by planes

Two closed four-manifolds are related by planes when sums of them with planes agree.  If the
manifolds presented by the two diagrams of every step of a chain are related, so are those
presented by its ends.

## Main definitions

* `HandleCalculus.Wall.IsPlanesRelated`: sums with planes agree.

## Main results

* `HandleCalculus.Wall.IsPlanesRelated.trans`: transitivity.
* `HandleCalculus.Wall.exists_closedFour`: closed manifolds over Euclidean space as bordisms.
* `HandleCalculus.Wall.isPlanesRelated_of_chain`: along a chain of diagrams.
-/

open Set Function Manifold
open BordismB (IsProjectivePlaneSum IsStabilisation)
open Kirby (ProjectivePlane)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The complex orientation of the projective plane. -/
private abbrev oP : Manifold.Orientation (𝓡 4) ProjectivePlane := ProjectivePlane.orientation

/-- Sums of `X` and of `Y` with planes of either orientation agree. -/
def IsPlanesRelated (X Y : ClosedFour) : Prop :=
  ∃ (p q p' q' : ℕ) (V : ClosedFour), IsPlanesSum p q X V ∧ IsPlanesSum p' q' Y V

variable {X Y Z : ClosedFour}

/-- No planes. -/
theorem isPlanesSum_zero (e : X.Equiv Y) : IsPlanesSum 0 0 X Y :=
  ⟨X, BordismB.Equiv.refl X, e⟩

/-- Equivalent manifolds are related. -/
theorem IsPlanesRelated.of_equiv (e : X.Equiv Y) : IsPlanesRelated X Y :=
  ⟨0, 0, 0, 0, Y, isPlanesSum_zero e, isPlanesSum_zero (BordismB.Equiv.refl Y)⟩

/-- The relation is symmetric. -/
theorem IsPlanesRelated.symm (h : IsPlanesRelated X Y) : IsPlanesRelated Y X :=
  let ⟨p, q, p', q', V, hX, hY⟩ := h
  ⟨p', q', p, q, V, hY, hX⟩

/-- A sum with one plane is related to the manifold summed. -/
theorem IsPlanesRelated.of_projectivePlaneSum {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (ho : o = oP ∨ o = -oP) (h : IsProjectivePlaneSum o X Y) : IsPlanesRelated X Y := by
  rcases ho with rfl | rfl
  · exact ⟨1, 0, 0, 0, Y, ⟨Y, ⟨X, BordismB.Equiv.refl X, h⟩, BordismB.Equiv.refl Y⟩,
      isPlanesSum_zero (BordismB.Equiv.refl Y)⟩
  · exact ⟨0, 1, 0, 0, Y, ⟨X, BordismB.Equiv.refl X, X, BordismB.Equiv.refl X, h⟩,
      isPlanesSum_zero (BordismB.Equiv.refl Y)⟩

/-- The relation is transitive through a connected manifold. -/
theorem IsPlanesRelated.trans [ConnectedSpace Y.carrier] (h : IsPlanesRelated X Y)
    (h' : IsPlanesRelated Y Z) (hX : ConnectedSpace X.carrier) (hZ : ConnectedSpace Z.carrier) :
    IsPlanesRelated X Z := by
  obtain ⟨p, q, a, b, V, hV, hYV⟩ := h
  obtain ⟨c, d, r, s, U, hYU, hU⟩ := h'
  have := hV.connectedSpace
  have := hU.connectedSpace
  obtain ⟨V₁, hV₁⟩ := exists_planesSum c d V
  obtain ⟨U₁, hU₁⟩ := exists_planesSum a b U
  have h₁ := hYV.add hV₁
  have h₂ := hYU.add hU₁
  rw [add_comm c, add_comm d] at h₂
  exact ⟨p + c, q + d, r + a, s + b, U₁,
    (hV.add hV₁).congr (BordismB.Equiv.refl X) (h₁.unique h₂), hU.add hU₁⟩

/-- A manifold with a stabilisation related to the sphere is stably a sum of planes. -/
theorem IsPlanesStable.of_related {a : ℕ} {X₁ : ClosedFour} (h : IsStabilisation a X X₁)
    (h' : IsPlanesRelated X₁ (BordismB.sphere 3)) : IsPlanesStable X :=
  let ⟨p, q, p', q', V, hX, hS⟩ := h'
  ⟨a, p, q, p', q', X₁, V, h, hX, hS⟩

/-- A closed connected manifold over Euclidean space is a bordism between empty manifolds. -/
theorem exists_closedFour (M : Manifold.OrientedManifold.{0} (𝓡 4)) [CompactSpace M.carrier]
    [ConnectedSpace M.carrier] : ∃ X : ClosedFour, ConnectedSpace X.carrier ∧
      M.orientation.Diffeomorphic X.orientation :=
  ⟨BordismB.ofClosed (OverHalfSpace 4 M.carrier) (OverHalfSpace.orientation 4 M.orientation),
    inferInstanceAs (ConnectedSpace M.carrier), OverHalfSpace.diffeomorph 4 M.carrier ∞,
    ModelChange.preserves_equiv _ _ M.orientation⟩

/-- What is presented is presented up to orientation-preserving diffeomorphism. -/
theorem presents_of_diffeomorphic {D : KirbyDiagram} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] {o : Manifold.Orientation I W}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
    [IsManifold I' ∞ W'] {o' : Manifold.Orientation I' W'} (h : D.Presents W o)
    (e : o.Diffeomorphic o') : D.Presents W' o' :=
  let ⟨D', hi, hD'⟩ := h
  ⟨D', hi, hD'.of_diffeomorphic e⟩

/-- A capping is found among the bordisms between empty manifolds. -/
theorem exists_closedFour_presents {D : KirbyDiagram}
    (h : ∃ M : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace M.carrier ∧
      ConnectedSpace M.carrier ∧ D.Presents M.carrier M.orientation) :
    ∃ X : ClosedFour, ConnectedSpace X.carrier ∧ D.Presents X.carrier X.orientation := by
  obtain ⟨M, _, _, hM⟩ := h
  obtain ⟨X, hX, e⟩ := exists_closedFour M
  exact ⟨X, hX, presents_of_diffeomorphic hM e⟩

/-- A property of both sides of every step is shared by the ends of a chain. -/
theorem iff_of_chain {α : Type*} {P : α → Prop} {step : α → α → Prop}
    (hin : ∀ a b, step a b → P a ∧ P b) {a b : α} (h : Relation.EqvGen step a b) : P a ↔ P b := by
  induction h with
  | rel a b h => exact iff_of_true (hin a b h).1 (hin a b h).2
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **Along a chain.**  If every diagram satisfying `P` presents a connected manifold, any two
presented by one diagram are related and so are those presented by the two sides of a step, then
so are those presented by the two ends of a chain of steps inside `P`. -/
theorem isPlanesRelated_of_chain {P : KirbyDiagram → Prop}
    {step : KirbyDiagram → KirbyDiagram → Prop}
    (hcap : ∀ D, P D → ∃ X : ClosedFour, ConnectedSpace X.carrier ∧
      D.Presents X.carrier X.orientation)
    (hsame : ∀ D (X Y : ClosedFour), P D → ConnectedSpace X.carrier → ConnectedSpace Y.carrier →
      D.Presents X.carrier X.orientation → D.Presents Y.carrier Y.orientation →
        IsPlanesRelated X Y)
    (hin : ∀ D D', step D D' → P D ∧ P D')
    (hstep : ∀ D D' (X Y : ClosedFour), step D D' → ConnectedSpace X.carrier →
      ConnectedSpace Y.carrier → D.Presents X.carrier X.orientation →
      D'.Presents Y.carrier Y.orientation → IsPlanesRelated X Y)
    {D D' : KirbyDiagram} (h : Relation.EqvGen step D D') (hD : P D)
    (hX : ConnectedSpace X.carrier) (hY : ConnectedSpace Y.carrier)
    (hDX : D.Presents X.carrier X.orientation) (hDY : D'.Presents Y.carrier Y.orientation) :
    IsPlanesRelated X Y := by
  have hP : ∀ {A B}, Relation.EqvGen step A B → (P A ↔ P B) := iff_of_chain hin
  induction h generalizing X Y with
  | rel A B h => exact hstep A B X Y h hX hY hDX hDY
  | refl A => exact hsame A X Y hD hX hY hDX hDY
  | symm A B h ih => exact (ih ((hP h).2 hD) hY hX hDY hDX).symm
  | trans A B C h₁ h₂ ih ih' =>
    have hB := (hP h₁).1 hD
    obtain ⟨U, hU, hBU⟩ := hcap B hB
    exact (ih hD hX hU hDX hBU).trans (ih' hB hU hY hBU hDY) hX hY

end HandleCalculus.Wall
