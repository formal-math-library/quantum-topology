/-
Slices which contain a solid torus round a component of the link and a ball.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Oriented
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Along
import Canon.Lemmas.FurtherProofs.SingularCube.Changes
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TongueEnd

/-!
# Hosts of the changes of a crossing

The three changes of a crossing are invertible because of a component of the link on which the arc
ends.  A solid torus round this component and the ball of the changes are joined by a tongue.  Over
this place the slices of different links are the same, and so are the changes.

## Main definitions

* `FurtherProofs.SingularCube.IsHost`: slices which contain this place.
* `FurtherProofs.SingularCube.IsPlaceMap`: isomorphisms between two such slices over the place.
* `FurtherProofs.SingularCube.IsHostChange`: changes in the ball.
* `FurtherProofs.SingularCube.ShowsPicture`, `FurtherProofs.SingularCube.ShowsChanges`: the
  picture in the ball and the three changes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (polarTurn)

/-- The isometry `U` of the quaternions is that by which the map `j` acts on functions and self-dual
two-forms at the point `x`. -/
def MetricFrame.IsFormMapAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
    (T' : MetricFrame I' X' 4) (T : MetricFrame I X 4) (j : OpenPartialHomeomorph X' X) (x : X')
    (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∃ e, OrbifoldSpace.IsLift j x e ∧ U = polarTurn (T'.cover.derivMatrix T.cover e (lift x))

end FurtherProofs.Orbifold

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}

/-- **Hosts.**  The orbifold `X` is the manifold `Y`, oriented by the frames `S`, with the cone
angle `π` along a link.  The map `Ψ` puts the place of the changes into `Y`, so that the link meets
it in the core of the solid torus and in the ball only.  In the solid torus the bundle is that of
the two coordinates, and in the ball it is that of the functions and one-forms. -/
structure IsHost (F : QuaternionBundle T) (S : InstantonKnot.MetricFrame (𝓡 3) Y 3)
    (C : ConeStructure (𝓡 3) Y) (q : X ≃ₜ Y) (ε m : ℝ) (Ψ : Circle × ℂ → Y) : Prop where
  isLocalDiffeomorphAt (x : X) :
    OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold C) (𝓡 3) (𝓡 3) q x
  det_pos {y : Cover (𝓡 3) X} : y ∈ regular → 0 < (T.cover.derivMatrix S (q ∘ proj) y).det
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ
  injective : Injective Ψ
  exists_orientation : ∃ o : Manifold.Orientation (𝓡 3) Y, S.IsOriented o ∧
    (Orientation.euclidean 3).Preserves o fun p => Ψ (tonguePoint 1 p)
  eq_zero_or {x : Circle × ℂ} : x ∈ place ε m → Ψ x ∈ C.zeros →
    x.2 = 0 ∨ x ∈ tonguePoint ε '' closedBall 0 m
  exists_isHopfAlong : ∃ j : OpenPartialHomeomorph (Circle × ℂ) X,
    (∀ x, ‖x.2‖ ≤ 1 → x ∈ j.source) ∧ (∀ x ∈ j.source, q (j x) = Ψ x) ∧
      ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
        (Orientation.euclidean 3).Preserves o (tonguePoint 1) →
          F.IsHopfAlong o (fun x => (x.2, x.1)) j
  exists_agreesAlong : ∃ (O : Set X) (hO : IsOpen O),
    (∀ p, ‖p‖ ≤ m → q.symm (Ψ (tonguePoint ε p)) ∈ O) ∧
      T.formAlgebra.AgreesAlong F.toMetricBundle (.ofSet O hO)

variable {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [SigmaCompactSpace Y']
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace (𝓡 3) X'] {T' : MetricFrame (𝓡 3) X' 3}

/-- The map `e` and the isometries `V` are an isomorphism between two hosts over the place.  In the
ball it is that of the functions and one-forms. -/
structure IsPlaceMap (F : QuaternionBundle T) (F' : QuaternionBundle T') (q : X ≃ₜ Y)
    (q' : X' ≃ₜ Y') (ε m : ℝ) (Ψ : Circle × ℂ → Y) (Ψ' : Circle × ℂ → Y')
    (e : OpenPartialHomeomorph X X') (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  mem_source {x : Circle × ℂ} : x ∈ place ε m → q.symm (Ψ x) ∈ e.source
  exists_eq {x : X} : x ∈ e.source → ∃ y, Ψ y = q x ∧ Ψ' y = q' (e x)
  isPositive : T.IsPositive T' e
  map_mul (x : X) (p q : ℍ[ℝ]) : V x (p * q) = V x p * V x q
  isCovered : F.IsCovered F'.toMetricBundle e V
  isFormMapAt (t : ℝ) {p : EuclideanSpace ℝ (Fin 3)} : ‖p‖ ≤ m → T.cylinder.IsFormMapAt T'.cylinder
    ((OpenPartialHomeomorph.refl ℝ).prod e) (t, q.symm (Ψ (tonguePoint ε p)))
      (V (q.symm (Ψ (tonguePoint ε p))))

variable {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}

/-- **Changes in the ball** of a host, from the time `a` to the time `b`.  At other times and at the
other points of the place nothing changes.  In the ball the bundle is always that of the functions
and self-dual two-forms. -/
structure IsHostChange (F : QuaternionBundle T) (G : QuaternionBundle R)
    (S : InstantonKnot.MetricFrame (𝓡 3) Y 3) (q : X ≃ₜ Y) (ε m : ℝ) (Ψ : Circle × ℂ → Y)
    (a b : ℝ) : Prop where
  isPositiveOver : R.IsPositiveOver S.cylinder
  exists_isIdentification : ∃ j : OpenPartialHomeomorph (ℝ × X) (ConeManifold D),
    (∀ p ∈ j.source, j p = (p.1, q p.2)) ∧ (∀ t ∈ Ioo (a - 4) (b + 4), ∀ x ∈ place ε m,
      (t ∈ Icc a b → x ∉ tonguePoint ε '' closedBall 0 1) → (t, q.symm (Ψ x)) ∈ j.source) ∧
      T.cylinder.IsIdentification R j ∧ F.cylinder.AgreesAlong G.toMetricBundle j
  exists_agreesAlong : ∃ (O : Set (ConeManifold D)) (hO : IsOpen O),
    (∀ t ∈ Ioo (a - 4) (b + 4), ∀ p, ‖p‖ ≤ m → (t, Ψ (tonguePoint ε p)) ∈ O) ∧
      R.selfDualAlgebra.AgreesAlong G.toMetricBundle (.ofSet O hO)

/-- In the ball the link has the picture `d - 1`, with the angles of the equations `Q`. -/
def ShowsPicture (Q : SaddleEquations) (d : ZMod 3) (C : ConeStructure (𝓡 3) Y) (ε m : ℝ)
    (Ψ : Circle × ℂ → Y) : Prop :=
  ∀ (p : EuclideanSpace ℝ (Fin 3)) (k : C.Index), ‖p‖ ≤ m → Ψ (tonguePoint ε p) ∈ C.source k →
    IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun p => C.equation k (Ψ (tonguePoint ε p)))
      (Q.still (d - 1)) p

/-- In the ball the three changes of a crossing take place at the times `τ 2`, `τ 1` and `τ 0`, with
the angles of the equations `Q`.  They begin and end with the picture `d - 1`. -/
def ShowsChanges (Q : SaddleEquations) (d : ZMod 3)
    (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)) (ε m : ℝ) (Ψ : Circle × ℂ → Y)
    (τ : Fin 3 → ℝ) : Prop :=
  ∀ (i : Fin 3) (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (k : D.Index),
    t ∈ Ioo (τ 2 - 6) (τ 0 + 7) → (∀ l, (i < l → τ l + 1 < t) ∧ (l < i → t < τ l)) → ‖p‖ ≤ m →
      (t, Ψ (tonguePoint ε p)) ∈ D.source k → IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (fun x => D.equation k (x.1, Ψ (tonguePoint ε x.2)))
        (fun x => Q.moving (d + (i : ℕ)) (x.1 - τ i, x.2)) (t, p)

end FurtherProofs.SingularCube
