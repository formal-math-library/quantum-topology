/-
Families of spheres in three-manifolds and groups of diffeomorphisms moving them.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Sphere
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Families of spheres

The uniqueness of readings of a node compares two families of spheres in the level, each cutting
it open to the three-sphere less balls.  The notions here are those of that comparison.

## Main definitions

* `HandleCalculus.Calculus.IsSphereFamily`: disjoint collared spheres, separating nothing.
* `HandleCalculus.Calculus.IsMoveGroup`: a group of orientation preserving diffeomorphisms with
  those isotopic to the identity.
* `HandleCalculus.Calculus.PermutesSpheres`: a diffeomorphism carries the spheres to one another.
* `HandleCalculus.Calculus.IsBallPicture`: the complement of the spheres seen as the complement
  of balls in the three-sphere.
* `HandleCalculus.Calculus.FaceIn`, `HandleCalculus.Calculus.HasSide`: the faces of the spheres
  on one side of a further sphere.
-/

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology
open Canon (SphereThree)

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {k : ℕ}

/-- Collared spheres with disjoint collars whose union does not separate. -/
structure IsSphereFamily (c : Fin k → S2 × ℝ → N) : Prop where
  /-- Each is a collared sphere. -/
  isSphereChart : ∀ l, IsSphereChart (c l)
  /-- The collars are disjoint. -/
  disjoint : Pairwise fun l l' => Disjoint (range (c l)) (range (c l'))
  /-- The complement of the spheres is connected. -/
  isPreconnected_compl : IsPreconnected (⋃ l, core (c l))ᶜ

/-- A group of diffeomorphisms preserving the orientation which holds all that are isotopic to
the identity. -/
structure IsMoveGroup (o : Canon.ManifoldOrientation (𝓡 3) N)
    (G : Set (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)) : Prop where
  /-- It holds what is isotopic to the identity. -/
  of_isotopic : ∀ h : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Canon.IsIsotopicToIdIn (𝓡 3) univ ⇑h → h ∈ G
  /-- Composites of members are members. -/
  trans : ∀ g ∈ G, ∀ g' ∈ G, g.trans g' ∈ G
  /-- Inverses of members are members. -/
  symm : ∀ g ∈ G, g.symm ∈ G
  /-- Members preserve the orientation. -/
  preserves : ∀ g ∈ G, Canon.IsOrientationPreserving o o g

/-- The diffeomorphism carries each sphere of the family to one of them. -/
def PermutesSpheres (c : Fin k → S2 × ℝ → N) (g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : Prop :=
  ∀ l, ∃ l', g '' core (c l) = core (c l')

/-- The sign of a face. -/
def faceSign (b : Bool) : ℝ :=
  bif b then 1 else -1

/-- A sign is a square root of one. -/
theorem faceSign_mul_self (b : Bool) : faceSign b * faceSign b = 1 := by
  cases b <;> simp [faceSign]

/-- The map `ι` carries the complement of the spheres onto the three-sphere less the balls `e`,
one for each face, and the collar of each face is radial in its ball. -/
structure IsBallPicture (o : Canon.ManifoldOrientation (𝓡 3) N) (c : Fin k → S2 × ℝ → N)
    (ι : N → SphereThree) (e : Fin k × Bool → E3 → SphereThree) : Prop where
  /-- It is a local diffeomorphism off the spheres. -/
  isLocalDiffeomorphAt : ∀ x ∈ (⋃ l, core (c l))ᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι x
  /-- It is injective there. -/
  injOn : InjOn ι (⋃ l, core (c l))ᶜ
  /-- It preserves the orientation there. -/
  preserves : ∀ x ∈ (⋃ l, core (c l))ᶜ,
    Canon.PreservesOrientationAt o (Canon.ManifoldOrientation.sphere 3) ι x
  /-- The balls are smooth. -/
  isLocalDiffeomorph_ball : ∀ p, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e p)
  /-- The balls are embedded. -/
  injective_ball : ∀ p, Injective (e p)
  /-- The balls are disjoint. -/
  disjoint_ball : Pairwise fun p p' => Disjoint (range (e p)) (range (e p'))
  /-- The image is the complement of the balls. -/
  image_eq : ι '' (⋃ l, core (c l))ᶜ = (⋃ p, e p '' closedBall 0 (1 / 2))ᶜ
  /-- The collar of a face is radial. -/
  apply_face : ∀ l b (v : S2) (r : ℝ), 1 / 2 < r → r < 1 →
    ι (c l (v, faceSign b * (r - 1 / 2))) = e (l, b) (r • (v : E3))

/-- The face `p` looks into the set `U`. -/
def FaceIn (c : Fin k → S2 × ℝ → N) (p : Fin k × Bool) (U : Set N) : Prop :=
  ∀ v, ∀ᶠ t in 𝓝[>] (0 : ℝ), c p.1 (v, faceSign p.2 * t) ∈ U

/-- The set `X` cuts the complement of the spheres into two sides, and the faces in `J` look into
the one, the others into the other. -/
def HasSide (c : Fin k → S2 × ℝ → N) (X : Set N) (J : Set (Fin k × Bool)) : Prop :=
  ∃ U V : Set N, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = (X ∪ ⋃ l, core (c l))ᶜ ∧
    (∀ p ∈ J, FaceIn c p U) ∧ ∀ p ∉ J, FaceIn c p V

end HandleCalculus.Calculus

end
