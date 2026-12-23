/-
The orientations between the walls of the last links which belong to one two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.FormSigns
import Canon.Lemmas.FurtherProofs.SingularCube.DataForm
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSystem
import Canon.Lemmas.FurtherProofs.SingularCube.SliceSigns

/-!
# The orientations of a cube of resolutions

The almost complex structures of the data of a cube of resolutions are products with one two-form on
the orbifold of all changes.  This two-form chooses orientations of the equations between the walls
of the last links.  Then the official signs of the solutions are those of these orientations, and
the signs of all necks are one.

## Main definition

* `FurtherProofs.SingularCube.AreDataSigns`: orientations which belong to the two-form.

## Main result

* `FurtherProofs.SingularCube.AreDataSigns.isSign_one`: **the signs of the necks.**
-/

open Metric Set Manifold SingularInstanton
open scoped ContDiff Manifold
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {G : R.frame.Stretch}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}

/-- **The orientations between the walls** of the last links belong to the two-form `Ω` of the
almost complex structures, and to signs `D` of all limits which give the signs of the vertices.  The
chain groups of the vertices are those of the slices, along `c`. -/
structure AreDataSigns (S : ∀ v, VertexSlice X (R.vertex (raise _ v)) v) (Ψ : ℝ × S3 → ℝ × S3)
    (Ω : ℝ × S3 → PiLp 2 fun _ : Fin 3 => ℝ)
    (D : ∀ v : lastLinks P.numCrossings 5, (R.slice (pictures v.1)).datum.NormalSigns)
    (c : ∀ v : P.Crossing → Fin 2,
      FloerChain (X.aux v) (X.field v) ≃+ (R.slice (pictures (lastLink v).1)).Chain)
    (p : ∀ ⦃v u : lastLinks P.numCrossings 5⦄, u < v → Passage (K v) (K u)) : Prop where
  isDataForm : R.IsDataForm X Ψ Ω
  isSignedBy (v : P.Crossing → Fin 2) : (S v).IsSignedBy (D (lastLink v)) (c v)
  belongsTo ⦃v u : lastLinks P.numCrossings 5⦄ (h : u < v) :
    (p h).BelongsTo (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
      (D v) (D u) Ω
  /-- Near a wall the two-form does not depend on the place. -/
  map_eq (v : lastLinks P.numCrossings 5) {a b : ℝ} {y : (R.slice (pictures v.1)).Space} :
    (a, y) ∈ (K v).map.source → (b, y) ∈ (K v).map.source →
      Ω ((K v).map (a, y)) = Ω ((K v).map (b, y))

namespace AreDataSigns

variable {S : ∀ v, VertexSlice X (R.vertex (raise _ v)) v} {Ψ : ℝ × S3 → ℝ × S3}
  {Ω : ℝ × S3 → PiLp 2 fun _ : Fin 3 => ℝ}
  {D : ∀ v : lastLinks P.numCrossings 5, (R.slice (pictures v.1)).datum.NormalSigns}
  {c : ∀ v : P.Crossing → Fin 2,
    FloerChain (X.aux v) (X.field v) ≃+ (R.slice (pictures (lastLink v).1)).Chain}
  {p : ∀ ⦃v u : lastLinks P.numCrossings 5⦄, u < v → Passage (K v) (K u)}
  (h : AreDataSigns S Ψ Ω D c p)
include h

/-- The signs of all limits give the orientations of the slices. -/
theorem hasNormalSigns (v : lastLinks P.numCrossings 5) :
    (R.slice (pictures v.1)).HasNormalSigns (D v) := by
  obtain ⟨v, rfl⟩ := exists_lastLink_eq v
  exact (h.isSignedBy v).hasNormalSigns

/-- **The signs of all necks are one.** -/
theorem isSign_one {v z u : lastLinks P.numCrossings 5} (huz : u < z) (hzv : z < v)
    (n : (p (huz.trans hzv)).Neck (p hzv) (p huz)) (L : Slab r) : n.IsSign L fun _ => 1 :=
  n.isSign_one L (h.belongsTo _) (h.belongsTo _) (h.belongsTo _) (h.hasNormalSigns v)
    (h.hasNormalSigns u) fun _ _ _ hs ht => h.map_eq z hs ht

end AreDataSigns

end FurtherProofs.SingularCube
