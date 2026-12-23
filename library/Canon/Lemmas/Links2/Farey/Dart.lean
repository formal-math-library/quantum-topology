import Canon.Lemmas.FareySet.SurfaceLift

/-!
# Darts of a lifted triangulation

The darts of a triangulation are the sides of its triangles, each directed so that the triangle lies
on its left. An ideal triangulation of a surface is recorded on the universal cover by a labelling
of the pairs of cusps (`FareySet.IdealTriangulation`). The darts of the surface are then the orbits
of the lifted darts under the group of deck transformations.
-/

namespace Published2.Farey

open FareySet FareySet.IdealTriangulation

variable {C ι : Type*} [CircularOrder C]

/-- A dart of the lifted triangulation with the labelling `label`: a directed edge from the cusp
`source` to the cusp `target` with a triangle on its left, whose third vertex is `apex`. -/
@[ext]
structure Dart (label : Sym2 C → Option ι) where
  /-- The cusp at which the dart starts. -/
  source : C
  /-- The cusp at which the dart ends. -/
  target : C
  /-- The third vertex of the triangle on the left of the dart. -/
  apex : C
  /-- The three cusps are the vertices of a triangle, in counterclockwise order. -/
  isCorner : IsCorner label source target apex

variable (G : Type*) [Group G] [MulAction G C]

/-- Two darts of the lifted triangulation lie above the same dart of the quotient by the group `G`
when an element of `G` carries the first to the second. -/
def dartSetoid (label : Sym2 C → Option ι) : Setoid (Dart label) where
  r d d' := ∃ g : G, g • (d.source, d.target, d.apex) = (d'.source, d'.target, d'.apex)
  iseqv :=
    { refl := fun _ => ⟨1, one_smul G _⟩
      symm := fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩
      trans := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [mul_smul, h, h']⟩ }

end Published2.Farey
