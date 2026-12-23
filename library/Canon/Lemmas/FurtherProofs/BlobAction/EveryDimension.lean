/-
Blob complexes, homeomorphisms and gluings in every dimension.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.PointHomeos
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Gluing
import Canon.StatementNotions.PLBlobAction

/-!
# Blob complexes in every dimension

The library defines blob complexes, and the homeomorphisms and gluings that act on them, for
manifolds of dimension `n + 1`, whose boundary is a manifold of dimension `n`.  Here they are given
for manifolds of any dimension.  In dimension `n + 1` each notion below is the one of the library,
for one boundary condition.  A manifold of dimension `0` has no boundary, so there is one boundary
condition and nothing can be glued.

## Main definitions

* `FurtherProofs.EveryDimension.Relations S K`: local relations for `n`-dimensional fields.
* `FurtherProofs.EveryDimension.BoundaryCondition S X`: the boundary conditions on `X`.
* `FurtherProofs.EveryDimension.blobComplex U c`: the blob complex of `X` with boundary condition
  `c`.
* `FurtherProofs.EveryDimension.homeoGroup X`: the simplicial group of the homeomorphisms of `X`
  that fix the boundary.
* `FurtherProofs.EveryDimension.homeoAction U c`: their action on the blob complex.
* `FurtherProofs.EveryDimension.SelfGluing X Z`: gluings of `X` to itself with result `Z`.
* `FurtherProofs.EveryDimension.SelfGluing.glue g U h`: the gluing map of blob complexes.
-/

open CategoryTheory Opposite PLBlob FurtherProofs.BlobAction

universe w

noncomputable section

namespace FurtherProofs.EveryDimension

/-- The **local relations** for an `n`-dimensional system of fields, with coefficients in `K`. -/
def Relations : ∀ {n : ℕ}, SystemOfFields n → ∀ (K : Type w) [CommRing K], Type w
  | 0, S, K, _ => PointRelations S K
  | _ + 1, S, K, _ => LocalRelations S K

/-- The **boundary conditions** on an `n`-manifold `X`: the fields on the boundary.  In dimension
`0`, where the boundary is empty, there is one boundary condition. -/
def BoundaryCondition : ∀ {n : ℕ}, SystemOfFields n → Manifold n → Type
  | 0, _, _ => Unit
  | _ + 1, S, X => S.Field X.boundary

/-- The **blob complex** of an `n`-manifold `X` with boundary condition `c`. -/
def blobComplex : ∀ {n : ℕ} {S : SystemOfFields n} {K : Type w} [CommRing K], Relations S K →
    ∀ {X : Manifold n}, BoundaryCondition S X → ChainComplex (ModuleCat.{w} K) ℕ
  | 0, _, _, _, U, X, _ => PointRelations.blobComplex U X
  | _ + 1, _, _, _, U, _, c => LocalRelations.blobComplex U {c}

/-- The **simplicial group of homeomorphisms** of an `n`-manifold `X` that fix the boundary. -/
def homeoGroup : ∀ {n : ℕ}, Manifold n → SimplicialObject GrpCat.{0}
  | 0, X => pointHomeoGroup X
  | _ + 1, X => PLBlob.homeoGroup X

/-- The **action of homeomorphisms** on the blob complex: they carry the blobs, the fields and their
labels along. -/
def homeoAction : ∀ {n : ℕ} {S : SystemOfFields n} {K : Type w} [CommRing K] (U : Relations S K)
    {X : Manifold n} (c : BoundaryCondition S X),
      (homeoGroup X).obj (op (.mk 0)) →* End (blobComplex U c)
  | 0, _, _, _, U, X, _ => PointRelations.homeoAction U X _
  | _ + 1, _, _, _, U, X, c =>
    (LocalRelations.homeoAction U {c}).comp
      ((Subgroup.inclusion (fixingSubgroup_le_stabilizer {c})).comp
        (homeoGroup.vertexEquiv X).toMonoidHom)

/-- The **gluings** of an `n`-manifold `X` to itself, along two parts of its boundary, with result
`Z`.  In dimension `0`, where nothing can be glued, they are the homeomorphisms from `X` to `Z`. -/
def SelfGluing : ∀ {n : ℕ}, Manifold n → Manifold n → Type
  | 0, X, Z => X.Homeo Z
  | _ + 1, X, Z => Gluing X Z

namespace SelfGluing

/-- The homeomorphisms of `Z` induced by those of `X`. -/
def homeoGroupMap : ∀ {n : ℕ} {X Z : Manifold n}, SelfGluing X Z → (homeoGroup X ⟶ homeoGroup Z)
  | 0, _, _, g => conjugate g
  | _ + 1, _, _, g => Gluing.homeoGroupMap g

/-- The boundary condition `c` on `X` **glues to** the boundary condition `c'` on `Z`: the
restrictions of `c` to the two parts that are glued agree, and `c'` comes from the rest of `c`. -/
def GluesTo : ∀ {n : ℕ} {S : SystemOfFields n} {X Z : Manifold n}, SelfGluing X Z →
    BoundaryCondition S X → BoundaryCondition S Z → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, g, c, c' => SystemOfFields.GluesTo g c c'

/-- The **gluing map** of blob complexes, for boundary conditions that are compatible with the
gluing. -/
def glue : ∀ {n : ℕ} {S : SystemOfFields n} {K : Type w} [CommRing K] {X Z : Manifold n}
    (g : SelfGluing X Z) (U : Relations S K) {c : BoundaryCondition S X}
    {c' : BoundaryCondition S Z}, g.GluesTo c c' → (blobComplex U c ⟶ blobComplex U c')
  | 0, _, _, _, _, _, g, U, _, _, _ => PointRelations.push U g
  | _ + 1, _, _, _, _, _, g, U, _, c', h =>
    LocalRelations.glue U g fun _ hd => ⟨c', rfl, hd ▸ h⟩

end SelfGluing

end FurtherProofs.EveryDimension

end
