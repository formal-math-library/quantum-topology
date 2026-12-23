import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.InfinityOperad
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleOperations
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Functors of tuples of stacks that compute sheaves

A functor from tuples of prestacks to simplicial sets computes sheaves if its value at a tuple is
the product of those at the entries, at one stack it is quasi-coherent sheaves, strictly naturally
for pullback, and on two equal entries it gives, strictly naturally for pullback, tensor triples
whose three edges lie over the two projections and the fold.  The tensor products of pullbacks on
all other maps of tuples follow from these, with their coherence, as the functor is strict.

## Main definitions

* `DerivedGeometry.Prestack.TupleComparison F`: the comparison of `F` with sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (F : PointedTuple (Prestack k) ⥤ SSet.{u + 1})

/-- A comparison of a functor of tuples with quasi-coherent sheaves. -/
structure TupleComparison where
  /-- The values are quasicategories. -/
  quasicategory : ∀ X, Quasicategory (F.obj X)
  /-- A value is the product of the values at the entries. -/
  components : ∀ X : PointedTuple (Prestack k),
    IsEquivalence (Pi.lift fun i : Fin X.index.card => F.map (X.inert i))
  /-- The sheaf of an object at one stack. -/
  eval : ∀ Y : Prestack k, F.obj ((PointedTuple.constant 1).obj (op Y)) ⟶ (QC Y : SSet.{u + 1})
  /-- The values at one stack are sheaves. -/
  eval_isEquivalence : ∀ Y, IsEquivalence (eval Y)
  /-- Maps of one stack go to pullback. -/
  eval_natural : ∀ {Y' Y : Prestack k} (f : Y' ⟶ Y),
    F.map ((PointedTuple.constant 1).map f.op) ≫ eval Y' =
      eval Y ≫ underlyingMap (qcPullback f) (qcPullback_proj f)
  /-- The pair of sheaves of an object at two equal stacks. -/
  evalPair : ∀ Y : Prestack k, F.obj ((PointedTuple.constant 2).obj (op Y)) ⟶ (QCTensor Y : SSet.{u + 1})
  /-- The edges from a pair to its entries. -/
  projection : ∀ (Y : Prestack k), Fin 2 →
    (F.obj ((PointedTuple.constant 2).obj (op Y)) ⊗ Δ[1] ⟶ (QCTensor Y : SSet.{u + 1}))
  /-- The edge from a pair to its image under the fold. -/
  tensor : ∀ Y : Prestack k,
    F.obj ((PointedTuple.constant 2).obj (op Y)) ⊗ Δ[1] ⟶ (QCTensor Y : SSet.{u + 1})
  /-- The projections start at the pair. -/
  projection_start : ∀ Y i, ι₀ ≫ projection Y i = evalPair Y
  /-- The projections end at the entries. -/
  projection_end : ∀ Y (i : Fin 2), ι₁ ≫ projection Y i =
    F.map (((PointedTuple.constant 2).obj (op Y)).inert i) ≫ eval Y ≫ (QC Y).ι
  /-- The projections lie over the projections of pointed sets. -/
  projection_proj : ∀ Y (i : Fin 2),
    projection Y i ≫ qcProj Y = snd _ Δ[1] ≫ SSet.yonedaEquiv.symm (NFin.rho 2 i).edge
  /-- The projections are coCartesian. -/
  projection_isCoCartesian : ∀ Y i z,
    IsCoCartesianEdge (qcProj Y) (homotopyTrace (projection Y i) z)
  /-- The tensor edge starts at the pair. -/
  tensor_start : ∀ Y, ι₀ ≫ tensor Y = evalPair Y
  /-- The tensor edge ends at the image under the fold. -/
  tensor_end : ∀ Y, ι₁ ≫ tensor Y = F.map (PointedTuple.fold 2 Y) ≫ eval Y ≫ (QC Y).ι
  /-- The tensor edge lies over the fold of pointed sets. -/
  tensor_proj : ∀ Y,
    tensor Y ≫ qcProj Y = snd _ Δ[1] ≫ SSet.yonedaEquiv.symm (NFin.fold 2).edge
  /-- The tensor edge is coCartesian. -/
  tensor_isCoCartesian : ∀ Y z, IsCoCartesianEdge (qcProj Y) (homotopyTrace (tensor Y) z)
  /-- The projections commute with pullback. -/
  projection_natural : ∀ {Y' Y : Prestack k} (f : Y' ⟶ Y) (i : Fin 2),
    F.map ((PointedTuple.constant 2).map f.op) ▷ Δ[1] ≫ projection Y' i = projection Y i ≫ qcPullback f
  /-- The tensor edges commute with pullback. -/
  tensor_natural : ∀ {Y' Y : Prestack k} (f : Y' ⟶ Y),
    F.map ((PointedTuple.constant 2).map f.op) ▷ Δ[1] ≫ tensor Y' = tensor Y ≫ qcPullback f

end DerivedGeometry.Prestack
