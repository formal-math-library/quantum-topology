/-
The strings of the string operators by the graphical rules.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.LoopValue
import Canon.Lemmas.FurtherTheorems.WalkerWang.EmptyEdge

/-!
# The strings of the string operators by the graphical rules

The graphical rules evaluate a string beside the graph of a configuration in space. Every function
of ribbon graphs that obeys them takes the values that the string operators give: for a string round
a closed path those of `op`, and for a string along an open path, with its ends joined to the string
that comes back along an empty edge, those of `endOp` with the junctions at these ends.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.map_unionGraph_slabRing_eq_op`: a closed string.
* `FurtherNotions.BoundaryStrings.StringPath.map_unionGraph_slabRing_eq_endOp`: an open string.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein Set
open LatticeConjectures LatticeConjectures.Skein
open scoped ContDiff Manifold

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

universe u v w

namespace FurtherNotions.BoundaryStrings.StringPath

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {T : FusionTheory M} {A : Type w} [Category.{v} A] [Preadditive A] [Linear ℂ A]
  [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] [MonoidalPreadditive A]
  [MonoidalLinear ℂ A] {B : T.Braiding} {θ : 𝟭 A ≅ 𝟭 A} {S : M → A} {P : Type*}
  {b : {dir : E → D // Γ.IsBranching dir}} {L : PlaquetteCurves Γ P} (C : StringPath L)

/-- **A closed string beside a configuration, by the graphical rules.** -/
theorem map_unionGraph_slabRing_eq_op (hA : TensorCat.IsPremodular ℂ θ)
    (hS : B.IsCoordinatesOf θ S) {p : P} {s : M} {G : ThickGraph Γ}
    (σ : Splittings B θ S) (htail : G.tail = b.1)
    (hbase : ∀ v, G.base v = ThickGraph.rootDart b.2 L.trivalent v)
    {f : InManifold A spaceManifoldOrientation → ℂ}
    (hf : IsRegionInvariant ℂ θ G.collarBody f)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    (hC : C.stop = C.start) (hp : L.loop p = C.start :: C.inner)
    {R : InManifold A spaceManifoldOrientation}
    (hR : R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube L p)
      (shapeFigure (slabRing (S s) true 2 0))) :
    f (unionGraph (spaceState G b L σ c) R) =
      ∑ c', C.op T B b s (EuclideanSpace.single c 1) c' •
        stateValue T b (spaceState G b L σ) f c' := by
  rw [C.op_eq_loopOp hC hp]
  exact map_unionGraph_slabRing_eq_loopColumn hA hS L σ htail hbase hf hc hR

/-- **An open string beside a configuration, by the graphical rules.** The string runs along the
path and comes back along the first edge of the curve, which is empty. So its ends are joined to a
string on this edge in the configurations that are the result. -/
theorem map_unionGraph_slabRing_eq_endOp (hA : TensorCat.IsPremodular ℂ θ)
    (hS : B.IsCoordinatesOf θ S) {p : P} {s : M} {G : ThickGraph Γ}
    (σ : Splittings B θ S) (htail : G.tail = b.1)
    (hbase : ∀ v, G.base v = ThickGraph.rootDart b.2 L.trivalent v)
    {f : InManifold A spaceManifoldOrientation → ℂ}
    (hf : IsRegionInvariant ℂ θ G.collarBody f)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    (hC : C.IsClosedUpBy b p) (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    {R : InManifold A spaceManifoldOrientation}
    (hR : R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube L p)
      (shapeFigure (slabRing (S s) true 2 0))) :
    f (unionGraph (spaceState G b L σ c) R) =
      ∑ ψ' : Junction T s, ∑ ψ : Junction T s, ∑ c',
        (((Real.sqrt (T.qdim ψ.1 / (T.qdim s * T.qdim ψ.2.1)) : ℝ) : ℂ) *
          C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c') •
            stateValue T b (spaceState G b L σ) f
              (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') :=
  (map_unionGraph_slabRing_eq_loopColumn hA hS L σ htail hbase hf hc hR).trans
    (hC.sum_loopOp_smul he (hc _) (hc _) _)

/-- **An open string beside a configuration, by the graphical rules,** for a theory without fusion
multiplicities, where each end of the string hangs from its edge in one way only. -/
theorem map_unionGraph_slabRing_eq_op_of_isClosedUpBy [∀ a b c, Subsingleton (T.V a b c)]
    (hA : TensorCat.IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S) {p : P} {s : M}
    {G : ThickGraph Γ} (σ : Splittings B θ S) (htail : G.tail = b.1)
    (hbase : ∀ v, G.base v = ThickGraph.rootDart b.2 L.trivalent v)
    {f : InManifold A spaceManifoldOrientation → ℂ}
    (hf : IsRegionInvariant ℂ θ G.collarBody f)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    (hC : C.IsClosedUpBy b p) (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    {R : InManifold A spaceManifoldOrientation}
    (hR : R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube L p)
      (shapeFigure (slabRing (S s) true 2 0))) (ψ' ψ : Junction T s) :
    f (unionGraph (spaceState G b L σ c) R) =
      ∑ c', (((Real.sqrt (T.qdim (T.dartLabel Γ c' (b.1 (Γ.edge C.start.1))) /
        (T.qdim s * T.qdim (T.dartLabel Γ c (b.1 (Γ.edge C.start.1))))) : ℝ) : ℂ) *
          C.op T B b s (EuclideanSpace.single c 1) c') •
            stateValue T b (spaceState G b L σ) f
              (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') :=
  (map_unionGraph_slabRing_eq_loopColumn hA hS L σ htail hbase hf hc hR).trans
    (hC.sum_loopOp_smul_eq_sum_op he (hc _) (hc _) _ ψ' ψ)

end FurtherNotions.BoundaryStrings.StringPath
