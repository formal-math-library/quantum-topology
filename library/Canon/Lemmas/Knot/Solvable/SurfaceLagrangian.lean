/-
Solutions given by surfaces.
-/
import Canon.Knot.Solvable
import Canon.Lemmas.Knot.HalfSolvable.Slice.FramedPairs
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.Solvable.LagrangianSurfaces

/-!
# Solutions given by surfaces

An `H₁`-bordism whose second homology has a basis of framed surfaces, half of them disjoint and the
others their duals, with their loops deep enough in the derived series, is a solution: the surfaces
lift to a Lagrangian with duals.

## Main results

* `TopManifold.IsSolution.of_surfaces`: an `H₁`-bordism with such surfaces is a solution.
* `TopManifold.isSolution_of_dualSurfaces`: the surfaces need not be known to carry a basis.
* `TopManifold.isSolution_of_meetInPairs`: the case of disjoint duals.
-/

open AlgebraicTopology CategoryTheory Supplements Set Topology MixedLemmas MixedLemmas.HalfSolvable

noncomputable section

namespace TopManifold

/-- **An `H₁`-bordism with surfaces that meet in pairs is a solution.** -/
theorem IsSolution.of_surfaces {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)}
    {m k : ℕ} {S : Fin k ⊕ Fin k → Set W} (hi : IsH1Bordism i)
    (B : Module.Basis (Fin k ⊕ Fin k) ℤ (H₂ W))
    (hS : ∀ s, IsFramedDerivedSurface (surfaceDepth m s) (S s))
    (hB : ∀ s, IsSurfaceClass (S s) (B s)) (hm : MeetInPairs S) : IsSolution m i := by
  obtain ⟨⟨hW, _, ⟨o⟩, -⟩, _, -⟩ := id hi
  have := Module.Free.of_basis B
  exact HasDualClasses.isSolution (hasDualClasses_of_surfaces hW o (by omega) B
    (fun j => hS (.inl j)) (fun j => hS (.inr j)) (fun j => hB (.inr j)) hm) hi

/-- **A manifold with disjoint framed derived surfaces and duals of them is a solution.**  The duals
may meet one another. -/
theorem isSolution_of_dualSurfaces {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {n k : ℕ}
    {L D : Fin k → Set W} (i : C(M, W)) (hman : IsTopologicalManifold 4 W) [CompactSpace W]
    [ConnectedSpace W] (hor : Nonempty (Orientation 4 W)) (hi : IsEmbedding i)
    (hrange : range i = boundary 4 W)
    (hH1 : Function.Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ i) 1).hom)
    [Module.Free ℤ ((singularChainComplexB ℤ W).homology 1)]
    (hL : ∀ j, IsFramedDerivedSurface ((n + 1) / 2) (L j))
    (hD : ∀ j, IsFramedDerivedSurface (n / 2) (D j)) (hLD : ∀ j, MeetOnceTransversely (L j) (D j))
    (hdisj : ∀ j l, j ≠ l → Disjoint (L j) (L l) ∧ Disjoint (L j) (D l))
    (hH2 : Nonempty ((singularChainComplexB ℤ W).homology 2 ≃ₗ[ℤ] (Fin k ⊕ Fin k → ℤ))) :
    IsSolution n i := by
  have := hman.2.1
  have hS : ∀ s, IsFramedDerivedSurface (surfaceDepth n s) (Sum.elim L D s) := Sum.rec hL hD
  have hmeet : (∀ j, MeetOnceTransversely (L j) (D j)) ∧
      ∀ j t, t ≠ .inl j → t ≠ .inr j → Disjoint (L j) (Sum.elim L D t) :=
    ⟨hLD, fun j => Sum.rec (fun l h _ => (hdisj j l fun e => h (e ▸ rfl)).1)
      fun l _ h => (hdisj j l fun e => h (e ▸ rfl)).2⟩
  obtain ⟨b, ν, hν, _, hb, hνb, hunit⟩ := exists_basis_isSurfaceClass_of_dualSurfaces hS hmeet hH2
  let B : Module.Basis (Fin k ⊕ Fin k) ℤ (H₂ W) := b
  have := Module.Free.of_basis B
  exact HasDualClasses.isSolution (hasDualClasses_of_dualSurfaces (S := Sum.elim L D) hman hor.some
    (by omega) B hL hD (fun j => hb (.inr j)) hmeet)
    ⟨isSpinFourManifold_of_isUnit_degree i hman hor hi hrange hH1 b hν hνb hunit, inferInstance, hi,
      hrange, hH1⟩

/-- **A manifold with framed derived surfaces meeting in pairs is a solution.** -/
theorem isSolution_of_meetInPairs {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {n k : ℕ}
    {S : Fin k ⊕ Fin k → Set W} (i : C(M, W)) (hman : IsTopologicalManifold 4 W) [CompactSpace W]
    [ConnectedSpace W] (hor : Nonempty (Orientation 4 W)) (hi : IsEmbedding i)
    (hrange : range i = boundary 4 W)
    (hH1 : Function.Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ i) 1).hom)
    [Module.Free ℤ ((singularChainComplexB ℤ W).homology 1)]
    (hS : ∀ s, IsFramedDerivedSurface (surfaceDepth n s) (S s)) (hmeet : MeetInPairs S)
    (hH2 : Nonempty ((singularChainComplexB ℤ W).homology 2 ≃ₗ[ℤ] (Fin k ⊕ Fin k → ℤ))) :
    IsSolution n i :=
  isSolution_of_dualSurfaces i hman hor hi hrange hH1 (fun j => hS (.inl j)) (fun j => hS (.inr j))
    hmeet.1 (fun j l h =>
      ⟨hmeet.2 (.inl j) (.inl l) (fun e => h (Sum.inl_injective e)) Sum.inr_ne_inl,
        hmeet.2 (.inl j) (.inr l) Sum.inl_ne_inr fun e => h (Sum.inr_injective e)⟩) hH2

end TopManifold
