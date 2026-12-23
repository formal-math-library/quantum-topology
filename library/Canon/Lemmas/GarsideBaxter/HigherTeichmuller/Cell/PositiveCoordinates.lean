/-
The vertex and edge functions of flags are continuous.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FlagLimit

/-!
# The continuity of the coordinates of flags

The tuples of flags are an open quotient of the tuples of invertible matrices, on which the minors
are continuous.  So genericity is open, and the vertex and edge functions are continuous where they
do not vanish, in particular at positive tuples
(`Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveConfiguration`).

## Main statements

* `GarsideBaxter.HigherTeichmuller.isOpen_setOf_isGenericTriple`,
  `GarsideBaxter.HigherTeichmuller.continuousAt_vertexCoordinate`,
  `GarsideBaxter.HigherTeichmuller.continuousAt_edgeCoordinate`.
-/

open scoped MatrixGroups Topology
open Matrix FockGoncharov _root_.HigherTeichmuller Filter

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- The classes of tuples of matrices are open images. -/
theorem isOpenQuotientMap_flagTuple (k : ℕ) :
    IsOpenQuotientMap fun (g : Fin k → GL (Fin m) ℝ) i => (g i : RealFlag m) :=
  IsOpenQuotientMap.piMap fun _ => QuotientGroup.isOpenQuotientMap_mk

/-- A tuple of matrices tends to itself through representatives. -/
theorem tendstoRep_eval {k : ℕ} (g : Fin k → GL (Fin m) ℝ) (i : Fin k) :
    DonaldsonThomas.TendstoRep QuotientGroup.mk (𝓝 g)
      (fun h : Fin k → GL (Fin m) ℝ => (h i : RealFlag m)) (g i : RealFlag m) :=
  ⟨fun h => h i, g i, rfl, Eventually.of_forall fun _ => rfl,
    (Units.continuous_val.comp (continuous_apply i)).tendsto g⟩

/-- **The vertex function is continuous** where it does not vanish. -/
theorem continuousAt_vertexCoordinate {F : Fin 3 → RealFlag m} {w : Fin 3 → ℕ}
    (h0 : vertexCoordinate F w ≠ 0) : ContinuousAt (fun G => vertexCoordinate G w) F := by
  obtain ⟨g, rfl⟩ := (isOpenQuotientMap_flagTuple 3).surjective F
  refine ((isOpenQuotientMap_flagTuple 3).continuousAt_comp_iff
    (g := fun G : Fin 3 → RealFlag m => vertexCoordinate G w)).1 ?_
  exact DonaldsonThomas.tendsto_vertexCoordinate (l := 𝓝 g)
    (Φ := fun (h : Fin 3 → GL (Fin m) ℝ) i => (h i : RealFlag m))
    (Φ₀ := fun i => (g i : RealFlag m)) (fun i => tendstoRep_eval g i) h0

/-- **The edge function is continuous** where it does not vanish. -/
theorem continuousAt_edgeCoordinate {F : Fin 4 → RealFlag m} {a : ℕ}
    (h0 : edgeCoordinate F a ≠ 0) : ContinuousAt (fun G => edgeCoordinate G a) F := by
  obtain ⟨g, rfl⟩ := (isOpenQuotientMap_flagTuple 4).surjective F
  refine ((isOpenQuotientMap_flagTuple 4).continuousAt_comp_iff
    (g := fun G : Fin 4 → RealFlag m => edgeCoordinate G a)).1 ?_
  exact DonaldsonThomas.tendsto_edgeCoordinate (l := 𝓝 g)
    (Φ := fun (h : Fin 4 → GL (Fin m) ℝ) i => (h i : RealFlag m))
    (Φ₀ := fun i => (g i : RealFlag m)) (fun i => tendstoRep_eval g i) h0

/-- The generic triples of flags are open. -/
theorem isOpen_setOf_isGenericTriple : IsOpen {F : Fin 3 → RealFlag m | IsGenericTriple F} := by
  rw [← (isOpenQuotientMap_flagTuple 3).isQuotientMap.isOpen_preimage]
  have h : (fun (g : Fin 3 → GL (Fin m) ℝ) i => (g i : RealFlag m)) ⁻¹'
      {F | IsGenericTriple F} = ⋂ a ∈ Finset.Nat.antidiagonalTuple 3 m,
        {g | wedgeMinor (colFrames g) a ≠ 0} := by
    ext g
    simp [isGenericTriple_mk_iff, Finset.Nat.mem_antidiagonalTuple]
  rw [h]
  refine isOpen_biInter_finset fun a _ => isOpen_ne_fun ?_ continuous_const
  exact continuous_iff_continuousAt.2 fun g => DonaldsonThomas.tendsto_wedgeMinor
    (g := fun i (h : Fin 3 → GL (Fin m) ℝ) => h i) (g₀ := g) (fun i =>
      (Units.continuous_val.comp
        (continuous_apply i : Continuous fun h : Fin 3 → GL (Fin m) ℝ => h i)).tendsto g) a

end GarsideBaxter.HigherTeichmuller
