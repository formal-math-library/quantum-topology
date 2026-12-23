/-
Braid statistics of strings that start side by side.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PairStatistics
import Canon.Lemmas.FurtherTheorems.WalkerWang.SourceExchange

/-!
# The braid statistics of strings that start side by side

Two strings leave an edge side by side and end apart. Their products in the two orders differ by the
exchange of their junctions on this edge, by the F-symbols and the R-symbols.

## Main results

* `FurtherNotions.BoundaryStrings.SurfacePath.hasBraidStatistics`: strings that start side by side.
-/

-- the sums over junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.BoundaryStrings.SurfacePath

open LatticeConjectures CombinatorialMapB FurtherTheorems.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P Q : Type*}
  {L : PlaquetteCurves Γ P} {Y : Type*} [TopologicalSpace Y] {S : LatticeIn L Y}
  {K : PlaquetteCurves Γ Q} {i : P → Q} {q q' : Q}

/-- **Strings that start side by side have the braid statistics of the braiding.** -/
theorem hasBraidStatistics (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})
    {C : SurfacePath S K i q} {C' : SurfacePath S K i q'} {d : D} {top : Bool}
    {k k' : Fin (Γ.sidePoints K.mid K.corner d false top)} (h : C.start = ⟨d, false, top, k⟩)
    (h' : C'.start = ⟨d, false, top, k'⟩) (hk : if top then k < k' else k' < k)
    (he : Γ.edge C.stop.1 ≠ Γ.edge C'.stop.1) (ht : C.target ∉ C'.vertices)
    (ht' : C'.target ∉ C.vertices) (hb : b.1 (Γ.edge d) ≠ d) {s t : M}
    (κ : Σ x y, T.V s x y) (κ' : Σ x y, T.V t x y) :
    HasBraidStatistics B (fun ι => C.endOp T B b s κ ι)
      fun ι => C'.endOp T B b t κ' ι := by
  first
  | exact hasBraidStatistics_of_edgeExchange B (fun s t φ ψ =>
      layOp_mul_layOp B h h' hk he ht ht' hb s t _ _ φ ψ) ..
  | exact hasBraidStatistics_of_edgeExchange B (fun φ ψ =>
      layOp_mul_layOp B h h' hk he ht ht' hb s t _ _ φ ψ) ..

end FurtherNotions.BoundaryStrings.SurfacePath
