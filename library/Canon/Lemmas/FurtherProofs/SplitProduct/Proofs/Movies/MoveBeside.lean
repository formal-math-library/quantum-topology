/-
The map of a Reidemeister move with a still diagram beside it.
-/
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution
import Canon.Lemmas.FurtherProofs.SplitProduct.Unions
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.DiagramBeside
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.RealisedBeside

/-!
# Moves beside a still diagram

The pieces of a Reidemeister move in a disc right of the axis make the map of the same move with a
still diagram put left of the axis, and on joins of classes this map is the map of the move on the
right factor and the identity on the left one.

## Main results

* `FurtherProofs.SplitProduct.Beside.component_joinMap`: maps of pieces act on joins.
* `FurtherProofs.SplitProduct.exists_isReidemeisterMap_beside`: **the move beside a still
  diagram.**
-/

noncomputable section

open GlFoam FoamCat Set FloerLinks.TangleMaps

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D₁ D₂ E₁ E₂ : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- Maps out of the state space of a split web are told by their values on joins. -/
theorem linearMap_ext_joinMap {Γ Δ Θ : PlaneWeb} {M : Type*} [AddCommGroup M]
    [Module (SymPoly N ℤ) M] (V : WebUnion Γ Δ Θ) (hΓ : HasIntegralSplitting N Γ)
    (hΔ : HasIntegralSplitting N Δ) {f g : StateSpace N ℤ Θ →ₗ[SymPoly N ℤ] M}
    (h : ∀ x y, f (joinMap V hΓ hΔ x y) = g (joinMap V hΓ hΔ x y)) : f = g := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := (bijective_joinMap V hΓ hΔ).2 z
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simpa using h a b
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The inner segments and the clearness of resolutions that agree outside a disc. -/
theorem resolution_facts (hA : AgreeOutside D₁ E₁ U m) (r : D₁.State) (u : E₁.State) :
    IsClearOutside U (D₁.resolution r) ∧ IsClearOutside U (E₁.resolution u) ∧
      (SameOuter D₁ E₁ m r u →
        outerSegments U (D₁.resolution r) = outerSegments U (E₁.resolution u)) := by
  obtain ⟨hU, -, hne, -, -, hfit, hfit', -⟩ := id hA
  exact ⟨isClearOutside_resolution hU.convex hne hfit (hasClearSegments_of_strictConvex hU hfit) r,
    isClearOutside_resolution hU.convex hne hfit' (hasClearSegments_of_strictConvex hU hfit') u,
    outerSegments_resolution_congr hA r u⟩

/-- States with the same choices inside give the piece between the same products. -/
theorem sandwichTerm_resolution_congr (hA : AgreeOutside D₁ E₁ U m) (T : LocalTerm N)
    {r r₀ : D₁.State} {u u₀ : E₁.State} (hr : ∀ i, innerState D₁ m r i = innerState D₁ m r₀ i)
    (hu : ∀ i, innerState E₁ m u i = innerState E₁ m u₀ i) :
    sandwichTerm U (D₁.resolution r) (E₁.resolution u) T =
      sandwichTerm U (D₁.resolution r₀) (E₁.resolution u₀) T := by
  obtain ⟨hU, -, hne, hu₁, hu₂, hfit, hfit', -⟩ := id hA
  obtain ⟨hc, hc', -⟩ := resolution_facts hA r u
  obtain ⟨hc₀, hc₀', -⟩ := resolution_facts hA r₀ u₀
  have refl : ∀ E : DrawnDiagram, SameInside E E U m m := fun E =>
    ⟨rfl, rfl, fun c c' _ he => by
      obtain rfl : c = c' := Fin.ext (by omega)
      exact ⟨rfl, rfl, rfl, rfl⟩⟩
  exact sandwichTerm_congr hc hc₀ hc' hc₀'
    (innerSegments_resolution_congr hU.convex hne hu₁ hu₁ (refl _) hfit hfit r r₀ hr)
    (innerSegments_resolution_congr hU.convex hne hu₂ hu₂ (refl _) hfit' hfit' u u₀ hu) T

namespace Beside

variable (B : Beside D D₁ D₂) (B' : Beside D E₁ E₂)

set_option maxHeartbeats 400000 in
/-- **A map of pieces beside a still diagram acts on joins** by the map of the same pieces on the
right factor. -/
theorem component_joinMap (hright : U ⊆ {p | 0 < p.1}) (hA : AgreeOutside D₁ E₁ U m)
    {d : ℤ} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D₁ E₁ d}
    (hf : IsLocalMapWith U m tf f) {g : GradedChainMap N D₂ E₂ d}
    (hg : IsLocalMapWith U (D.numCrossings + m) tf g) (r : D.State) (r' : D₁.State)
    (u : E₁.State) (x : StateSpace N ℤ (D.resolution r))
    (y : StateSpace N ℤ (D₁.resolution r')) :
    g.component (B.joint (r, r')) (B'.joint (r, u))
        (joinMap (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
          (D₁.hasIntegralSplitting_resolution N r') x y) =
      joinMap (B'.webUnion r u) (D.hasIntegralSplitting_resolution N r)
        (E₁.hasIntegralSplitting_resolution N u) x (f.component r' u y) := by
  obtain ⟨hf₀, hf₁⟩ := hf r' u
  obtain ⟨hg₀, hg₁⟩ := hg (B.joint (r, r')) (B'.joint (r, u))
  by_cases hso : SameOuter D₁ E₁ m r' u
  swap
  · rw [hf₀ hso, hg₀ fun h => hso ((B.sameOuter_joint_iff B' r r r' u).1 h).2]
    simp
  have hin : innerState D₂ (D.numCrossings + m) (B.joint (r, r')) = innerState D₁ m r' :=
    funext (B.innerState_joint r r')
  have hin' : innerState E₂ (D.numCrossings + m) (B'.joint (r, u)) = innerState E₁ m u :=
    funext (B'.innerState_joint r u)
  have hg₁ := hg₁ ((B.sameOuter_joint_iff B' r r r' u).2 ⟨rfl, hso⟩)
  rw [hin, hin'] at hg₁
  obtain ⟨M, hM, eg⟩ := hg₁
  obtain ⟨W, hW, ef⟩ := hf₁ hso
  obtain ⟨hc, hc', hout⟩ := resolution_facts hA r' u
  rw [eg, ef, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    foamMap_joinMap_of_isRealizedBy hright hA.1 hA.2.1.isClosed hc hc' (hout hso) _
      (B'.webUnion r u) (hW j) (hM j)]

/-- A map of pieces beside a still diagram keeps the states of that diagram. -/
theorem component_eq_zero {d : ℤ} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {g : GradedChainMap N D₂ E₂ d} (hg : IsLocalMapWith U (D.numCrossings + m) tf g)
    {r u : D.State} (hne : u ≠ r) (r' : D₁.State) (u' : E₁.State) :
    g.component (B.joint (r, r')) (B'.joint (u, u')) = 0 :=
  (hg _ _).1 fun h => hne ((B.sameOuter_joint_iff B' r u r' u').1 h).1.symm

end Beside

/-- **A Reidemeister move beside a still diagram.** -/
theorem exists_isReidemeisterMap_beside (B : Beside D D₁ D₂) (B' : Beside D E₁ E₂)
    (hright : U ⊆ {p | 0 < p.1}) {f : GradedChainMap N D₁ E₁ 0}
    (hf : IsReidemeisterMap U f) :
    ∃ g : GradedChainMap N D₂ E₂ 0, IsReidemeisterMap U g ∧
      (∀ (r u : D.State) r' u', u ≠ r → g.component (B.joint (r, r')) (B'.joint (u, u')) = 0) ∧
      ∀ (r : D.State) r' u x y,
        g.component (B.joint (r, r')) (B'.joint (r, u))
            (joinMap (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
              (D₁.hasIntegralSplitting_resolution N r') x y) =
          joinMap (B'.webUnion r u) (D.hasIntegralSplitting_resolution N r)
            (E₁.hasIntegralSplitting_resolution N u) x (f.component r' u y) := by
  obtain ⟨m, tf, tg, hA, hlf, hequiv, hm⟩ := hf
  have hA₂ := B.agreeOutside B' hright hA
  have hin : SameInside D₁ D₂ U m (D.numCrossings + m) := B.sameInside hright
  have hin' : SameInside E₁ E₂ U m (D.numCrossings + m) := B'.sameInside hright
  obtain ⟨g, -, hg, -⟩ := hequiv D₂ E₂ _ hA₂ hin hin'
  exact ⟨g, isReidemeisterMap_of_isMoveMatrix hin hin' hA hequiv hm hA₂ hg,
    fun r u r' u' hne => B.component_eq_zero B' hg hne r' u',
    fun r r' u x y => B.component_joinMap B' hright hA hlf hg r r' u x y⟩

end FurtherProofs.SplitProduct

end
