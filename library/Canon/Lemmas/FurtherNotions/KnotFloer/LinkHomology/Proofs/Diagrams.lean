/-
Graded diagrams of the knots of the links of the three-sphere.
-/
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.AnalyticTubes
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.TubeFiltered
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TorusPieces
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.BigradedDiagram

/-!
# Graded diagrams of the knots of links

The knot of a link of the three-sphere has a diagram with analytic data on which the generators
carry a Maslov grading and an Alexander grading, and whose second basepoint filters the hat complex.

## Main results

* `FurtherNotions.KnotFloer.IsKnotification.exists_bigraded`.
-/

noncomputable section

open Set Metric Function HeegaardFloer FloerAnalysis FloerAnalysis.Link
open FurtherNotions.LinkKnotFloer FurtherProofs.RibbonDiagrams
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

/-- A diagram of a knot with analytic data is a numbered diagram of the knot. -/
private theorem exists_isDiagramOfLink {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {D : AnalyticDiagram o}
    (hd : 0 < D.genus + 1 - 1) {z : D.Surface}
    (h : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) :
    ∃ P : LinkPointed 1, P.IsDiagramOfLink o K id ∧
      IsTubedChain ⟨P.D, range P.z⟩ ⟨AnalyticBridge.pointed D hd, {z}⟩ := by
  have hr : range (K 0) = K.carrier := (iSup_unique fun i => range (K i)).symm
  have hmem := hr ▸ h.carrier_inter.ge.trans inter_subset_left
  refine ⟨_, LinkPointed.isDiagramOfLink_ofComplex D.isDiagram hd (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ => rfl) (z' := fun _ => z) (fun _ => rfl)
    ⟨h.isPointed, fun i => (h.crosses i).elim fun s h => h.elim fun t h => ⟨0, 0, s, t, h⟩,
      h.disjoint_basepoints, h.carrier_inter, h.lower_arcs, h.upper_arcs⟩ fun i => ?_, ?_⟩
  · rw [Subsingleton.elim (id i) 0]
    exact ⟨hmem (Or.inl ⟨0, rfl⟩), hmem (Or.inr ⟨0, rfl⟩)⟩
  · rw [show range (fun _ : Fin 1 => z) = {z} from range_const]
    exact .refl

/-- **Diagrams of the knots of links.**  The knot of a link of the three-sphere has a diagram with
analytic data, on which the second basepoint filters the hat complex and there are gradings. -/
theorem IsKnotification.exists_bigraded {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)} {Y : Type}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1) (z : D.Surface) (M A : D.Generator → ℤ),
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
        (fun _ => D.inclusion z) K ∧
      BP.IsFiltered ⟨AnalyticBridge.pointed D hd, {z}⟩ ∧
      IsBigraded (AnalyticBridge.pointed D hd) {z} M A := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  suffices H : ∃ (P : LinkPointed (m + 1)) (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
      (z : D.Surface), P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id ∧ P.D.IsAdmissible ∧
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
        (fun _ => D.inclusion z) K ∧
      IsTubedChain ⟨P.D, range P.z⟩ ⟨AnalyticBridge.pointed D hd, {z}⟩ by
    obtain ⟨P, D, hd, z, hP, hA, hD, hchain⟩ := H
    have hz : Injective P.z := by
      obtain ⟨H₁, H₂, ι, -, hL, -⟩ := hP
      exact hL.isPointed.2.basepoint_injective.of_comp
    obtain ⟨M, A, hMA⟩ := (hP.isValid hA).gradings
    obtain ⟨A₀, -, h₀, -⟩ := exists_isBigraded (hP.isValid hA) hz hMA
    obtain ⟨-, e, he⟩ := hchain.exists_isBigraded (finite_range _)
      (disjoint_range_w_of_isDiagramOfLink hP)
    exact ⟨D, hd, z, _, _, hD, IsTubedChain.isFiltered hP hA
      (E := AnalyticBridge.pointed D hd) (y := {z}) (by rwa [Finset.coe_singleton]), he _ _ h₀⟩
  obtain ⟨P, -, -, hP, hA, -⟩ := exists_linkPointed_isTorusPiece L (Nat.le_add_left 1 m)
  cases m with
  | zero =>
    cases hK with
    | join _ h => cases h
    | knot =>
      let M : Canon.ClosedOrientedManifold 3 :=
        ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (Manifold.sphereOrientation 3).toOther⟩
      have : ConnectedSpace M.carrier :=
        ‹ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)›
      have hL : IsKnotification (Manifold.sphereOrientation 3) L (Manifold.sphereOrientation 3) L :=
        .knot
      obtain ⟨_, E, y, V, e, -, hk, -, hE⟩ := hL.exists_isArcPlaced hP
      obtain ⟨-, x, -, hx⟩ := BP.IsArcPlaced.exists_isKnotDiagramOf (M := M) hE hk
      obtain ⟨D, hd, g, -, hD, -⟩ := exists_analyticDiagram_of_isKnotDiagramOf hk hx
      obtain ⟨P', hP', hchain⟩ := exists_isDiagramOfLink hd hD
      exact ⟨P', D, hd, g x, hP', hP'.isDiagramOf.isAdmissible_of_forall_isNull P'.k_eq
        Diag.isNull_sphere_three, hD, hchain⟩
  | succ m =>
    obtain ⟨_, D, hd, z, -, hD, hchain⟩ := hK.exists_analyticDiagram hP
    exact ⟨P, D, hd, z, hP, hA, hD, hchain⟩

end FurtherNotions.KnotFloer
