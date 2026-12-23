/-
Lemmas only: the hat knot Floer homology of a knot exists, is unique and is signed grid homology.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticKnotDiagram
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherNotions.KnotFloer.AnalyticKnotDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.CyclesModBoundaries
import Canon.Lemmas.FurtherNotions.KnotFloer.Orientation
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.Agreement
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.NormalisedGradings
import Canon.FurtherNotions.KnotFloer.HatHomology

/-!
# Hat knot Floer homology of every knot

Every knot in the three-sphere has a hat knot Floer homology with coefficients in any ring, counted
by holomorphic disks with coherent orientations.  In every bidegree it is the hat grid homology of
each grid diagram of the knot, with the signs of any sign assignment.  So it is unique up to
isomorphism in every bidegree.

## Main results

* `FurtherNotions.KnotFloer.isHatHomology_gridHomology`: the groups of a grid.
* `FurtherNotions.KnotFloer.exists_isHatHomology`: existence.
* `FurtherNotions.KnotFloer.IsHatHomology.nonempty_linearEquiv`: uniqueness.
* `FurtherNotions.KnotFloer.IsHatHomology.nonempty_linearEquiv_gridHomology`: agreement.
-/

open Set HeegaardFloer FloerAnalysis FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

section Diagram

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Set S} {w z : S}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The entries of the differential of a diagram of a knot are the signed numbers of the rigid disks
that avoid both basepoints. -/
theorem isSignedCount_differential (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (R : Type*) [CommRing R] :
    IsSignedCount o w z J (IsHatHomology.differential SymmetricProductSpace.mk a b w z J
      (fun _ _ φ O => o.diskSign J φ O) R) := by
  have := finite_generators h
  refine fun x y => (linearCombination_finsum_single_apply _ x y).trans (congrArg _ ?_)
  exact finsum_congr fun φ => @finsum_eq_if _ _ _ (Classical.propDecidable _) _

end Diagram

variable {R : Type} [CommRing R]
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {H H' : ℤ → ℤ → ModuleCat.{0} R} {n : ℕ} {E : Grid.Diagram n}

/-- **The groups of a grid.**  The hat homology of a grid of a knot, with the signs of a sign
assignment, is the hat knot Floer homology of the knot. -/
theorem isHatHomology_gridHomology (hE : E.Presents K) (Sg : Grid.SignAssignment n) (i : Fin n) :
    IsHatHomology R K fun m s => E.gridHomology R Sg.sign {i} m fun _ => (s : ℚ) := by
  obtain ⟨D, z, -, hD⟩ := Surgery.exists_analyticKnotDiagram K
  refine ⟨⟨D, z, hD⟩, fun D z hD or => ⟨univ, isOpen_univ, mem_univ _, ?_⟩⟩
  have hD' := isDiagramOf_of_isKnotDiagram hD
  obtain ⟨G, hG, hGd, h⟩ := holdsForGenericPath_linearEquiv_gridHomology.{0} hD'
    D.meetsEveryRegion D.disjoint_closure D.exists_isNearlySymmetric
  rw [inter_univ]
  refine ⟨G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨M, A, δ, C, F, hC, hH⟩ := h J hJ
  refine ⟨⟨M, A, δ, C, F, hC⟩, fun M' A' δ' C' F' hC' m s => ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_of_isKnotFilteredComplex hC hC'
  exact (hH or (isSignedCount_differential hD' or J R) hE Sg i m s).map LinearEquiv.symm

variable (R K) in
/-- **Existence.**  Every knot in the three-sphere has a hat knot Floer homology over every ring. -/
theorem exists_isHatHomology : ∃ H, IsHatHomology R K H := by
  obtain ⟨n, E, -, hE⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨Sg⟩ := Grid.nonempty_signAssignment n
  obtain ⟨m, rfl⟩ := hE.exists_add_two
  exact ⟨_, isHatHomology_gridHomology hE Sg 0⟩

/-- **Uniqueness.**  Any two hat knot Floer homologies of a knot are isomorphic in every bidegree.
-/
theorem IsHatHomology.nonempty_linearEquiv (h : IsHatHomology R K H) (h' : IsHatHomology R K H')
    (m s : ℤ) : Nonempty (H m s ≃ₗ[R] H' m s) := by
  obtain ⟨D, z, hD⟩ := h.1
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations D
  obtain ⟨J, ⟨⟨M, A, δ, C, F, hC⟩, hH⟩, -, hH'⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (h.2 D z hD or) (h'.2 D z hD or))
  exact (hH M A δ C F hC m s).elim fun e => (hH' M A δ C F hC m s).map fun e' => e.trans e'.symm

/-- **Agreement.**  The hat knot Floer homology of a knot is, in every bidegree, the hat homology of
every grid of the knot with the signs of a sign assignment. -/
theorem IsHatHomology.nonempty_linearEquiv_gridHomology (h : IsHatHomology R K H)
    (hE : E.Presents K) (Sg : Grid.SignAssignment n) (i : Fin n) (m s : ℤ) :
    Nonempty (H m s ≃ₗ[R] E.gridHomology R Sg.sign {i} m fun _ => (s : ℚ)) :=
  h.nonempty_linearEquiv (isHatHomology_gridHomology hE Sg i) m s

end FurtherNotions.KnotFloer

end
