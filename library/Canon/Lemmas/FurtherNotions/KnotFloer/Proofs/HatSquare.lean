/-
The signed complex of hat knot Floer homology at a generic path.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SquareZero
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.RigidKnotDiagram
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FloerAnalysis.Grid.SurfaceDiagram
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection

/-!
# The differential of hat knot Floer homology

On a diagram of a knot with a marked basepoint the disks that avoid both basepoints are those of the
blocked classes, and a basepoint may be moved to a marked point of its region.  So at a generic path
of every triple the signed differential squares to zero, and every disk of index one has a sign.

## Main results

* `FurtherNotions.KnotFloer.nonempty_orientation_and_holdsForGenericPath`: coherent systems exist, and
  at a generic path they have the square and the signs.
-/

noncomputable section

namespace FurtherNotions.KnotFloer

open Set Metric HeegaardFloer FloerAnalysis FarFloer.Signs
open scoped Manifold ContDiff

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The signed complex.**  A diagram of a knot with curves and every triple on it have coherent
systems of orientations.  At a generic path the differential `δ` of each system squares to zero,
each disk of index one has a sign, and finitely many classes off the basepoint have disks. -/
theorem nonempty_orientation_and_holdsForGenericPath (hd : 0 < d)
    (hD : IsKnotFilteredComplex.IsDiagramOf a b w z K) (hB : MeetsEveryRegion a b B)
    (hV : Disjoint (closure V) (torus a ∪ torus b)) (hT : ∃ J₀, IsNearlySymmetric a b B V η J₀) :
    Nonempty (CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V η J}
      (torus a) (torus b)) ∧
    HoldsForGenericPath hT fun J => (∀ o : CoherentOrientation
        {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V η J} (torus a) (torus b),
      (∀ δ : (↥(torus a ∩ torus b) →₀ ℤ) →ₗ[ℤ] (↥(torus a ∩ torus b) →₀ ℤ),
        δ = Finsupp.linearCombination ℤ (fun x => ∑ᶠ y : ↥(torus a ∩ torus b), Finsupp.single y
          (o.signedCount J x y fun φ =>
            AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk a b w φ 0 ∧
              AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk a b z φ 0)) →
        δ ∘ₗ δ = 0) ∧
        ∀ (x y : ↥(torus a ∩ torus b)) (φ : WhitneyClass (torus a) (torus b) x.1 y.1),
          HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 →
          ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x.1 y.1 φ,
            o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1) ∧
      ∀ x y : ↥(torus a ∩ torus b), {φ : WhitneyClass (torus a) (torus b) x.1 y.1 |
        HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧
          HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0 ∧
          (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x.1 y.1 φ).Nonempty}.Finite :=
    by
  obtain ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩ := hD
  obtain ⟨la, lb, -, hl, -⟩ := PointedDiagram.exists_lifts_of_isComplex hc
  have hι := hc.complexStructure.isEmbedding.injective
  obtain rfl : a = range ∘ la := funext fun k => by
    rw [ha, show α k = ι ∘ la k from funext fun u => ((hl k u).1).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  obtain rfl : b = range ∘ lb := funext fun k => by
    rw [hb, show β k = ι ∘ lb k from funext fun u => ((hl k u).2).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  have hd' : 0 < d + 1 - 1 := by omega
  have hw : ∀ j : Fin 1, ι ((fun _ : Fin 1 => w) j) = ![ι w] j := fun j => by
    rw [Subsingleton.elim j 0]
    rfl
  have hz : (ι ∘ fun _ : Fin 1 => z) = ![ι z] := funext fun j => by
    rw [Subsingleton.elim j 0]
    rfl
  -- the pointed diagram, and the basepoint moved to a marked point of its region
  let D := PointedDiagram.ofComplex (w' := fun _ => w) hc hd' hl hw
  have hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) (fun _ => z) K :=
    FloerAnalysis.Grid.isKnotDiagramOf_ofComplex hc hd' hl hw (hz ▸ hknot)
  have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K D _ hK
  let P : NearlySymmetricData D := ⟨B, V, η, hT.elim fun _ h => h.1, hB⟩
  obtain ⟨w', hwB, hw'⟩ := FloerAnalysis.Grid.exists_marked_mem_region D P
  let D' := FloerAnalysis.Grid.moveBasepoints D w' hw'
  let A : AnalyticData D' :=
    { marked := B
      nearDiagonal := V
      metric := η
      isData := P.isData
      meetsEveryRegion := hB
      disjoint_closure := hV
      w_mem := hwB }
  have hR' : BP.IsRigid D' (Set.finite_range fun _ : Fin D.k => z).toFinset :=
    ⟨(FloerAnalysis.Grid.vanishesOnPeriodic_moveBasepoints D w' hw' _).2 hR.vanishes,
      fun Q hQ => hR.eq_zero Q ((FloerAnalysis.Grid.isPeriodicDomain_moved D w' hw' Q).1 hQ)⟩
  have : CompactSpace S := D.isOfType.compactSpace
  have hsq := hasBlockedSquareZero hR' A
  have hsign := holdsForGenericPath_diskSign_eq_one_or A
  refine ⟨nonempty_pointedOrientation A, ?_⟩
  obtain ⟨U, hU, hUd, hUP⟩ := hsq.and_of_compactSpace hsign
  refine ⟨U, hU, hUd, fun J hJ => ⟨fun o => ⟨?_, (hUP J hJ).2 o⟩, fun x y => ?_⟩⟩
  swap
  · exact (A.finite_classes_of_isPath J.2.1 hR'.isAdmissible x y 1).subset fun φ hφ =>
      ⟨(isWFree_iff fun i => D'.w_notMem i).2 fun i =>
        (FloerAnalysis.Grid.isClassMultiplicity_moved D w' hw' i φ 0).2 hφ.2.1, hφ.1, hφ.2.2⟩
  rintro δ rfl
  rw [show Finsupp.linearCombination ℤ _ =
      blockedDifferential (D := D') (Set.finite_range fun _ : Fin D.k => z).toFinset o J.1 from ?_]
  · exact (hUP J hJ).1 o
  · refine congrArg (Finsupp.linearCombination ℤ)
      (funext fun x => finsum_congr fun y => congrArg (Finsupp.single y) ?_)
    refine congrArg (o.signedCount J x y) (funext fun φ => propext ?_)
    obtain ⟨μ, hμ, huniq⟩ := TR.existsUnique_isMaslovIndex (D := D') φ
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩
      refine ⟨fun ν hν => (h1 ν).1 hν, fun i n => ?_, fun q hq n => ?_⟩
      · exact (FloerAnalysis.Grid.isClassMultiplicity_moved D w' hw' i φ n).trans (h2 n)
      · obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
        exact h3 n
    · rintro ⟨h1, h2, h3⟩
      have h1' : ∀ ν, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ la) (range ∘ lb) φ ν ↔
          ν = 1 := fun ν => ⟨h1 ν, fun hν => hν.trans (h1 μ hμ).symm ▸ hμ⟩
      exact ⟨⟨h1', fun n => (FloerAnalysis.Grid.isClassMultiplicity_moved D w' hw' 0 φ n).symm.trans
        (h2 0 n)⟩, h1', h3 z ((Set.Finite.mem_toFinset _).2 ⟨0, rfl⟩)⟩

end FurtherNotions.KnotFloer
