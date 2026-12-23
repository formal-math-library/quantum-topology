/-
Lemmas only: the systems of orientations with free hat homology on every diagram.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BasePartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.ReadRanks
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.Links2.Proofs.ArcPlaced.HeegaardDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.CrossedStages

/-!
# Free homology of connected sums of copies of `S² × S¹`

Surgeries on framed zero-spheres lead from the three-sphere to a connected sum of copies of
`S² × S¹`.  On an admissible diagram of such a manifold whose generators are joined by classes of
disks there is a system of orientations for which the hat homology over the integers is free and not
zero (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 11.1, and *Holomorphic disks and knot invariants*, §2).  Some diagram has
a system with zero differential, and moves carry its groups to every other diagram.

## Main results

* `FurtherNotions.KnotFloer.exists_free_orientations`: the system.
-/

open Set Finsupp Module HeegaardFloer FloerAnalysis FloerAnalysis.MOV Metric
open ComparisonTheorems.HatHomology FurtherProofs.RibbonDiagrams
open FarFloer.Based (NearlySymmetricData Systems hatSigned)
open FarFloer.Signs (toBasedData toBasedDiagram)
open FarFloer.Sutured (restrictMap)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

/-- Without differential the groups of all generators are free, on as many elements. -/
theorem free_and_finsum_finrank_group {D : PointedDiagram} {z : Finset D.Surface}
    (N : GradedPart (toBasedDiagram D) z) (hN : N.gens = univ) {A : AnalyticData D}
    {o : Systems (toBasedData A)}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : hatSigned o J = 0) : (∀ m, Module.Free ℤ (N.group o J univ m)) ∧
      ∑ᶠ m, finrank ℤ (N.group o J univ m) = Nat.card D.Generator := by
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite ↥(N.levels univ)
  have h₀ : restrictMap (N.levels univ) (N.levels univ) (hatSigned o J) = 0 := by
    simp [restrictMap, h]
  obtain ⟨e⟩ := nonempty_cyclesModBoundaries_equiv (R := ℤ)
    (d := restrictMap (N.levels univ) (N.levels univ) (hatSigned o J)) (S := univ) (B := univ)
    (fun _ _ => by rw [h₀]; rfl) fun _ _ => by rw [h₀]; rfl
  have := Module.Free.of_equiv e.symm
  obtain ⟨hfree, hsum⟩ := free_and_finsum_finrank (M := fun x : ↥(N.levels univ) => N.maslov x.1.1)
    (D := restrictMap (N.levels univ) (N.levels univ) (hatSigned o J)) fun x => by
      rw [h₀]
      exact zero_mem _
  refine ⟨hfree, hsum.trans (e.finrank_eq.trans ?_)⟩
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card, Nat.card_univ]
  exact Nat.card_congr ⟨fun x => x.1.1, fun x => ⟨⟨x, mem_univ _⟩, hN.ge (mem_univ _), mem_univ _⟩,
    fun _ => rfl, fun _ => rfl⟩

variable {N : BordismB.ClosedOrientedManifold 3}

/-- **Free homology** of a manifold that has a diagram with crossed systems: its rank is two to the
number of the circles of that diagram but one. -/
theorem exists_free_orientations_of_hasCrossedSystems {E : PointedDiagram}
    (hE : IsBasedDiagramOf N E) (hc : HasCrossedSystems E) (D : AnalyticDiagram N.orientation)
    (hg : 0 < D.genus) (hD : D.IsAdmissible)
    (hone : ∀ x y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct))) :
    ∃ or : D.Orientations, D.HoldsForGenericPath fun J =>
      Module.Free ℤ (D.integralHomology or J .hat univ) ∧
        finrank ℤ (D.integralHomology or J .hat univ) = 2 ^ (E.d - 1) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨_, hk, H₁, H₂, ι, hE⟩ := hE
  have := hE.isPointed.isHeegaardSplitting.connectedSpace
  -- a diagram with zero differential
  obtain ⟨A, hside, hcard, hA, ⟨M, hM⟩, hzero⟩ :=
    exists_stage_hatSigned_eq_zero (M := N.toOther) (Stage.ofDiagram hk hE) hc
  have hS : IsSide A.side := hside ▸ BP.isSide_interior_fst hE.complexStructure.isHeegaardSplitting
    hE.complexStructure.contMDiff hE.complexStructure.isEmbedding
    hE.complexStructure.injective_mfderiv hE.complexStructure.range_eq
  have hAN : A.diagram.IsDiagramOf N.orientation := ⟨_, _, _,
    Published2.Links.ArcPlaced.isComplexHeegaardDiagram_of_isPlaced A.placed hS
      A.diagram.genus_add_k_sub_one A.diagram.w_injective A.diagram.w_notMem
      A.diagram.lower_component A.diagram.upper_component⟩
  obtain ⟨B⟩ := Diag.nonempty_analyticData A.diagram
  obtain ⟨J₀, hJ₀, hr₀, o', ho'⟩ := hzero B (B.holdsForGenericPath_isHatRegular hp hp')
  let N' := GradedPart.ofDegree hM
  obtain ⟨hfree, hsum⟩ := free_and_finsum_finrank_group N' rfl ho'
  -- its groups on the given diagram
  have hDN : (AnalyticBridge.pointed D hd).IsDiagramOf N.orientation :=
    PointedDiagram.isDiagramOf_ofComplex _ _ _ _
  have hDA := AnalyticBridge.isAdmissible_pointed D hd hD
  obtain ⟨or, hor⟩ := (arePartners_of_isDiagramOf rfl A.k_eq_one hDN hAN hDA hA).1
    (toBasedData (AnalyticBridge.data D hd)) (toBasedData B) o'
  obtain ⟨G, hG⟩ := hor N'
  have hoff : ∀ {P : PointedDiagram}, P.IsAdmissible → ∀ p ∈ baseMarks P,
      p ∉ (⋃ i, range (P.lower i)) ∪ ⋃ j, range (P.upper j) := fun hP _ hp =>
    BP.notMem_circleSet_of_vanishesOnPeriodic (isFiltered_baseMarks hP).2 hp
  obtain ⟨J', hJG, hr', hJ'⟩ := (toBasedData B).exists_of_holdsForGenericPath hG
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (B.holdsForGenericPath_isHatRegular hp hp'))
  refine ⟨or, AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_and_data
    hd (AnalyticBridge.holdsForGenericPath_of_data D hd hJG)
      (NearlySymmetricData.HoldsForGenericPath.and_isPath
        (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp')))
    fun J ⟨h, hr, hJ⟩ => ?_⟩
  let f := fun m => (N'.haveSameGroups_of_isHatRegular (hoff hA) hA hp hp' o' hJ₀ hJ' hr₀ hr' univ
    ordConnected_univ m).some.trans (h univ ordConnected_univ m).some
  have hgens : G.gens = univ := by
    obtain ⟨x, hx⟩ : G.gens.Nonempty := by
      by_contra hem
      have : IsEmpty ↥(G.levels univ) := ⟨fun x => hem ⟨_, x.2.1⟩⟩
      have h₀ : ∀ m, finrank ℤ (N'.group o' J₀ univ m) = 0 := fun m => by
        have : Subsingleton (G.group (A := toBasedData (AnalyticBridge.data D hd)) or J univ m) :=
          inferInstance
        have := (f m).toEquiv.subsingleton
        exact finrank_zero_of_subsingleton
      rw [finsum_eq_zero_of_forall_eq_zero h₀, hcard] at hsum
      exact absurd hsum.symm (by positivity)
    exact eq_univ_of_forall fun y => (hone x y).elim fun φ => G.mem_of_class φ hx
  obtain ⟨h₁, h₂⟩ := free_and_finrank_integralHomology hd hD hp hp' or hJ hr (hoff hDA) G hgens
    fun m => .of_equiv (f m)
  exact ⟨h₁, h₂.trans ((finsum_congr fun m => (f m).finrank_eq.symm).trans (hsum.trans hcard))⟩

/-- **Free homology** of a connected sum of copies of `S² × S¹`. -/
theorem exists_free_orientations (hN : Relation.ReflTransGen IsOneHandleSurgery
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } N)
    (D : AnalyticDiagram N.orientation) (hg : 0 < D.genus) (hD : D.IsAdmissible)
    (hone : ∀ x y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct))) :
    ∃ or : D.Orientations, D.HoldsForGenericPath fun J =>
      Module.Free ℤ (D.integralHomology or J .hat univ) ∧
        Nontrivial (D.integralHomology or J .hat univ) := by
  obtain ⟨E, hE, hc⟩ := exists_hasCrossedSystems hN
  obtain ⟨or, hor⟩ := exists_free_orientations_of_hasCrossedSystems hE hc D hg hD hone
  exact ⟨or, AnalyticDiagram.holdsForGenericPath_mono hor fun J ⟨hf, hr⟩ => ⟨hf,
    nontrivial_of_finrank_pos (R := ℤ) (hr ▸ by positivity)⟩⟩

end FurtherNotions.KnotFloer

end
