/-
Regular structures are dense among those that are sheared over a given open set.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.EndBasis
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Subsets
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fredholm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.ClosedClass
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.Clocks

/-!
# Density of regular structures

Take a manifold times a pair of planes with two subsets that do not move, and a structure that is
sheared.  If all discs that leave the region of rest meet an open set, shears over this set make
them regular, and these shears may be taken small.

## Main results

* `SymplecticKhovanov.exists_isGδ_dense_isRegularDisc`: the density of regular structures.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {L V : Set M}
  {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O U : Set (M × PlanePair)}
  {A A₀ : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- When nothing moves, the second subset is a product. -/
theorem movingSet_id : movingSet (fun _ => id) V = V ×ˢ (unitCircle ×ˢ unitCircle) := by
  ext p
  simp only [movingSet, image_id, mem_ofPred_eq, mem_prod]
  tauto

/-- A disc that leaves the region of rest has ends over different corners. -/
theorem snd_ne_of_notMem_restRegion {x y : M × PlanePair}
    {u : C(closedBall (0 : ℂ) 1, M × PlanePair)} (hA : IsSheared J O A)
    (hu : IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u)
    (h : ∃ z, (u z).2 ∉ restRegion) : x.2 ≠ y.2 := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨b, hb, -⟩ := restingSet_inter_movingSet.subset hu.left_mem
  rw [movingSet_id] at hu
  have hv := isDiscBetween_basePart hA hu
  intro hxy
  rw [← hxy, hb] at hv
  obtain ⟨v₀, v₁, hv₀₁, h₀, h₁⟩ := exists_prodMk_planes hv
  have hc {c : Bool} {v : C(closedBall (0 : ℂ) 1, puncturedPlane)} (h : IsDiscBetween realLine
      unitCircle (complexStructurePath (d := 1) puncturedPlane) (corner c) (corner c) v) :
      v z = corner c := by
    obtain ⟨-, rfl⟩ | ⟨rfl, h, -⟩ := disc_corner h
    exacts [rfl, (Bool.false_ne_true h).elim]
  refine hz (mem_of_eq_of_mem ?_ (corners_mem_restRegion b))
  exact (DFunLike.congr_fun hv₀₁ z).trans (Prod.ext (hc h₀) (hc h₁))

/-- **Density of regular structures.**  If all discs that leave the region of rest meet an open set,
then among the structures that are sheared in it those with regular discs of this kind are dense. -/
theorem exists_isGδ_dense_isRegularDisc
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L) (movingSet (fun _ => id) V))
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      (complexStructurePath (d := d + (1 + 1)) (M × PlanePair)))
    {N : ℕ} {e : M × PlanePair → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin (d + (1 + 1)) → ℂ) (movingSet (fun _ => id) V) (restingSet L) e)
    (hU : IsOpen U) (hUO : U ⊆ O)
    (htame : ∀ A ∈ shearedOff J O U A₀, IsTamedPath (restingSet L) (movingSet (fun _ => id) V) A)
    (hmeet : ∀ A ∈ shearedOff J O U A₀, ∀ x y u,
      IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u →
        (∃ z, (u z).2 ∉ restRegion) → ∃ q ∈ HeegaardFloer.strip, stripForm u q ∈ U) :
    ∃ G : Set (shearedOff J O U A₀), IsGδ G ∧ Dense G ∧ ∀ A ∈ G, ∀ x y u,
      IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A.1 x y u →
        (∃ z, (u z).2 ∉ restRegion) →
          IsRegularDisc 4 A.1 (restingSet L) (movingSet (fun _ => id) V) x y u := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hemb := T.isClosedEmbedding.isEmbedding
  have : T2Space (M × PlanePair) := hemb.t2Space
  have : SecondCountableTopology (M × PlanePair) := hemb.secondCountableTopology
  have : T2Space M := .of_injective_continuous (f := fun m : M => (m, corners (true, true)))
    (fun _ _ h => congrArg Prod.fst h) (by fun_prop)
  have : BaireSpace (shearedOff J O U A₀) := baireSpace_shearedOff
  have : FirstCountableTopology (shearedOff J O U A₀) := firstCountableTopology_shearedOff
  have hfred : ∀ A ∈ shearedOff J O U A₀,
      HasFredholmDiscs 4 (restingSet L) (movingSet (fun _ => id) V) A := fun A hA =>
    hT.hasFredholmDiscs (htame A hA) hp hp' hI fun z hz => hT.exists_isEndBasis (htame A hA) hz
  -- the discs that leave the region are a countable union of closed classes
  have hrest : IsOpen restRegionᶜ := by
    simpa [shearRegion, compl_def] using
      (isOpen_shearRegion (isOpen_univ (X := Unit))).preimage (Continuous.prodMk_right ())
  obtain ⟨C, hC, hCr, hCu, -⟩ := hrest.exists_iUnion_isClosed
  have h𝒬 (k : ℕ) : IsClosed {u : C(closedBall (0 : ℂ) 1, M × PlanePair) | ∃ z, (u z).2 ∈ C k} := by
    have h := ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := closedBall (0 : ℂ) 1))
      ((hC k).preimage (continuous_snd (X := M))).isOpen_compl
    refine isOpen_compl_iff.1 ?_
    convert h
    ext u
    simp [MapsTo]
  have key (k : ℕ) := exists_isGδ_dense_of_isClosed (isPathStock_shearedOff hUO htame) hT
    hfred hp hp' T (h𝒬 k) fun A hA x y u hu𝒬 hu _ => by
      have hne := hu𝒬.imp fun z hz => hCr k hz
      obtain ⟨q, hq, hqU⟩ := hmeet A hA x y u hu hne
      have hxy := snd_ne_of_notMem_restRegion hA.1 hu hne
      have hAt := htame A hA
      have hAf := hfred A hA
      rw [movingSet_id] at hT hu hAt hAf ⊢
      have hv := isDiscBetween_basePart hA.1 hu
      obtain ⟨φ, k, hk⟩ := exists_isCutOutWithIndex_planes hv
      exact (hasClock_planes hv hxy).hasSpanningDirections hT hA.1 hAt hAf hp hp' hu
        isAlmostComplexPath_complexStructurePath_planePair hk hU hq hqU
  choose G hG hGd hreg using key
  refine ⟨⋂ k, G k, .iInter hG, dense_iInter_of_Gδ hG hGd, fun A hA x y u hu hne => ?_⟩
  have hxy := snd_ne_of_notMem_restRegion A.2.1 hu hne
  obtain ⟨z, hz⟩ := hne
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hCu.ge hz)
  exact hreg k A (mem_iInter.1 hA k) x y u ⟨z, hk⟩ hu ⟨⟨-Complex.I, by simp⟩, ⟨Complex.I, by simp⟩,
    fun h => hxy <| congrArg Prod.snd <|
      (hu.isWhitneyDisk.1 _ rfl).symm.trans (h.trans (hu.isWhitneyDisk.2.1 _ rfl))⟩

end SymplecticKhovanov
