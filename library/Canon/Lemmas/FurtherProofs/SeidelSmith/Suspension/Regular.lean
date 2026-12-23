/-
Regular structures on the suspension of an exact motion.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Confined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.LeavingDiscs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.RestingRegular
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearSpan
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Stock
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.ConstantDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.KahlerRegular

/-!
# Transversality in the suspension

Shears of the structures of a suspension over a region that contains the motion make all discs
regular, when the discs at the two ends of the motion are.  A disc with a part in the planes that
leaves the region of rest is regular for generic shears, as their velocities take every vertical
value and the discs of the planes are regular; the other discs are products.

## Main results

* `SeidelSmith.IsSuspension.hasSpanningDirections`: shears complete the range of the linearised
  equation.
* `SeidelSmith.exists_regular_suspension`: regular structures exist.
-/

open EmbeddedKahler Filter FloerAnalysis Function HeegaardFloer Metric Set
open FloerAnalysis.Orientation (IsTamedPath)
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- Discs that are cut out have spanning directions, whatever the directions are. -/
theorem IsStraightPair.hasSpanningDirections_of_isCutOut {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {Tα Tβ : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X)) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hu : IsDiscBetween Tα Tβ J x y u) {Y : Type*}
    (vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {n : ℕ}
    (h : IsCutOutWithIndex J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x y) u n) :
    HasSpanningDirections p Tα Tβ vel J x y u := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ :=
    hT.exists_sectionChart hJ p hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hs, -⟩ := (hT.isCutOutWithIndex_iff hJ hI hp hp' hu hΦ hξ n).1 h
  exact ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, 0, Fin.elim0, fun i => i.elim0, fun η =>
    (hs η).imp fun ξ' h => ⟨0, by simpa using h⟩⟩

/-- When the discs that are not constant are regular, all discs are cut out. -/
theorem IsStraightPair.isRegularFor {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X)) (hp : 2 < p)
    (hp' : p ≠ ⊤) (h : ∀ x y u, IsDiscBetween Tα Tβ J x y u → (∃ z z', u z ≠ u z') →
      TR.IsRegularDisc p J Tα Tβ x y u) : IsRegularFor J Tα Tβ := by
  refine fun x hx y hy φ u hu => hT.exists_isCutOutWithIndex hJ hI hx hy hu hp hp' ?_
  obtain ⟨-, hw, rfl, hol⟩ := hu
  by_cases hne : ∃ z z', u z ≠ u z'
  · exact h x y u ⟨hx, hy, hw, hol⟩ hne
  simp only [not_exists, not_not] at hne
  have hux : u = ContinuousMap.const _ x :=
    ContinuousMap.ext fun z => (hne z ⟨-Complex.I, by simp⟩).trans (hw.1 _ rfl)
  obtain rfl : x = y := by
    rw [← hw.2.1 ⟨Complex.I, by simp⟩ rfl, hux, ContinuousMap.const_apply]
  exact hux ▸ hT.isRegularDisc_const hJ hx hp hp'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {F F' : ℝ → M → M} {L₀ L₁ K W W' : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- The products of the structures over the times of the motion are smooth. -/
theorem IsTamedFamily.isAlmostComplexPath_shearedPath (hJ : IsTamedFamily ι K J) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      (shearedPath fun ζ : PlanePair => J (bend ζ)) :=
  SeidelSmith.isAlmostComplexPath_shearedPath
    (fun r => (hJ.isTamedStructure r).isAlmostComplexPath) hJ.contDiffOn contMDiff_bend
    isAlmostComplexPath_complexStructurePath_planePair

/-- **Shears complete the range** of the linearised equation at every disc of the suspension. -/
theorem IsSuspension.hasSpanningDirections {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hι : IsKahlerEmbedding (d := d) ι) (hF : IsExactMotion (d := d) ι F F' L₁)
    (hJ : IsTamedFamily ι K J) (h₀ : IsRegularFor (J 0) L₀ (F 0 '' L₁))
    (h₁ : IsRegularFor (J 1) L₀ (F 1 '' L₁))
    (hW : IsConfinedMotion J F L₀ L₁ W W')
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}
    (hA : IsSuspension J (shearRegion (interior W')) A)
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
    (hAt : IsTamedPath (restingSet L₀) (movingSet F L₁) A)
    (hfred : HasFredholmDiscs p (restingSet L₀) (movingSet F L₁) A) (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : M × PlanePair} {u : C(closedBall (0 : ℂ) 1, M × PlanePair)}
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u) :
    HasSpanningDirections p (restingSet L₀) (movingSet F L₁)
      (fun Z : {Z // IsShear (fun ζ : PlanePair => J (bend ζ)) (shearRegion (interior W')) Z} =>
        fun _ => Z.1) A x y u := by
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have : T2Space M := hemb.isEmbedding.t2Space
  by_cases hrest : ∀ z, (u z).2 ∈ restRegion
  · obtain ⟨n, hn⟩ := hA.exists_isCutOutWithIndex_of_rest hF (fun p hp => hp.2) h₀ h₁ hu hrest
    exact hT.hasSpanningDirections_of_isCutOut hAt
      (isAlmostComplexPath_complexStructurePath_suspension hι) hp hp' hu _ hn
  · rw [not_forall] at hrest
    obtain ⟨U, hU, hUne, hUs, hUi⟩ := hA.exists_isOpen_injective hW hu hrest
    exact hT.hasSpanningDirections_of_shears hAt hfred hp hp' hu hJ.isAlmostComplexPath_shearedPath
      (isOpen_shearRegion isOpen_interior)
      (fun r hr hm hl => hA.exists_isFibred hp' hF hu hr hm hl) hU hUne hUs
      (fun z hz => ⟨fun h => (hUi z hz).2.1 (congrArg Prod.snd h),
        fun h => (hUi z hz).2.2.1 (congrArg Prod.snd h),
        fun t h => (hUi z hz).2.2.2.1 t (congrArg Prod.snd h)⟩)
      fun z hz => ⟨(hUi z hz).1, (hUi z hz).2.2.2.2⟩

/-- **Transversality in the suspension.**  When the discs at the two ends of a motion are regular,
some structure on the suspension that is sheared only over the motion has regular discs. -/
theorem exists_regular_suspension [FiniteDimensional ℂ E]
    (hι : IsKahlerEmbedding (d := d) ι) (hF : IsExactMotion (d := d) ι F F' L₁)
    (hJ : IsTamedFamily ι K J)
    (hs₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁)) (hs₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁))
    (hW : IsConfinedMotion J F L₀ L₁ W W')
    (hω : ∀ m ∈ L₀, ∀ v ∈ tangentVectors (d := d) L₀ m, ∀ w ∈ tangentVectors (d := d) L₀ m,
      inducedForm ι m v w = 0)
    (h₀ : IsRegularFor (J 0) L₀ (F 0 '' L₁)) (h₁ : IsRegularFor (J 1) L₀ (F 1 '' L₁)) :
    ∃ A, IsSuspension J (shearRegion (interior W')) A ∧
      IsRegularFor A (restingSet L₀) (movingSet F L₁) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ fun _ : M × PlanePair => (0 : ℝ) :=
    contMDiff_const
  have hemb' := isClosedEmbedding_suspensionMap hemb ha.continuous
  have : T2Space M := hemb.isEmbedding.t2Space
  have : SecondCountableTopology (M × PlanePair) := hemb'.isEmbedding.secondCountableTopology
  have hT := isStraightPair_suspension hF hs₀ hs₁
  have hI := isAlmostComplexPath_complexStructurePath_suspension hι
  have htame : ∀ A, IsSuspension J (shearRegion (interior W')) A →
      IsTamedPath (restingSet L₀) (movingSet F L₁) A := fun A hA =>
    hA.isTamedPath hι hF hJ hω hs₀.flattened_snd
  have hfred : ∀ A, IsSuspension J (shearRegion (interior W')) A →
      HasFredholmDiscs 4 (restingSet L₀) (movingSet F L₁) A := fun A hA =>
    hT.hasFredholmDiscs (htame A hA) hp hp' hI fun z hz => hT.exists_isEndBasis (htame A hA) hz
  let e : SuspensionSpace E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (SuspensionSpace E))) :=
    toEuclidean
  have T := hT.isStripTarget (e := e ∘ suspensionMap ι fun _ => 0)
    (isClosed_restingSet hW.isClosed_resting) (isClosed_movingSet hF hW.isClosed_moving)
    (hW.finite_inter hF hs₀ hs₁)
    (e.contDiff.contMDiff.comp (contMDiff_suspensionMap hι.1.contMDiff ha))
    (e.toHomeomorph.isClosedEmbedding.comp hemb') fun x => by
      rw [mfderiv_comp x (e.differentiable _).mdifferentiableAt
        ((contMDiff_suspensionMap hι.1.contMDiff ha x).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, e.fderiv]
      exact e.injective.comp (injective_mfderiv_suspensionMap hι.1.contMDiff
        (injective_mfderiv_of_isKahlerEmbedding hι) ha x)
  have : BaireSpace {A | IsSuspension J (shearRegion (interior W')) A} := baireSpace_sheared
  have : FirstCountableTopology {A | IsSuspension J (shearRegion (interior W')) A} :=
    firstCountableTopology_sheared
  have : Nonempty {A | IsSuspension J (shearRegion (interior W')) A} :=
    ⟨_, isSheared_shearedPath hJ.isAlmostComplexPath_shearedPath⟩
  obtain ⟨G, -, hGd, hG⟩ := (isPathStock_sheared htame).exists_isGδ_dense hT hfred hp hp' T
    fun A hA x y u hu _ => IsSuspension.hasSpanningDirections hι hF hJ h₀ h₁ hW hA hT (htame A hA)
      (hfred A hA) hp hp' hu
  obtain ⟨A, hA⟩ := hGd.nonempty
  exact ⟨A.1, A.2, hT.isRegularFor (htame _ A.2) hI hp hp' (hG A hA)⟩

end SeidelSmith
