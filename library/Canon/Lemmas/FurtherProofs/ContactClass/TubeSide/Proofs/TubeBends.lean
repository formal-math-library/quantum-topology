/-
The upper bodies of two turned two-handle triples have common bends off the tube.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Numbering
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.EdgePair
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Induction
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.RimAnnulus
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Side
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Top

/-!
# Common bends off the tube of the knot

The upper bodies of the second diagrams of two turned two-handle triples over one two-handle contain
the closed tube of the knot.  Each is the lower side of a Morse function which near the tube is the
function of the tube, so both are bent off the tube until flows that fix it carry the one to the
other.

## Main results

* `FurtherProofs.ContactClass.exists_isSideHeight_of_turnedTwoHandleTriple`: the function.
* `FurtherProofs.ContactClass.exists_bends_of_turnedTwoHandleTriple`: the common bends.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

open Canon BorderedFloer FloerTheory.BorderedUniqueness HeegaardFloer FloerAnalysis
  GaugeAnalysis.KnotExterior DualCore

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- The common surface of a turned two-handle triple is smoothly embedded. -/
theorem contMDiff_surfaceMap (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (surfaceMap σ) ∧
      ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (surfaceMap σ) p) := by
  have hc := D.isDiagram.complexStructure
  have hreal : ∀ {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
      [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {e : S → S'},
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e → ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e := fun he =>
    contMDiff_iff.2 ⟨he.continuous, fun x y =>
      ((contMDiff_iff.1 ((Transport.contMDiff_omega he).of_le le_top)).2 x y).restrict_scalars ℝ⟩
  have h1 := hreal σ.surfaceEquiv.2.1.2.2.2.2.2.1
  have h2 := hreal σ.surfaceEquiv.2.1.2.2.2.2.2.2
  let Φ : D₀.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface := ⟨σ.surfaceEquiv.1.toEquiv, h1, h2⟩
  refine ⟨hc.contMDiff.comp h1, fun p => ?_⟩
  rw [surfaceMap, mfderiv_comp p (hc.contMDiff.mdifferentiable (by simp) _)
    (h1.mdifferentiable (by simp) p)]
  refine (hc.injective_mfderiv _).comp ?_
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective

/-- The interior of the upper body is the complement of the lower one. -/
theorem interior_upperBody (D : AnalyticDiagram (-X.orientation)) :
    interior D.upperBody = D.lowerBodyᶜ :=
  MOV.interior_fst_eq D.isDiagram.isPointed.isHeegaardSplitting.symm

/-- The closed tube is where the level function is not positive. -/
theorem mem_closedTube_iff_levelFn (x : X.carrier) : x ∈ T.closedTube ↔ levelFn T x ≤ 0 := by
  by_cases hx : x ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := hx
    rw [T.apply_mem_closedTube_iff, levelFn_apply, ← not_lt, ← not_lt, profile_pos_iff, not_iff_not]
    constructor <;> intro h <;> nlinarith [norm_nonneg w]
  · rw [levelFn_of_notMem T hx]
    refine iff_of_false (fun h => hx ?_) (by norm_num)
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact image_subset_range _ _ hi

/-- **The height of a turned two-handle triple.** -/
theorem exists_isSideHeight_of_turnedTwoHandleTriple (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    ∃ F, IsSideHeight (levelFn T) (fun x => levelFn T x - 1) F ∧
      ∀ x, 0 < levelFn T x → (x ∈ interior D.upperBody ↔ F x < 0) := by
  obtain ⟨u, w, hu, hw, hup, hlow, hrise, hcrit⟩ := exists_side D
  have hsp := D.isDiagram.isPointed.isHeegaardSplitting
  have hreg : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0 := fun x hx h0 => by
    obtain ⟨v, hv, -⟩ := hrise x hx
    have : differential (𝓡 3) 𝓘(ℝ, ℝ) u x v = 0 := DFunLike.congr_fun h0 v
    exact hv.ne this
  have hint : ∀ x, x ∈ interior D.upperBody ↔ 0 < u x := fun x => by
    rw [interior_upperBody, mem_compl_iff, hlow, not_le]
  have hku : ∀ x, levelFn T x ≤ 0 → 0 < u x := fun x hx => not_le.1 fun hle =>
    (σ.surfaceEquiv.2.2.1 ((mem_closedTube_iff_levelFn x).2 hx)).2 ((hlow x).2 hle)
  obtain ⟨n, b, g, hs⟩ := exists_isCoreSystem σ
  obtain ⟨_, _, φ, hφT, hφ⟩ := exists_exterior T
  obtain ⟨a, l, ha, -, -, hwb⟩ := hs.exists_isWeakCompressionBody hφ hφT
  have hW : (Subtype.val ⁻¹' D.upperBody : Set ↥T.exterior) = {x : ↥T.exterior | 0 ≤ u x} :=
    Set.ext fun x => hup x
  have hS : (Subtype.val ⁻¹' (D.lowerBody ∩ D.upperBody) : Set ↥T.exterior) =
      {x : ↥T.exterior | u x = 0} :=
    Set.ext fun x => (and_congr (hlow x) (hup x)).trans le_antisymm_iff.symm
  rw [hW, hS] at hwb
  have : CompactSpace D₀.Surface := by
    rw [← isCompact_univ_iff, (isEmbedding_surfaceMap (σ := σ)).isCompact_iff, image_univ,
      range_surfaceMap]
    exact (hsp.isClosed_fst.inter hsp.isClosed_snd).isCompact
  -- the upper body lies in three-space
  obtain ⟨v, -⟩ := hsp.exists_homeomorph_snd
  let Λ : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := .ofFinrankEq (by simp)
  classical
  let j : ↥T.exterior → EuclideanSpace ℝ (Fin 3) := fun y =>
    if hy : (y : X.carrier) ∈ D.upperBody then Λ (v ⟨y, hy⟩) else 0
  have hj : ∀ y : ↥{x : ↥T.exterior | 0 ≤ u x}, j y = Λ (v ⟨y, (hup _).2 y.2⟩) := fun y =>
    dif_pos ((hup _).2 y.2)
  have hcirc : ∀ i, IsTwoSidedCircle u fun z => (a i z : X.carrier) := fun i => by
    have := isTwoSidedCircle_of_isSmoothEmbedding (contMDiff_surfaceMap σ).1
      isEmbedding_surfaceMap.injective (contMDiff_surfaceMap σ).2 (h := u) (fun p => by
        have := range_surfaceMap.subset (mem_range_self (f := surfaceMap σ) p)
        exact le_antisymm ((hlow _).1 this.1) ((hup _).1 this.2)) (hs.smooth i.succ).1
    exact (funext fun z => ha i z : (fun z => (a i z : X.carrier)) = _) ▸ this
  obtain ⟨f, hf⟩ := exists_isLowHeight_of_isWeakCompressionBody hφ hφT hu hreg hku hcirc hwb
    (j := j) (continuousOn_iff_continuous_domRestrict.2 ((by fun_prop : Continuous fun y :
      ↥{x : ↥T.exterior | 0 ≤ u x} => Λ (v ⟨y, (hup _).2 y.2⟩)).congr fun y => (hj y).symm))
    fun y hy z hz hyz => by
      have h1 := congrArg Subtype.val (v.injective (Subtype.ext (Λ.injective
        ((hj ⟨y, hy⟩).symm.trans (hyz.trans (hj ⟨z, hz⟩))))))
      exact Subtype.ext h1
  obtain ⟨F, hF, hFu⟩ := hf.exists_isSideHeight (contMDiff_levelFn T) hu hku hw hrise hcrit
  exact ⟨F, hF, fun x hx => (hint x).trans (hFu x hx).symm⟩

/-- **Common bends of two turned two-handle triples.** -/
theorem exists_bends_of_turnedTwoHandleTriple (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    {D₁ : AnalyticDiagram (-X₀.orientation)} {J₁ : D₁.StructurePath}
    {D' : AnalyticDiagram (-X.orientation)} {J' : D'.StructurePath}
    (σ' : TurnedTwoHandleTriple h D₁ J₁ D' J') :
    ∃ V V', Relation.ReflTransGen (HandleCalculus.IsBendOff T.closedTube) (interior D.upperBody) V ∧
      Relation.ReflTransGen (HandleCalculus.IsBendOff T.closedTube) (interior D'.upperBody) V' ∧
      HandleCalculus.IsFlowMovableOff 3 T.closedTube V V' := by
  have h2 : ∀ x, levelFn T x ≤ 2 := fun x => by
    by_cases hx : x ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hx
      rw [levelFn_apply]
      rcases le_or_gt (‖w‖ ^ 2 - 1) 2 with h | h
      · have h0 := Real.smoothTransition.nonneg (‖w‖ ^ 2 - 1 - 1)
        have h1 := Real.smoothTransition.le_one (‖w‖ ^ 2 - 1 - 1)
        unfold profile
        rcases le_or_gt (‖w‖ ^ 2 - 1) 1 with h' | h'
        · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h')]
          linarith
        · nlinarith
      · rw [profile_of_two_le h.le]
        exact one_le_two
    · rw [levelFn_of_notMem T hx]
      exact one_le_two
  have hin : ∀ {D : AnalyticDiagram (-X.orientation)}, T.closedTube ⊆ D.upperBody \ D.lowerBody →
      T.closedTube ⊆ interior D.upperBody := fun {D} hT => by
    rw [interior_upperBody]
    exact fun x hx => (hT hx).2
  obtain ⟨Y, hY⟩ := exists_isEdgePair (contMDiff_levelFn T)
    (fun x => surjective_mfderiv_levelFn T) h2
  obtain ⟨F, hF, hFD⟩ := exists_isSideHeight_of_turnedTwoHandleTriple σ
  obtain ⟨F', hF', hFD'⟩ := exists_isSideHeight_of_turnedTwoHandleTriple σ'
  have hT := fun x hx => hin σ.surfaceEquiv.2.2.1 ((mem_closedTube_iff_levelFn x).2 hx)
  have hT' := fun x hx => hin σ'.surfaceEquiv.2.2.1 ((mem_closedTube_iff_levelFn x).2 hx)
  rw [show T.closedTube = {x | levelFn T x ≤ 0} from Set.ext mem_closedTube_iff_levelFn]
  exact hY.exists_bends hF hF' hFD hFD' fun x hx => iff_of_true (hT x hx) (hT' x hx)

end FurtherProofs.ContactClass

end
