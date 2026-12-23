/-
The times at which the inner point of a triangle on a long neck is in a small disc.
-/
import Canon.Lemmas.FloerAnalysis.LINK.InnerSquares
import Canon.Lemmas.FloerAnalysis.Stab.GlueDisk
import Canon.Lemmas.FurtherProofs.NeckTriangles.OuterPart

/-!
# The point inside

On the tuples with one point inside `‖ζ‖ < t ^ 3` and the others outside a structure of a long neck
is `i` on the point inside, so that this point moves holomorphically.  The other tuples with a
point in an open set `U` inside form an open set.

## Main definitions

* `FurtherProofs.NeckTriangles.crowdedTuples`: the tuples with a point in `U` that are not split.

## Main results

* `FurtherProofs.NeckTriangles.isSingleComponent_innerPoint`: the point inside is holomorphic.
* `FurtherProofs.NeckTriangles.IsNeckCoordinate.mem_crowdedTuples_or_mem_splitTuples`: the
  alternative.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

section Inner

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d : ℕ} {c₀ c : BoundaryCoordinates X 1} {t : ℝ} {β : ℂ → ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The point inside a solution is holomorphic where the tuple is split. -/
theorem mdifferentiableAt_innerPoint
    {J : ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    (hJ : IsNeckStructure c₀ K χ t c β g' J J')
    {u : ℂ → SymmetricProductSpace (ModelSurface c) (d + 1)} {z : ℂ} (hu : SolvesAt J' u z)
    (hz : u z ∈ splitTuples c c₀ t d) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => innerPoint c c₀ t (u w)) z := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_outerPiece c c₀ (t ^ 3)
  have hi := (mfderiv_eq_splitDeriv _ (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _) hf hf' hu.1 hz).2.1
  have h := (split_equation _ (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)
    hf hf' hu.1 hz (χ := torusFunction c χ) (J := fun _ => J) (s := 0) (A := J' (u z))
    (hJ.eq_split _ hz) (a := Complex.I) (b := (-1 : ℂ))
    ((congrArg₂ (fun a b : Fin (d + 1) → ℂ => a + b) hu.2
      ((congrArg (J' (u z)) (map_neg _ _)).trans (map_neg _ _))).trans (add_neg_cancel _))).2
  exact mdifferentiableAt_complex_of_real hi ((eq_neg_of_add_eq_zero_left h).trans
    ((congrArg (fun y : ℂ => -(Complex.I * y)) (map_neg _ (1 : ℂ))).trans
      (by rw [mul_neg, neg_neg]; rfl)))

omit [Nonempty X] in
/-- The point inside is the only one there. -/
theorem innerPoint_spec {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hy : y ∈ splitTuples c c₀ t d) :
    innerPoint c c₀ t y ∈ points y ∧ innerPoint c c₀ t y ∈ innerSide c c₀ (t ^ 3) ∧
      ∀ p ∈ points y, p ∈ innerSide c c₀ (t ^ 3) → p = innerPoint c c₀ t y := by
  set Φ := splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _) with hΦ
  obtain ⟨hsrc, hin⟩ := (mem_splitChart_source _ _ _).1 (Φ.map_target hy)
  have hpts : points y = (Φ.symm y).2 ::ₘ (points (Φ.symm y).1).map (outerPiece c c₀ (t ^ 3)) := by
    conv_lhs => rw [← Φ.right_inv hy, hΦ, coe_splitChart, points_gluePoint]
  refine ⟨by rw [hpts]; exact Multiset.mem_cons_self _ _, hin, fun p hp hpi => ?_⟩
  rw [hpts, Multiset.mem_cons, Multiset.mem_map] at hp
  rcases hp with h | ⟨a, ha, rfl⟩
  · exact h
  · exact absurd hpi (disjoint_left.1 (disjoint_outerPiece_innerSide c c₀ _)
      ((outerPiece c c₀ (t ^ 3)).map_source (hsrc a ha)))

/-- **The point inside is a single component** in every open set inside. -/
theorem isSingleComponent_innerPoint
    {J : ℂ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℂ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    {u : ℂ → SymmetricProductSpace (ModelSurface c) (d + 1)} {z : ℂ}
    (hJ : ∀ᶠ w in 𝓝 z, IsNeckStructure c₀ K χ t c β g' (J w) (J' w) ∧ SolvesAt (J' w) u w)
    (hz : u z ∈ splitTuples c c₀ t d) {φ : OpenPartialHomeomorph (ModelSurface c) ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c)) {U : Set (ModelSurface c)}
    (hU : IsOpen U) (hUi : U ⊆ innerSide c c₀ (t ^ 3)) (hUc : U ⊆ φ.source)
    (hzU : ∃ p ∈ points (u z), p ∈ U) : IsSingleComponent φ U u z := by
  obtain ⟨p, hp, hpU⟩ := hzU
  have hpi : innerPoint c c₀ t (u z) ∈ U := (innerPoint_spec hz).2.2 p hp (hUi hpU) ▸ hpU
  have hc := (mdifferentiableAt_innerPoint hJ.self_of_nhds.1 hJ.self_of_nhds.2 hz).continuousAt
  have hs : ∀ᶠ w in 𝓝 z, u w ∈ splitTuples c c₀ t d :=
    hJ.self_of_nhds.2.1.continuousAt.eventually (OpenPartialHomeomorph.open_target _ |>.mem_nhds hz)
  refine ⟨fun w => innerPoint c c₀ t (u w), hc, ?_⟩
  filter_upwards [hJ, hs, hc.eventually (hU.mem_nhds hpi)] with w hw hws hwU
  obtain ⟨h1, -, h3⟩ := innerPoint_spec hws
  exact ⟨h1, fun q hq hqU => h3 q hq (hUi hqU), mdifferentiableAt_iff_differentiableAt.1
    ((((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds (hUc hwU))).mdifferentiableAt (by simp)).comp w
        (mdifferentiableAt_innerPoint hw.1 hw.2 hws))⟩

open Classical in
/-- The tuples with a point in `U` and at least two inside `‖ζ‖ < t ^ 3`, or one in the band
`t ^ 4 < ‖ζ‖ < 2`. -/
def crowdedTuples (c c₀ : BoundaryCoordinates X 1) (t : ℝ) (d : ℕ) (U : Set (ModelSurface c)) :
    Set (SymmetricProductSpace (ModelSurface c) (d + 1)) :=
  {y | (∃ p ∈ points y, p ∈ U) ∧ (2 ≤ (points y).countP (· ∈ innerSide c c₀ (t ^ 3)) ∨
    ∃ p ∈ points y, p ∈ neckBand c c₀ (t ^ 4) 2)}

omit [Nonempty X] in
/-- They form an open set. -/
theorem isOpen_crowdedTuples {U : Set (ModelSurface c)} (hU : IsOpen U) :
    IsOpen (crowdedTuples c c₀ t d U) := by
  classical
  have hopen : IsOpen {y : SymmetricProductSpace (ModelSurface c) (d + 1) |
      2 ≤ (points y).countP (· ∈ innerSide c c₀ (t ^ 3))} := by
    rw [← isQuotientMap_mk.isOpen_preimage, isOpen_iff_mem_nhds]
    intro p hp
    have hev : ∀ᶠ q in 𝓝 p, ∀ m, p m ∈ innerSide c c₀ (t ^ 3) → q m ∈ innerSide c c₀ (t ^ 3) :=
      eventually_all.2 fun m => by
        by_cases hm : p m ∈ innerSide c c₀ (t ^ 3)
        · filter_upwards [(continuous_apply m).continuousAt.eventually
            ((isOpen_innerSide c c₀ _).mem_nhds hm)] with q hq _ using hq
        · exact Eventually.of_forall fun q h => absurd h hm
    filter_upwards [hev] with q hq
    refine le_trans (show 2 ≤ _ from hp) ?_
    simp only [points_mk, ← Fin.univ_val_map, Multiset.countP_map]
    exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun m => hq m)
  exact (Bubble.isOpen_setOf_exists_mem hU).inter (hopen.union
    (Bubble.isOpen_setOf_exists_mem (isOpen_neckBand _ _)))

omit [Nonempty X] in
/-- **The alternative.**  A tuple with a point in a set inside is split or among these tuples. -/
theorem IsNeckCoordinate.mem_crowdedTuples_or_mem_splitTuples [CompactSpace X] {B : ℝ}
    (hC : IsNeckCoordinate c₀ B t c β) {U : Set (ModelSurface c)}
    (hUi : U ⊆ innerSide c c₀ (t ^ 3)) {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hy : ∃ p ∈ points y, p ∈ U) : y ∈ crowdedTuples c c₀ t d U ∨ y ∈ splitTuples c c₀ t d := by
  classical
  refine or_iff_not_imp_left.2 fun hnot => ?_
  simp only [crowdedTuples, mem_ofPred_eq, hy, true_and, not_or, not_le, not_exists,
    not_and] at hnot
  obtain ⟨hcnt, hband⟩ := hnot
  have ht := hC.pos
  have ht1 : t < 1 := hC.lt_half.trans (by norm_num)
  obtain ⟨p, hp, hpU⟩ := hy
  refine (mem_splitChart_target_iff _ _ _).2 ⟨fun a ha => ?_, ?_⟩
  · by_cases hin : a ∈ innerSide c c₀ (t ^ 3)
    · exact Or.inr hin
    obtain ⟨x, hx, rfl⟩ := exists_oldMap_of_notMem_innerSide hin
    refine Or.inl (mem_outerPiece_target.2 ⟨fun hcl => ?_, (oldMap c).map_source hx⟩)
    obtain ⟨b, ⟨hb, hb₀, hbn⟩, hbx⟩ := hC.shrunk.frontier_innerSide hC.four_mul_le_cube
      ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num))
      (by rw [(isOpen_innerSide c c₀ _).frontier_eq]; exact ⟨hcl, hin⟩)
    rw [mem_preimage, mem_sphere_zero_iff_norm] at hbn
    refine hband _ ha (hbx ▸ ⟨b, ⟨hb, hb₀, ?_, ?_⟩, rfl⟩) <;> rw [hbn]
    · exact pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)
    · exact (pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)
  · have h1 : 0 < (points y).countP (· ∈ innerSide c c₀ (t ^ 3)) :=
      Multiset.countP_pos.2 ⟨p, hp, hUi hpU⟩
    convert le_antisymm (Nat.lt_succ_iff.1 hcnt) h1

end Inner

end FurtherProofs.NeckTriangles

end
