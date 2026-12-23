/-
The children of the moved level sheet of a tight pair.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GoodStep
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelRim

/-!
# The children of the moved level sheet

The moved level sheet of a tight pair is as large as its copies of `R₊`, so no sheet with one more
copy gains more than another: its children are taut.

## Main results

* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_isStepSheet`
* `FurtherTheorems.ZeroSurgery.IsTightPair.isTaut_child`
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {P : Piece N} {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l n : ℕ} {ζ η : ℝ} {φ₀ ψ₀ φ ψ : N → ℂ}
  {U u v : N → ℝ} {V : Set N} {Φ : ℝ → N → ℂ}

/-- The sheet at the end of a level path is the first one moved. -/
theorem IsLevelPath.isMovedSheet (h : IsLevelPath P n U v Φ u) (hU : Continuous U) :
    P.IsMovedSheet (Φ 0) P (Φ 1) := by
  refine .of_path (.refl P) h.isSheetPath (F := fun x => 2 * π * (u x - levelClip n (U x)))
    (continuousOn_const.mul (h.continuousOn.sub
      ((contDiff_levelClip n).continuous.comp hU).continuousOn)) fun x hx => ?_
  rw [h.one_eq x hx, h.zero_eq, levelMap, levelMap, neg_mul, ← Circle.coe_exp, ← Circle.coe_mul,
    ← Circle.exp_add]
  ring_nf

/-- The Euler characteristic of a sheet of levels that have all the same. -/
theorem eulerCharacteristic_sheet_levelMap (hN : IsOrientableManifold 3 N)
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (ht : P.AreLevelsTransversal U) {R : ℤ}
    (hR : ∀ i ∈ Ico (0 : ℤ) n, HasEulerChar ↥(P.levelSlice U i) R) :
    eulerCharacteristic ↥(P.sheet (levelMap fun x => levelClip n (U x))) = n * R := by
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => levelClip n (U x) :=
    (contDiff_levelClip n).contMDiff.comp hU
  obtain ⟨m, -, hm⟩ := Piece.exists_sum_levelSlice (P := P) hN hW
    (areLevelsTransversal_levelClip ht hU.continuous)
  obtain ⟨χ, hχ, hsum⟩ := hm (Finset.Icc (-(m + n : ℕ) : ℤ) (m + n : ℕ))
    (Finset.Icc_subset_Icc (by simp) (by simp))
  have hs : P.sheet (levelMap fun x => levelClip n (U x)) =
      {x | 0 ≤ P.height x ∧ ∃ i : ℤ, levelClip n (U x) = i + 1 / 2} :=
    ext fun x => and_congr_right fun _ => levelMap_eq_one_iff
  rw [hs, hsum.eulerCharacteristic_eq]
  have hval : ∀ i, χ i = if i ∈ Finset.Ico (0 : ℤ) n then R else 0 := fun i => by
    have h1 := hχ i
    rw [levelSlice_levelClip] at h1
    by_cases hi : i ∈ Finset.Ico (0 : ℤ) n
    · rw [if_pos hi] at h1 ⊢
      exact h1.unique (hR i (Finset.mem_Ico.1 hi))
    · rw [if_neg hi] at h1 ⊢
      exact h1.unique hasEulerChar_of_isEmpty
  rw [Finset.sum_congr rfl fun i _ => hval i, Finset.sum_ite_mem, Finset.sum_const,
    Finset.inter_eq_right.2 fun i hi => ?_, Int.card_Ico]
  · simp
  · rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Icc]
    push_cast
    constructor <;> omega

/-- A sheet every component of which meets the edge has no sphere. -/
theorem sphereFree_of_meetsEdge (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) :
    SphereFree (P.sheet φ) := fun x hx => ⟨fun s =>
  have ⟨_, hy, hye⟩ := hm x hx
  hφ.height_ne_zero_of_sphere hy s hye⟩

/-- **The moved level sheet of a tight pair is a step sheet.** -/
theorem IsTightPair.exists_isStepSheet (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ Φ u, IsLevelPath P (k + l) (levelFun w v φ ψ) v Φ u →
      P.IsStepSheet (Φ 1) := by
  obtain ⟨w₀, hw₀, hlev⟩ := h.exists_levels
  refine ⟨min w₀ (1 / 4), by positivity, fun w hw Φ u hΦ => ?_⟩
  have hw4 : w ≤ 1 / 4 := (hw.2.trans_le (min_le_right _ _)).le
  obtain ⟨ht, hR, -, -, hmeet⟩ := hlev w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
  have hU := h.isLiftedPair.contMDiff_levelFun hw.1 hw4
  have hmoved := hΦ.isMovedSheet hU.continuous
  have hb := h.isBanded hΦ
  have hsheet := hmoved.isSheet
  have hm₀ : P.MeetsEdge (Φ 0) := fun x hx => by
    rw [hΦ.zero_eq] at hx ⊢
    obtain ⟨i, hi⟩ := levelMap_eq_one_iff.1 hx.2
    obtain ⟨hin, hUx⟩ := levelClip_eq_half_iff.1 hi
    refine (hmeet i x ⟨hx.1, hUx⟩).mono (inter_subset_inter_left _ ?_)
    refine connectedComponentIn_mono x fun y hy => ⟨hy.1, levelMap_eq_one_iff.2 ⟨i, ?_⟩⟩
    exact levelClip_eq_half_iff.2 ⟨hin, hy.2⟩
  have hm := hmoved.meetsEdge hm₀
  have hχ : eulerCharacteristic ↥(P.sheet (Φ 1)) = (k + l : ℕ) * eulerCharacteristic P.rPlus := by
    obtain ⟨g, -, hg⟩ := hmoved.exists_motion
    have q : P.sheet (Φ 1) ≃ₜ P.sheet (Φ 0) := g.toHomeomorph.subtype fun x => by rw [← hg]; rfl
    rw [eulerCharacteristic_eq_of_homotopyEquiv q.toHomotopyEquiv, hΦ.zero_eq]
    exact eulerCharacteristic_sheet_levelMap hN hU ht (by simpa using hR)
  have ho := h.isCountPair.isSideChoice
  have hs := isStraight_const P (-1) ⟨hb.pos, hb.le_one⟩
  refine ⟨hm, hb.not_hasTrivialCircle hN hsheet ho h.isCountPair.sidesAway
    h.isCountPair.not_hasFilledSphere, fun _ => -1, δ, o, k + l, hs, ho,
    ⟨hsheet, h.isShifted hΦ, sphereFree_of_meetsEdge hsheet hm⟩, fun φ' hφ' => ?_⟩
  rw [hχ]
  refine (eulerCharacteristic_sheet_le hN hP hs ho hφ').trans_eq ?_
  push_cast
  ring

/-- The moved level sheet has a normal rim, which lies in the bands. -/
theorem IsTightPair.hasNormalRim (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) (hf : P.filled.Nonempty)
    (hΦ : IsLevelPath P (k + l) U v Φ u) : P.HasNormalRim (Φ 1) ∧ P.HasBandRim (Φ 1) := by
  have hb := h.isBanded hΦ
  have hφ := hΦ.isSheetPath.isSheet 1 ⟨zero_le_one, le_rfl⟩
  have ho := h.isCountPair.isSideChoice
  have hoa := h.isCountPair.sidesAway
  have hturn : P.IsTurningOnSutures (Φ 1) := fun x _ => .inl fun y hy => by
    rw [h.eq_neg_one_of_suture hΦ (connectedComponentIn_subset _ _ hy)]
    norm_num
  exact ⟨hturn.hasNormalRim hφ (hb.not_hasTrivialCircle hN hφ ho hoa
    h.isCountPair.not_hasFilledSphere) (hP.noTrivialCircle_sutures hN hf)
    (hb.hasCoherentRim hN hφ ho hoa), (hb.isNormal hN hφ ho hoa).hasBandRim⟩

/-- Along the moved level sheet the children are taut and have sutures. -/
theorem IsTightPair.isTaut_child [ConnectedSpace N] (oN : ManifoldOrientation (𝓡 3) N)
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hP : P.IsTaut) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) (hΦ : IsLevelPath P (k + l) U v Φ u) (hstep : P.IsStepSheet (Φ 1))
    {Q : Piece N} (hQ : P.IsChild (Φ 1) Q) : Q.IsTaut ∧ Q.sutures.Nonempty := by
  have hφ := hΦ.isSheetPath.isSheet 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε, hε⟩ := hQ
  obtain ⟨ht, hQE⟩ := hstep.isTaut_of_hasEdgeSutures oN hP (fun x hx => by
    rwa [hE.isPreconnected.connectedComponentIn hx, inter_eq_right.2 fun y hy => hy.1])
    ((h.isBanded hΦ).hasNoCoherentLeaf hφ) hε
  obtain ⟨x, hx⟩ := hE.nonempty
  obtain ⟨y, hy⟩ := Q.isCompactSide.nonempty_edge Q.isConnected.nonempty fun hu => by
    obtain ⟨hpos, -⟩ := hε.side_subset (show x ∈ Q.side from hu.symm.subset (mem_univ x))
    exact (show 0 < P.height x from hpos).ne' hx
  exact ⟨ht, (hQE y hy).mono inter_subset_right⟩

end FurtherTheorems.ZeroSurgery

end
