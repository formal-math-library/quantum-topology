import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.CollapseProperties
import Canon.Published2.KZ.CollisionLimit

/-!
# Collapsing solutions of the Knizhnik–Zamolodchikov equation

A solution `G` of the Knizhnik–Zamolodchikov equation of `n + 1` points of the line collapses at the
pair of points `i`, `i + 1` to a function `G'` of `n` points, in the sense of
`Canon.NilpotentODE.IsCollapse`, exactly when `G'` is the official regularised limit
`Published2.KZ.IsCollisionLimit` of `G`, with the operator of the pair as exponent. This holds for
all solutions with nilpotent operators. For the collapse the two points move symmetrically to their
midpoint, while for the official limit only the second one moves; for solutions the limit does not
depend on this.

## Main results

* `Published2.Links.KZ.isCollapse_iff`
-/

open Filter Topology

namespace Published2.Links.KZ

open Canon Canon.NilpotentODE

variable {n : ℕ} (i : Fin n)

/-- The configuration with a new point at distance `w` after the `i`-th one has its pair at distance
`w`, about a midpoint that is moved by `w / 2`. -/
theorem splitPair_add_single (p : Fin n → ℝ) (w : ℝ) :
    splitPair i (p + Pi.single i (w / 2)) w = i.succ.insertNth (p i + w) p := by
  funext a
  refine Fin.succAboveCases i.succ ?_ (fun k ↦ ?_) a
  · rw [Fin.insertNth_apply_same]
    simp only [splitPair, Pi.add_apply, Function.comp_apply, predAbove_succ_pair, Pi.smul_apply,
      smul_eq_mul, splitDir_succ, Pi.single_eq_same]
    ring
  · rw [Fin.insertNth_apply_succAbove]
    rcases eq_or_ne k i with rfl | hk
    · rw [Fin.succAbove_succ_self]
      simp only [splitPair, Pi.add_apply, Function.comp_apply, predAbove_castSucc_pair,
        Pi.smul_apply, smul_eq_mul, splitDir_castSucc, Pi.single_eq_same]
      ring
    · have h : i.predAbove (i.succ.succAbove k) = k := by
        rcases lt_or_gt_of_ne hk with h | h
        · rw [Fin.succAbove_succ_of_le _ _ h.le, Fin.predAbove_castSucc_of_le _ _ h.le]
        · rw [Fin.succAbove_succ_of_lt _ _ h, Fin.predAbove_succ_of_le _ _ h.le]
      have h₁ : i.succ.succAbove k ≠ i.succ := Fin.succAbove_ne _ _
      have h₂ : i.succ.succAbove k ≠ i.castSucc := fun e ↦ hk (by
        rw [← h, e, predAbove_castSucc_pair])
      simp [splitPair, splitDir, h, h₁, h₂, hk]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸}
  {N : ℕ} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}

/-- A solution has a regularised limit at every collision of a pair of points. It does not depend on
whether both points of the pair move or only the second one. -/
theorem exists_tendsto_tendsto (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) {G : (Fin (n + 1) → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1))) {p : Fin n → ℝ}
    (hp : p ∈ orderedConfigs n) :
    ∃ L, Tendsto (fun w ↦ logExp (-pairChord i T) w * G (splitPair i p w)) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun w ↦ logExp (-pairChord i T) w * G (i.succ.insertNth (p i + w) p)) (𝓝[>] 0)
        (𝓝 L) := by
  obtain ⟨F', hF', h1⟩ := exists_configSolution hN.pow_eq_bot
    (IsInfinitesimalBraidFamily.merge_isInfinitesimalBraidFamily hT i.predAbove)
    (IsInfinitesimalBraidFamily.merge_mem hI _) (halfTurnCentre_mem i) 1
  obtain ⟨F, hF, h⟩ := exists_isCollapse i hN hT hI hF' hp
  -- an invertible solution, and the given one as its multiple by a constant
  obtain ⟨b, hb, hbmem⟩ := exists_splitPair_interval i hp
  have hord : ∀ w ∈ Set.Ioo 0 b, splitPair i p w ∈ orderedConfigs (n + 1) := fun w hw ↦
    splitPair_mem_orderedConfigs i (hbmem w (Set.Ioo_subset_Ico_self hw)) hw.1
  have hx₀ := hord (b / 2) ⟨half_pos hb, half_lt_self hb⟩
  obtain ⟨u, hu⟩ := h.isUnit hN hT hI hF (h1 ▸ isUnit_one) hx₀
  set c : 𝔸 := ↑u⁻¹ * G (splitPair i p (b / 2))
  have heq : Set.EqOn G (fun x ↦ F x * c) (orderedConfigs (n + 1)) :=
    eqOn_of_eq_at hN.pow_eq_bot hI hG (fun x hx ↦ ((hF x hx).mul_const' c).congr_fderiv (by
      ext v
      simp [mul_assoc])) hx₀ (by simp only [c, ← hu, Units.mul_inv_cancel_left])
  have hmove : Tendsto (fun w : ℝ ↦ p + Pi.single i (w / 2)) (𝓝[>] 0) (𝓝 p) := by
    exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (continuous_const.add
      ((continuous_single i).comp (continuous_id.div_const 2))) 0 p (by simp))
  have hid : Tendsto (fun w : ℝ ↦ w) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hlim := (h.tendsto_moving i hN hT hI hF hF' hp hmove hid).mul_const c
  refine ⟨F' p * c, ((h p hp).mul_const c).congr' ?_, hlim.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hb] with w hw
    rw [heq (hord w hw), mul_assoc]
  · filter_upwards [self_mem_nhdsWithin, (hmove.prodMk_nhds
      (hid.mono_right nhdsWithin_le_nhds)).eventually (eventually_splitPair_mem i hp)]
      with w hw hmem
    rw [← splitPair_add_single, heq (splitPair_mem_orderedConfigs i hmem hw), mul_assoc]

/-- A solution of the Knizhnik–Zamolodchikov equation collapses at a pair of points to the official
regularised limit at the collision of this pair. -/
theorem isCollapse_iff (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) {G : (Fin (n + 1) → ℂ) → 𝔸} {G' : (Fin n → ℂ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) (fun x ↦ G fun a ↦ x a) (orderedConfigs (n + 1))) :
    IsCollapse i T (fun x ↦ G fun a ↦ x a) (fun p ↦ G' fun a ↦ p a) ↔
      Published2.KZ.IsCollisionLimit i (T i.castSucc i.succ)
        ((fun (p : Fin n → ℝ) a ↦ (p a : ℂ)) '' orderedConfigs n) G G' := by
  rw [Published2.KZ.IsCollisionLimit, Set.forall_mem_image]
  refine forall₂_congr fun p hp ↦ ?_
  obtain ⟨L, h₁, h₂⟩ := exists_tendsto_tendsto i hN hT hI hG hp
  have e : (fun w : ℝ ↦ NormedSpace.exp (-(Real.log w : ℂ) • T i.castSucc i.succ) •
      G (i.succ.insertNth ((p i : ℂ) + w) fun a ↦ (p a : ℂ))) =
      fun w ↦ logExp (-pairChord i T) w * G fun a ↦ (i.succ.insertNth (p i + w) p : _ → ℝ) a := by
    funext w
    rw [logExp, smul_neg, ← neg_smul, smul_eq_mul]
    congr 2
    funext a
    refine Fin.succAboveCases i.succ ?_ (fun k ↦ ?_) a
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, Complex.ofReal_add]
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  rw [e]
  constructor <;> intro h
  · obtain rfl := tendsto_nhds_unique h₁ h
    exact h₂
  · obtain rfl := tendsto_nhds_unique h₂ h
    exact h₁

end Published2.Links.KZ
