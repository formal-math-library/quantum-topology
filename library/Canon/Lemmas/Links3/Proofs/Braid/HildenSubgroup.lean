/-
The braids of four strands that keep every plat are the Hilden subgroup.
-/
import Canon.Bridge.Proofs.Braid.Group
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.BaseKnots
import Canon.Lemmas.Links3.Proofs.Braid.SlopeStabiliser
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.DiagramValue
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.NotUnknot
import Canon.Published3.Braid.HildenSubgroup

/-!
# The braids of four strands that keep every plat

The proofs on plats of four strands use the braids that change no plat when they are put below it,
next to two minima side by side. They are the elements of the Hilden subgroup.

The generators of the Hilden subgroup keep every plat by moves of the minima. Conversely, the
braids of four strands act on pairs of coprime integers, which are the slopes of two minima in a
sphere with four marked points. A braid that keeps every plat keeps the slope of the minima, since
otherwise the unknot would be a two-bridge knot of a type `(p, m)` with `p > 1` odd; and a braid
that keeps this slope is a product of the generators.

## Main results

* `Published3.Links.Hilden.map_hildenSubgroup_eq`: the two subgroups agree.
-/

open Canon Canon.BraidGroup Canon.BridgePlat Canon.SlicedTangle

namespace Published3.Links.Hilden

/-! ### The trivial plat -/

/-- Two minima side by side under two nested maxima are one circle. -/
theorem plainIsotopic_platWord_nil : PlainIsotopic [] [] (closeLong [])
    (platWord false [] upEnd upEnd upEnd downEnd) := by
  have hz : PlainIsotopic [downEnd] [downEnd]
      [⟨[downEnd], .cup upEnd, []⟩, ⟨[], .cap downEnd, [downEnd]⟩] [] :=
    ⟨by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip], rfl,
      .rel _ _ ⟨[], [], _, _, [], [], .turaev (.zigzagLeft downEnd), by simp [TangleEnd.flip],
        by simp⟩⟩
  have hc : PlainIsotopic (κ := Unit) [] [upEnd, downEnd] [⟨[], .cup upEnd, []⟩]
      [⟨[], .cup upEnd, []⟩] :=
    .refl (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip])
  have hd : PlainIsotopic (κ := Unit) [upEnd, downEnd] [] [⟨[], .cap upEnd, []⟩]
      [⟨[], .cap upEnd, []⟩] :=
    .refl (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip])
  simpa [closeLong, platWord, platCups, platCaps, braidSlices, Slice.whisker, TangleEnd.flip] using
    (hc.append ((hz.symm.whisker [upEnd] []).append hd))

/-- The unknot is the plat of the trivial braid. -/
theorem exists_isUnknot_isPlatOf : ∃ K : Canon.Knot, K.1.IsUnknot ∧ IsPlatOf K 1 false := by
  have hw : ofWord ([] : BraidWord (2 * 0 + 1)) ∈ pureBraidGroup (2 * 0 + 1) := by
    rw [ofWord_nil]
    exact one_mem _
  obtain ⟨v, hv, i⟩ := exists_hasValue_knotShortCircuitDiagram hw
  obtain ⟨K, hK, hKv⟩ := Canon.Knot.exists_hasWord_of_isPlanar (isPlanar_knotShortCircuitDiagram hw)
    (numComponents_knotShortCircuitDiagram _) hv
  exact ⟨K, (UnorientedDiagram.Represents.of_linkDiagram hK
      ⟨rfl, Equiv.refl _, fun _ => false, fun x => by simp⟩).isUnknot_of_numCrossings_le_one
        (numComponents_knotShortCircuitDiagram _) (Nat.zero_le 1),
    [], upEnd, upEnd, upEnd, downEnd, ofWord_nil, rfl,
    (hKv.congr i).congr plainIsotopic_platWord_nil⟩

/-- The action keeps pairs of coprime integers. -/
theorem isCoprime_platAction (β : Canon.BraidGroup 4) {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) :
    IsCoprime (platAction β v).1 (platAction β v).2 := by
  have h : ∀ i : Fin (4 - 1), ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 ↔
      IsCoprime (platAction (σ i) u).1 (platAction (σ i) u).2 := fun i u => by
    rw [platAction_σ]
    fin_cases i
    · exact (IsCoprime.add_mul_right_left_iff (z := 1)).symm.trans (by simp)
    · exact (IsCoprime.add_mul_left_right_iff (z := -1)).symm.trans (by simp [sub_eq_add_neg])
    · exact (IsCoprime.add_mul_right_left_iff (z := 1)).symm.trans (by simp)
  induction β using Canon.BraidGroup.induction_on with
  | one => simpa using hv
  | σ_mul i β ih =>
    rw [map_mul, Equiv.Perm.mul_apply]
    exact (h i _).1 ih
  | inv_σ_mul i β ih =>
    rw [h i, map_mul, ← Equiv.Perm.mul_apply, map_inv, mul_inv_cancel_left]
    exact ih

/-- A braid that keeps every plat keeps the slope of the minima. -/
theorem platAction_eq_zero {β : Canon.BraidGroup 4} (hβ : β ∈ sideStabiliser) :
    (platAction β (1, 0)).2 = 0 := by
  by_contra hw
  have hc := isCoprime_platAction β (v := (1, 0)) isCoprime_one_left
  generalize hv : platAction β (1, 0) = v at hw hc
  obtain ⟨x, w⟩ := v
  dsimp only at hw hc
  obtain ⟨K, hK, hplat⟩ := exists_isUnknot_isPlatOf
  set k := (|x| + 3) * w with hk
  have h1 : IsPlatOf K (σ 0 ^ k) false := by simpa using (zpow_mem kink_mem k K 1).2 hplat
  obtain ⟨m, -, hm⟩ := exists_isTwoBridgeOfType_of_isPlatOf ((hβ K (σ 0 ^ k)).2 h1)
    (d := x + k * w) (n := w) (by
      rw [map_mul, Equiv.Perm.mul_apply, show platBase false = (1, 0) from rfl, hv, map_zpow,
        platAction_σ]
      exact sideShear_zpow_apply k _)
  have h2 : 1 < x + k * w := by
    have : 0 < w ^ 2 := by positivity
    nlinarith [neg_abs_le x, abs_nonneg x]
  have h3 : Odd (x + k * w) := by
    have h33 : Odd (3 : ℤ) := by decide
    by_cases hw2 : Even w
    · refine Odd.add_even (Int.not_even_iff_odd.1 fun hx => ?_) (hw2.mul_left _)
      exact absurd (hc.isUnit_of_dvd' (even_iff_two_dvd.1 hx) (even_iff_two_dvd.1 hw2)) (by decide)
    · have hw3 := Int.not_even_iff_odd.1 hw2
      by_cases hx : Even x
      · exact hx.add_odd ((((even_abs.2 hx).add_odd h33).mul hw3).mul hw3)
      · have hx' := Int.not_even_iff_odd.1 hx
        exact hx'.add_even ((((odd_abs.2 hx').add_odd h33).mul_right w).mul_right w)
  exact Canon.Knot.not_isUnknot_of_isTwoBridgeOfType (by omega) (Int.natAbs_odd.2 h3) hm hK

/-- The braids that keep every plat are the products of the moves. -/
theorem sideStabiliser_eq_moveGroup : sideStabiliser = moveGroup :=
  le_antisymm (fun _ hβ => mem_moveGroup_of_platAction (platAction_eq_zero hβ))
    moveGroup_le_sideStabiliser

/-- **The braids of four strands that keep every plat form the Hilden subgroup.** -/
theorem map_hildenSubgroup_eq : (Published3.Braid.hildenSubgroup 2).map
    (Bridge.Braid.groupEquiv 4).toMonoidHom = sideStabiliser := by
  let s : Fin (4 - 1) → _root_.Braid.BraidGroup 4 := _root_.Braid.BraidGroup.σ
  have h : ∀ i, Bridge.Braid.groupEquiv 4 (s i) = σ i := Bridge.Braid.groupEquiv_σ
  have h3 : Bridge.Braid.groupEquiv 4 (s 1 * s 0 ^ 2 * s 1) = σ 1 * σ 0 ^ 2 * σ 1 := by
    simp only [map_mul, map_pow, h]
  have h4 : Bridge.Braid.groupEquiv 4 (s 1 * s 0 * s 2 * s 1) = σ 1 * σ 0 * σ 2 * σ 1 := by
    simp only [map_mul, h]
  rw [sideStabiliser_eq_moveGroup]
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 ?_) ?_
  · rw [Published3.Braid.hildenSubgroup, Subgroup.closure_le]
    rintro g ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact Subgroup.subset_closure (.inl (h 0))
    · exact Subgroup.subset_closure (.inr (.inl h3))
    · obtain rfl : i = 0 := by omega
      exact Subgroup.subset_closure (.inr (.inr h4))
  · rw [moveGroup, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨_, Subgroup.subset_closure (.inl (.inl ⟨by norm_num, rfl⟩)), h 0⟩
    · exact ⟨_, Subgroup.subset_closure (.inl (.inr ⟨by norm_num, rfl⟩)), h3⟩
    · exact ⟨_, Subgroup.subset_closure (.inr ⟨0, by norm_num, rfl⟩), h4⟩

end Published3.Links.Hilden
