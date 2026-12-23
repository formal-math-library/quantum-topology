/-
A taut cut has the greatest Euler characteristic.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.HalfTurn
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.RaisedTurn

/-!
# A taut cut is as large as possible

A sheet in the class of a taut cut, with the same values on the edge, is made from it by a free
turn. Where the turn is not negative the turned sheet has no greater Euler characteristic than the
cut. Raised near the edge to its opposite, the turn does the same where it is not positive. What is
left is a collar.

## Main results

* `FurtherTheorems.ZeroSurgery.isTautCut_neg`
* `FurtherTheorems.ZeroSurgery.eulerCharacteristic_sheet_le_of_isTautCut`
-/

noncomputable section

open Set Metric Function Filter Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ ψ : N → ℂ}

omit [SigmaCompactSpace N] in
/-- With the parts of the edge exchanged a taut cut is a taut cut. -/
theorem isTautCut_neg (h : P.IsTautCut φ) : P.neg.IsTautCut (starRingEnd ℂ ∘ φ) where
  spheresBoundBalls := h.spheresBoundBalls
  rPlus_nonempty := by rw [Piece.rPlus_neg]; exact h.rMinus_nonempty
  rMinus_nonempty := by rw [Piece.rMinus_neg]; exact h.rPlus_nonempty
  isSheet := h.isSheet.neg
  sphereFree := by rw [Piece.sheet_neg]; exact h.sphereFree
  isConnected_compl := by rw [Piece.sheet_neg]; exact h.isConnected_compl
  hasNoBadLeaf := h.hasNoBadLeaf.neg
  eventually_taut := Piece.eventually_isTaut_neg h.isSheet h.eventually_taut

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
theorem hasTrivialCircle_neg {c : Set N} (h : P.neg.HasTrivialCircle c) : P.HasTrivialCircle c := by
  obtain ⟨f, hf, hfi, hfm, hfc⟩ := h
  rw [Piece.rPlus_neg, Piece.rMinus_neg] at hfm
  exact ⟨f, hf, hfi, hfm.symm, hfc⟩

/-- **A taut cut is as large as possible.**  A sheet without spheres in the class of a taut cut
without trivial rim circle, with the same values on the edge, has no greater Euler
characteristic. -/
theorem eulerCharacteristic_sheet_le_of_isTautCut (o : ManifoldOrientation (𝓡 3) N)
    (h : P.IsTautCut φ) (ht : ¬ P.HasTrivialCircle (P.rim φ)) (hψ : P.IsSheet ψ)
    (hfree : SphereFree (P.sheet ψ)) {v : N → ℝ} (hv : ContinuousOn v P.side)
    (hv0 : EqOn v 0 P.edge)
    (heq : ∀ x ∈ P.side, ψ x = φ x * (Circle.exp (2 * π * v x) : ℂ)) :
    eulerCharacteristic ↥(P.sheet ψ) ≤ eulerCharacteristic ↥(P.sheet φ) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation o
  have hφ := h.isSheet
  obtain ⟨c₁, hc₁, hraise⟩ := exists_isSheet_edgeRaise hφ
  obtain ⟨c₂, hc₂, hsurj⟩ := exists_surjective_edgeRaise hφ
  obtain ⟨c₃, hc₃, hcollar⟩ := exists_hasEulerChar_collar hφ
  obtain ⟨c₄, hc₄, hdisc⟩ := exists_forall_turn_disc hN (isTautCut_neg h) (h.isTaut hN o).neg
    fun h' => ht (by rw [← Piece.rim_neg]; exact hasTrivialCircle_neg h')
  obtain ⟨c₀, hc₀, hc01, hc02, hc03, hc04, hc05⟩ : ∃ c₀ > (0 : ℝ),
      c₀ ≤ c₁ ∧ c₀ ≤ c₂ ∧ c₀ ≤ c₃ ∧ c₀ ≤ c₄ ∧ c₀ ≤ 1 :=
    ⟨min (min c₁ c₂) (min (min c₃ c₄) 1), by positivity, by simp, by simp, by simp, by simp,
      by simp⟩
  obtain ⟨u, c, r₀, hc, hr₀, hu₀, hufree, hle⟩ :=
    exists_isFreeTurn hN h.spheresBoundBalls hφ hψ hfree hv hv0 heq hc₀
  obtain ⟨r, hr, hrr⟩ : ∃ r ∈ Ioo 0 c₀, r ≤ r₀ :=
    ⟨min r₀ (c₀ / 2), ⟨lt_min hr₀ (half_pos hc₀), (min_le_right _ _).trans_lt (half_lt_self hc₀)⟩,
      min_le_left _ _⟩
  have hu : IsFreeTurn P φ u c r := ⟨hu₀.contMDiff, hu₀.isSheet,
    fun x hx => hu₀.eq_neg x (hx.trans hrr), hu₀.crosses, hu₀.exists_rim_ne⟩
  have hI {a b x : ℝ} (h : x ∈ Ioo 0 a) (hab : a ≤ b) : x ∈ Ioo 0 b := ⟨h.1, h.2.trans_le hab⟩
  obtain ⟨hT', ⟨e⟩⟩ := hraise c (hI hc hc01) r (hI hr hc01) u hu
  obtain ⟨hcol, hcol'⟩ := hcollar c (hI hc hc03) r (hI hr hc03) u hu
  have hsu := hsurj c (hI hc hc05) r (hI hr hc02) u hu
  have hneg : ∀ x, P.height x ≤ r → u x < 0 := fun x hx => by linarith [hu.eq_neg x hx, hc.1]
  -- where the free turn is not negative
  obtain ⟨a, b, ha, hb, hab⟩ := exists_hasEulerChar_turn_nonneg_le hN hφ hu.contMDiff hu.isSheet
    hufree hu.crosses hr.1 hneg h.eventually_taut fun k hk => by
      filter_upwards [hu.eventually_not_mapsTo hN h (hI hc hc05) hr.1 hk] with δ hδ C hC D hD hDs
      exact ⟨fun h' => hδ C hC D hD hDs fun z hz => ⟨(h' hz).1.1, (h' hz).2⟩,
        fun h' => (hδ C hC D hD hDs fun z hz => ⟨(h' hz).1.1, (h' hz).2⟩).elim⟩
  -- where the raised one is not positive
  obtain ⟨a', b', ha', hb', hab'⟩ : ∃ a' b',
      HasEulerChar ↥(P.sheet (Sutured.turn φ (edgeRaise P u c r)) ∩
        {x | edgeRaise P u c r x ≤ 0}) a' ∧
      HasEulerChar ↥(P.sheet φ ∩ {x | edgeRaise P u c r x ≤ 0}) b' ∧ a' ≤ b' := by
    have hconj : Sutured.turn (starRingEnd ℂ ∘ φ) (fun x => -edgeRaise P u c r x) =
        starRingEnd ℂ ∘ Sutured.turn φ (edgeRaise P u c r) := conj_turn φ _
    have hsn : ∀ x ∈ P.neg.sheet (starRingEnd ℂ ∘ φ), ∀ k : ℤ, -edgeRaise P u c r x = k →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (((starRingEnd ℂ ∘ φ) y).im, -edgeRaise P u c r y)) x) := fun x hx k hk => by
      have h1 := hsu x (Piece.sheet_neg P φ ▸ hx) (-k) (by rw [Int.cast_neg, ← hk, neg_neg])
      exact Piece.surjective_mfderiv_clm_comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (fun p => ⟨-p, neg_neg p⟩) (((hφ.contMDiff_im.prodMk_space
          hu.contMDiff_edgeRaise) x).mdifferentiableAt (by simp)) h1
    have hlow : ∀ x, P.neg.height x ≤ r / 3 → -edgeRaise P u c r x < 0 := fun x hx => by
      have h1 : P.height x / r ≤ 1 / 3 := by
        rw [div_le_iff₀ hr.1]
        linarith [show P.height x ≤ r / 3 from hx]
      rw [hu.edgeRaise_eq (by linarith [show P.height x ≤ r / 3 from hx, hr.1]),
        Real.smoothTransition.one_of_one_le (by linarith)]
      linarith [hc.1]
    obtain ⟨a', b', ha', hb', hab'⟩ := exists_hasEulerChar_turn_nonneg_le (P := P.neg) hN hφ.neg
      hu.contMDiff_edgeRaise.neg (hconj ▸ hT'.neg)
      (by rw [hconj, Piece.sheet_neg]; exact hufree.of_homeomorph e) hsn (div_pos hr.1 three_pos)
      hlow (isTautCut_neg h).eventually_taut
      (hdisc c (hI hc hc04) r (hI hr hc04) _ hu.contMDiff_edgeRaise.neg (fun x hx => by
        rw [hu.edgeRaise_eq hx]
        show _ = c - 2 * c * Real.smoothTransition (2 - 3 * (P.height x / r))
        ring) hsn fun D hD h1 h2 h3 => by
          obtain ⟨z, hz, hne⟩ := hu.exists_rim_ne D hD (Piece.sheet_neg P φ ▸ h1) h2
          have h4 : r < P.height (D z) := h3 hz
          refine ⟨z, hz, fun k hk => hne (-k) ?_⟩
          rw [Int.cast_neg, ← hk, neg_neg, edgeRaise_eq_self hr.1 (by linarith [hr.1])])
    rw [hconj, Piece.sheet_neg] at ha'
    rw [Piece.sheet_neg] at hb'
    have h0 : {x | 0 ≤ -edgeRaise P u c r x} = {x | edgeRaise P u c r x ≤ 0} :=
      Set.ext fun x => (neg_nonneg : 0 ≤ -edgeRaise P u c r x ↔ _)
    exact ⟨a', b', h0 ▸ ha', h0 ▸ hb', hab'⟩
  have h1 := hu.hasEulerChar_sheet hc.1 hr.1 hφ (fun x hx h0 => surjective_mfderiv_swap_pair
    ((hu.contMDiff_edgeRaise x).mdifferentiableAt (by simp))
    ((hφ.contMDiff_im x).mdifferentiableAt (by simp)) (hsu x hx 0 (h0.trans Int.cast_zero.symm)))
    hcol hb' hb
  have h2 := hu.hasEulerChar_sheet (b := a) hc.1 hr.1 hT' (fun x hx h0 => by
    have h1 : φ x = 1 := by
      have h2 : Sutured.turn φ (edgeRaise P u c r) x = 1 := hx.2
      rwa [Sutured.turn, h0, mul_zero, Circle.exp_zero, Circle.coe_one, mul_one] at h2
    exact surjective_turn hφ.contMDiff hu.contMDiff_edgeRaise h1 (h0.trans Int.cast_zero.symm)
      (hsu x ⟨hx.1, h1⟩ 0 (h0.trans Int.cast_zero.symm))) hcol' ha' (by
    have h1 : P.sheet (Sutured.turn φ (edgeRaise P u c r)) ∩ {x | 0 ≤ u x} =
        P.sheet (Sutured.turn φ u) ∩ {x | 0 ≤ u x} := Set.ext fun x => by
      refine and_congr_left fun hx => ?_
      have h2 : r < P.height x := lt_of_not_ge fun h' => (hneg x h').not_ge hx
      show 0 ≤ P.height x ∧ _ = 1 ↔ 0 ≤ P.height x ∧ _ = 1
      rw [Sutured.turn, Sutured.turn, edgeRaise_eq_self hr.1 (by linarith [hr.1])]
    rwa [h1])
  rw [h1.eulerCharacteristic_eq]
  refine hle.trans ?_
  rw [eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv, h2.eulerCharacteristic_eq]
  exact add_le_add hab' hab

end FurtherTheorems.ZeroSurgery

end
