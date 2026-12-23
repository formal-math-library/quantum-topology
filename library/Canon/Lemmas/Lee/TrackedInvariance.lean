/-
Lee homology along tracked chains of Reidemeister moves.
-/
import Canon.Lemmas.Lee.LabelPattern
import Canon.Lemmas.Lee.TrackedMove
import Canon.Lemmas.Lee.LoopPermutation
import Canon.Lemmas.Lee.Oriented
import Canon.Lemmas.Lee.Conjugation

/-!
# Lee homology along tracked chains of Reidemeister moves

Two planar labelled codes joined by a tracked chain of relabellings and Reidemeister moves
(`Diagram.PD.TrackedChain`) have isomorphic Lee homologies, by an isomorphism that respects the
filtrations and sends every canonical class to a nonzero multiple of a canonical class,
compatibly with the bijection of the components given by the labels; it can be chosen to send
a given canonical class on the oriented state of the first code to a nonzero multiple of a given
canonical class on the oriented state of the second
(`KhovanovB.exists_isMonomialAlong_of_trackedChain`).  Every step carries some canonical class on
the oriented state to one on the oriented state
(`KhovanovB.exists_isMonomialAlong_of_isTrackedStep`), and two canonical classes on the same state
differ by a filtered automorphism (`Khovanov.exists_linearEquiv_leeCanonical_of_state_eq`).
-/

namespace KhovanovB

open Diagram Diagram.PD

variable {ι : Type*} {X Y : LabelledCode ι}

/-- **One tracked step.**  A filtered isomorphism that is monomial along the bijection of the
components given by the labels and sends some canonical class on the oriented state of the first
code to a nonzero multiple of a canonical class on the oriented state of the second. -/
theorem exists_isMonomialAlong_of_isTrackedStep (h : IsTrackedStep X Y) :
    ∃ (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code)
      (γ : X.code.Component ≃ Y.code.Component),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ C, Y.label (γ C) = X.label C) ∧ IsMonomialAlong h.1 h.2.1 Φ.toLinearMap γ ∧
      ∃ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}) (c : ℚ),
        x.1.state = X.code.orientedState X.orient ∧ y.1.state = Y.code.orientedState Y.orient ∧
          c ≠ 0 ∧ Φ (leeCanonical h.1 x) = c • leeCanonical h.2.1 y := by
  obtain ⟨hX, hY, hr, hiso | ⟨τ, hm | hm⟩⟩ := h
  · obtain ⟨Φ, φ, S, hfilt, hΦ, hdart, hloop, hor⟩ :=
      exists_intertwines_of_isoTracking hX hY hiso
    exact exists_isMonomialAlong_label_of_intertwines hX hY hr Φ φ S hfilt hΦ hdart hloop
      (fun σ => exists_intertwines_of_loopPerm hX X.orient σ) hor
  · obtain ⟨Φ, φ, S, hfilt, hΦ, hdart, hloop, hor⟩ :=
      exists_intertwines_of_isTrackedMove hX hY hm
    exact exists_isMonomialAlong_label_of_intertwines hX hY hr Φ φ S hfilt hΦ hdart hloop
      (fun σ => exists_intertwines_of_loopPerm hX X.orient σ) hor
  · obtain ⟨Φ, φ, S, hfilt, hΦ, hdart, hloop, hor⟩ :=
      exists_intertwines_of_isTrackedMove hY hX hm
    obtain ⟨Φ', γ, hfilt', hγ, hmono, y, x, c, hy, hx, hc, hΦ'⟩ :=
      exists_isMonomialAlong_label_of_intertwines hY hX hr.symm Φ φ S hfilt hΦ hdart hloop
        (fun σ => exists_intertwines_of_loopPerm hY Y.orient σ) hor
    refine ⟨Φ'.symm, γ.symm, fun n v => ?_, fun C => ?_, hmono.symm, x, y, c⁻¹, hx, hy,
      inv_ne_zero hc, ?_⟩
    · rw [hfilt' n (Φ'.symm v), LinearEquiv.apply_symm_apply]
    · rw [← hγ (γ.symm C), Equiv.apply_symm_apply]
    · rw [LinearEquiv.symm_apply_eq, map_smul, hΦ', smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Tracked chains.**  Two planar labelled codes joined by a tracked chain have isomorphic Lee
homologies, by a filtered isomorphism that is monomial along the bijection of the components
given by the labels; for any two alternating enhanced states on the oriented states of the two
codes, the isomorphism can be chosen to send the canonical class of the first to a nonzero
multiple of the canonical class of the second. -/
theorem exists_isMonomialAlong_of_trackedChain (h : TrackedChain X Y) (hX : X.code.IsPlanar)
    (hY : Y.code.IsPlanar) (x : {x : EnhancedState X.code // x.IsAlternating})
    (y : {y : EnhancedState Y.code // y.IsAlternating})
    (hx : x.1.state = X.code.orientedState X.orient)
    (hy : y.1.state = Y.code.orientedState Y.orient) :
    ∃ (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code)
      (γ : X.code.Component ≃ Y.code.Component),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ C, Y.label (γ C) = X.label C) ∧ IsMonomialAlong hX hY Φ.toLinearMap γ ∧
      ∃ c : ℚ, c ≠ 0 ∧ Φ (leeCanonical hX x) = c • leeCanonical hY y := by
  induction h with
  | refl =>
    obtain ⟨T, hT, hmono, c, hc, hTx⟩ :=
      exists_linearEquiv_leeCanonical_of_state_eq hX x y (hx.trans hy.symm)
    exact ⟨T, Equiv.refl _, hT X.orient, fun _ => rfl, hmono, c, hc, hTx⟩
  | @tail Z W _ hstep ih =>
    obtain ⟨Φ', γ', hfilt', hγ', hmono', z, y', c', hz, hy', hc', hΦ'⟩ :=
      exists_isMonomialAlong_of_isTrackedStep hstep
    obtain ⟨Φ, γ, hfilt, hγ, hmono, c, hc, hΦ⟩ := ih hstep.1 z hz
    obtain ⟨T, hT, hmonoT, cT, hcT, hTy⟩ :=
      exists_linearEquiv_leeCanonical_of_state_eq hY y' y (hy'.trans hy.symm)
    refine ⟨(Φ.trans Φ').trans T, (γ.trans γ').trans (Equiv.refl _),
      fun n v => ((hfilt n v).trans (hfilt' n (Φ v))).trans (hT W.orient n (Φ' (Φ v))),
      fun C => (hγ' (γ C)).trans (hγ C), (hmono.comp hmono').comp hmonoT, c * c' * cT,
      mul_ne_zero (mul_ne_zero hc hc') hcT, ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hΦ, map_smul, hΦ', map_smul, map_smul,
      hTy, smul_smul, smul_smul]

/-- **The map of a tracked chain has an exact pattern for the labels**, and a nonzero entry at
some alternating enhanced states on the oriented states of the two codes. -/
theorem exists_isExactPattern_of_trackedChain (h : TrackedChain X Y) (hX : X.code.IsPlanar)
    (hY : Y.code.IsPlanar) :
    ∃ Φ : LeeHomology X.code →ₗ[ℚ] LeeHomology Y.code,
      (∀ n v, v ∈ leeFiltration X.code X.orient n → Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      IsExactPattern hX hY Φ (fun C C' => X.label C = Y.label C') ∧
      ∃ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        x.1.state = X.code.orientedState X.orient ∧ y.1.state = Y.code.orientedState Y.orient ∧
          leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_isAlternating_orientedState hX X.orient
  obtain ⟨y, hy⟩ := exists_isAlternating_orientedState hY Y.orient
  obtain ⟨Φ, γ, hfilt, hγ, hmono, c, hc, hΦ⟩ :=
    exists_isMonomialAlong_of_trackedChain h hX hY x y hx hy
  refine ⟨Φ.toLinearMap, fun n v hv => (hfilt n v).1 hv,
    hmono.isExactPattern.congr fun C C' => ?_, x, y, hx, hy, ?_⟩
  · constructor
    · rintro rfl
      exact (hγ C).symm
    · intro hCC
      exact Y.label_injective (hCC.symm.trans (hγ C).symm)
  · rw [LinearEquiv.coe_coe, hΦ, map_smul, leeCoordEquiv_leeCanonical, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one]
    exact hc

end KhovanovB
