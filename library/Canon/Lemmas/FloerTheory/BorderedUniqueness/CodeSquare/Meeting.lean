/-
Two consecutive domains of index one with a common corner.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Symmetry

/-!
# A common corner makes a reflex end

When the two parts of a split share a corner in the middle generator, they lie on the two sides of
a circle there.  The shorter side ends at a reflex end at one of the outer generators; two sides
of equal length would close up to a periodic domain, which an admissible code does not have.

## Main statement

* `FloerTheory.BorderedUniqueness.CodeSquare.IsSplit.exists_reflex`: the reflex end.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {x y z : Finset (Fin m)} {D A B : Fin m × ZMod 4 → ℤ}

/-- An end on a lower circle with the quadrant opposite to it outside a domain. -/
structure IsCoreflex (hc : IsDartCode edge circ) (D : Fin m × ZMod 4 → ℤ) (q : Fin m × ZMod 4) :
    Prop where
  /-- The end is on a lower circle. -/
  colour_eq : endColour q = false
  /-- Its quadrant is inside. -/
  apply_self : D q = 1
  /-- The quadrant after it is inside. -/
  apply_rot : D ((codeMap hc).rot q) = 1
  /-- The opposite quadrant is outside. -/
  apply_rot_rot : D ((codeMap hc).rot ((codeMap hc).rot q)) = 0
  /-- The quadrant before it is inside. -/
  apply_rot_rot_rot : D ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot q))) = 1

variable (hN : IsNiceClosedCode edge circ P)

/-- Such an end is a reflex end with the numbering turned by a quarter. -/
theorem IsCoreflex.rotate {q : Fin m × ZMod 4} (hq : IsCoreflex hN.dart D q) :
    IsReflex (isNiceClosedCode_rotate hN).dart (D ∘ turnCorner) q := by
  obtain ⟨p, j⟩ := q
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  simp only [codeMap_rot, add_assoc] at h3 h4 h5
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  all_goals simp only [codeMap_rot, comp_apply, turnCorner, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.coe_addRight, add_assoc]
  · rwa [show j + -1 = j + (1 + (1 + 1)) from
      (by decide : ∀ j : ZMod 4, j + -1 = j + (1 + (1 + 1))) j]
  · rwa [show j + (1 + -1) = j by ring]
  · rwa [show j + (1 + (1 + -1)) = j + 1 by ring]
  · rwa [show j + (1 + (1 + (1 + -1))) = j + (1 + 1) by ring]

/-- A reflex end of the code with the numbering turned over is one of the code. -/
theorem IsReflex.of_reflect {h : Fin m × ZMod 4}
    (hR : IsReflex (isNiceClosedCode_reflect hN).dart (D ∘ flipCorner) h) :
    IsReflex hN.dart D (h.1, 2 - h.2) := by
  obtain ⟨p, j⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hR
  simp only [codeMap_rot, comp_apply, flipCorner, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.neg_apply, add_assoc] at h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : ∀ j : ZMod 4, decide (j = 1 ∨ j = 3) = false →
        decide (2 - j = 1 ∨ 2 - j = 3) = false := by decide
    exact this j h1
  all_goals simp only [codeMap_rot, add_assoc]
  · rwa [show 2 - j = -(j + (1 + 1)) from
      (by decide : ∀ j : ZMod 4, 2 - j = -(j + (1 + 1))) j]
  · rwa [show 2 - j + 1 = -(j + 1) from (by decide : ∀ j : ZMod 4, 2 - j + 1 = -(j + 1)) j]
  · rwa [show 2 - j + (1 + 1) = -j from (by decide : ∀ j : ZMod 4, 2 - j + (1 + 1) = -j) j]
  · rwa [show 2 - j + (1 + (1 + 1)) = -(j + (1 + (1 + 1))) from
      (by decide : ∀ j : ZMod 4, 2 - j + (1 + (1 + 1)) = -(j + (1 + (1 + 1)))) j]

/-- The same for the other kind of end. -/
theorem IsCoreflex.of_reflect {q : Fin m × ZMod 4}
    (hq : IsCoreflex (isNiceClosedCode_reflect hN).dart (D ∘ flipCorner) q) :
    IsCoreflex hN.dart D (flipCorner q) := by
  obtain ⟨p, j⟩ := q
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  simp only [codeMap_rot, comp_apply, flipCorner, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.neg_apply, add_assoc] at h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : ∀ j : ZMod 4, decide (j = 1 ∨ j = 3) = false →
        decide (-j = 1 ∨ -j = 3) = false := by decide
    exact this j h1
  all_goals simp only [codeMap_rot, flipCorner, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.neg_apply, add_assoc]
  · exact h2
  · rwa [show -j + 1 = -(j + (1 + (1 + 1))) from
      (by decide : ∀ j : ZMod 4, -j + 1 = -(j + (1 + (1 + 1)))) j]
  · rwa [show -j + (1 + 1) = -(j + (1 + 1)) from
      (by decide : ∀ j : ZMod 4, -j + (1 + 1) = -(j + (1 + 1))) j]
  · rwa [show -j + (1 + (1 + 1)) = -(j + 1) from
      (by decide : ∀ j : ZMod 4, -j + (1 + (1 + 1)) = -(j + 1)) j]

/-- **Two developments on the two sides of a side of equal length close up.** -/
theorem alternation_add_eq_zero {hc : IsDartCode edge circ} {h : Fin m × ZMod 4}
    {L n μ L' μ' : ℕ} (hh : endColour h = false) (hy : IsGenerator circ y)
    (T : Tile hc A h L n μ)
    (T' : Tile hc B ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' n μ')
    (hA : HeegaardFloer.IsDomain edge P A x y) (hB : HeegaardFloer.IsDomain edge P B y z)
    (p : Fin m) : alternation A p + alternation B p = 0 := by
  set g₀ := (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n)) with hg₀
  have hn := T.height_pos
  have hL := T.width_pos
  have hL' := T'.width_pos
  have hg : endColour g₀ = false := by
    show (codeMap hc).colour _ = false
    simp only [hg₀, DartMap.colour_rot, Bool.not_not, DartMap.colour_pos]
    exact hh
  have left : ∀ t ≤ n, vert hc g₀ 0 t = vert hc h 0 (n - t) := fun t ht => by
    rw [vert, hg₀, pos_seam _ _ _ t ht]
    rfl
  have lr : vert hc g₀ 0 n = vert hc h 0 0 := by rw [left n le_rfl, Nat.sub_self]
  have lc : vert hc g₀ 0 0 = vert hc h 0 n := by rw [left 0 (Nat.zero_le n), Nat.sub_zero]
  have he : vert hc g₀ L' n = vert hc h L 0 := by
    refine eq_of_circ_eq hy (s := false) ((T.corners hh hA _).2.2 (Or.inl rfl)).1
      ((T'.corners hg hB _).1.2 (Or.inr rfl)).1 ?_
    rw [circ_row hc hg T'.commutes le_rfl le_rfl, lr,
      circ_row hc hh T.commutes le_rfl (Nat.zero_le n)]
  have eA : (μ : ℤ) * alternation A p = alternation (box (codeMap hc) h 0 L 0 n) p := by
    simp only [alternation, T.box_eq]
    ring
  have eB : (μ' : ℤ) * alternation B p = alternation (box (codeMap hc) g₀ 0 L' 0 n) p := by
    simp only [alternation, T'.box_eq]
    ring
  rw [alternation_box hc hh (Nat.zero_le L) (Nat.zero_le n)] at eA
  rw [alternation_box hc hg (Nat.zero_le L') (Nat.zero_le n), lr, lc, he] at eB
  rcases T.times with hμ | hμ <;> rcases T'.times with hμ' | hμ'
  · subst hμ hμ'
    suffices hx2 : vert hc g₀ L' 0 = vert hc h L n by
      rw [hx2] at eB
      push_cast at eA eB
      linarith
    rcases (atVertex_iff hc ((codeMap hc).pos h L 0) ((codeMap hc).pos g₀ L' n)).2 he with
      q | q | q | q
    · exfalso
      have top : ∀ i, i ≤ L → i ≤ L' →
          (codeMap hc).pos g₀ (L' - i) n = (codeMap hc).pos h (L - i) 0 := by
        intro i hi hi'
        induction i with
        | zero => simpa using q
        | succ i ih =>
          apply (codeMap hc).east.injective
          rw [T'.commutes _ (by omega) n le_rfl, T.commutes _ (by omega) 0 (Nat.zero_le n),
            show L' - (i + 1) + 1 = L' - i by omega, show L - (i + 1) + 1 = L - i by omega,
            ih (by omega) (by omega)]
      have hseam : (codeMap hc).pos g₀ 0 n = (codeMap hc).rot ((codeMap hc).rot h) := by
        rw [hg₀, pos_seam _ _ _ n le_rfl, Nat.sub_self, DartMap.pos_zero]
      rcases lt_trichotomy L L' with w | w | w
      · have e := congrArg Prod.fst (top L le_rfl w.le)
        rw [Nat.sub_self, DartMap.pos_zero] at e
        rcases T'.vert_eq (L' - L) 0 n n (Nat.sub_le _ _) (Nat.zero_le _) le_rfl le_rfl
          (e.trans lr.symm) with v | v <;> omega
      · have e := top L le_rfl w.le
        rw [← w, Nat.sub_self, hseam, DartMap.pos_zero] at e
        exact (codeMap hc).rot_rot_ne h e
      · have e := congrArg Prod.fst (top L' w.le le_rfl)
        rw [Nat.sub_self] at e
        rcases T.vert_eq (L - L') 0 0 0 (Nat.sub_le _ _) (Nat.zero_le _) (Nat.zero_le n)
          (Nat.zero_le n) (e.symm.trans lr) with v | v <;> omega
    · have := congrArg (codeMap hc).colour q
      simp [hg₀, DartMap.colour_rot, DartMap.colour_pos] at this
    · have right : ∀ s ≤ n, (codeMap hc).pos g₀ L' (n - s) =
          (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h L s)) := by
        intro s hs
        induction s with
        | zero => simpa using q
        | succ s ih =>
          obtain ⟨r, hr⟩ : ∃ r, n - s = r + 1 := ⟨n - s - 1, by omega⟩
          have e := ih (by omega)
          rw [hr, DartMap.pos_succ_right] at e
          rw [show n - (s + 1) = r by omega, DartMap.pos_succ_right]
          exact (codeMap hc).north.injective (e.trans (north_rot_rot _).symm)
      have e := congrArg Prod.fst (right n le_rfl)
      rwa [Nat.sub_self] at e
    · have := congrArg (codeMap hc).colour q
      simp [hg₀, DartMap.colour_rot, DartMap.colour_pos] at this
  · exfalso
    subst hμ hμ'
    have e := T'.half rfl 0 0 (Nat.zero_le L') (Nat.zero_le n)
    rw [Nat.sub_zero, Nat.sub_zero] at e
    have e' : vert hc h L 0 = vert hc h 0 n := by rw [← he, ← lc, vert, e]; rfl
    rcases T.vert_eq _ _ _ _ le_rfl (Nat.zero_le L) (Nat.zero_le n) le_rfl e' with v | v <;> omega
  · exfalso
    subst hμ hμ'
    have e := T.half rfl 0 n (Nat.zero_le L) le_rfl
    rw [Nat.sub_zero, Nat.sub_self] at e
    have e' : vert hc g₀ L' n = vert hc g₀ 0 0 := by rw [he, lc, vert, e]; rfl
    rcases T'.vert_eq _ _ _ _ le_rfl (Nat.zero_le L') le_rfl (Nat.zero_le n) e' with v | v <;> omega
  · subst hμ hμ'
    have h₁ := T.half rfl 0 0 (Nat.zero_le L) (Nat.zero_le n)
    have h₂ := T.half rfl 0 n (Nat.zero_le L) le_rfl
    have h₃ := T'.half rfl 0 n (Nat.zero_le L') le_rfl
    rw [Nat.sub_zero, Nat.sub_zero] at h₁
    rw [Nat.sub_zero, Nat.sub_self] at h₂ h₃
    have f₁ : vert hc h L n = vert hc h 0 0 := by rw [vert, h₁]; rfl
    have f₂ : vert hc h L 0 = vert hc h 0 n := by rw [vert, h₂]; rfl
    have f₃ : vert hc g₀ L' 0 = vert hc h 0 0 := by rw [← lr, vert, h₃]; rfl
    rw [f₁, f₂] at eA
    rw [f₂, f₃] at eB
    omega

include hN in
/-- A common corner with the first part on the side of the turned end. -/
theorem IsSplit.exists_reflex_of_apply_rot (hx : IsGenerator circ x) (hz : IsGenerator circ z)
    (hS : IsSplit hN.dart P x z D y A B) {k : Fin m × ZMod 4} (hky : k.1 ∈ y) (hkx : k.1 ∉ x)
    (hkz : k.1 ∉ z) (hk : endColour k = false) (hB : B k = 1)
    (hA : A ((codeMap hN.dart).rot k) ≠ 0) :
    ∃ h, IsReflex hN.dart D h ∨ IsCoreflex hN.dart D h := by
  obtain ⟨a, b, μ, T₀⟩ := exists_tile hN hx hS.generator hS.first
    (k := (codeMap hN.dart).rot k) (fun w => hkx (w.2 hky)) hA
  obtain ⟨L', n', μ', T'⟩ := exists_tile hN hS.generator hz hS.second (k := k)
    (fun w => hkz (w.1 hky)) (by rw [hB]; norm_num)
  have T := T₀.quarter
  set h := (codeMap hN.dart).rot ((codeMap hN.dart).pos ((codeMap hN.dart).rot k) a 0) with hh₀
  have hh : endColour h = false := by
    show (codeMap hN.dart).colour h = false
    simp only [hh₀, DartMap.colour_rot, DartMap.colour_pos, Bool.not_not]
    exact hk
  have hk' : k = (codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 a)) := by
    rw [hh₀, pos_quarter T₀.commutes (Nat.zero_le b) le_rfl, Nat.sub_self, DartMap.pos_zero,
      (codeMap hN.dart).rot_four]
  rw [hk'] at T'
  have hD := congrFun hS.add_eq
  simp only [Pi.add_apply] at hD
  have hb := T.width_pos
  have ha := T.height_pos
  have hn' := T'.height_pos
  have hL' := T'.width_pos
  rcases lt_trichotomy a n' with hlt | heq | hgt
  · obtain ⟨w0, w1, w2, w3⟩ := T'.values 0 a (Nat.zero_le L') hlt.le
    obtain ⟨v0, v1, v2, v3⟩ := T.values 0 0 (Nat.zero_le b) (Nat.zero_le a)
    rw [pos_seam _ _ _ a le_rfl, Nat.sub_self, DartMap.pos_zero] at w0 w1 w2 w3
    simp only [(codeMap hN.dart).rot_four] at w0 w1 w2 w3
    simp only [DartMap.pos_zero] at v0 v1 v2 v3
    refine ⟨h, Or.inl ⟨hh, ?_, ?_, ?_, ?_⟩⟩ <;> rw [← hD]
    · simp [v0, w2, hb, ha]
    · simp [v1, w3, hL', ha]
    · simp [v2, w0, hL', hlt]
    · simp [v3, w1]
  · subst heq
    exfalso
    have hper : HeegaardFloer.IsDomain edge P (A + B) ∅ ∅ := by
      refine ⟨fun d => ?_, fun d hd => ?_, fun p => ?_⟩
      · simp only [Pi.add_apply, hS.first.domain.1, hS.second.domain.1]
      · simp only [Pi.add_apply, hS.first.domain.2.1 d hd, hS.second.domain.2.1 d hd, add_zero]
      · have e := alternation_add_eq_zero hh hS.generator T T' hS.first.domain hS.second.domain p
        simp only [alternation, Pi.add_apply, notMem_empty, if_false, sub_zero] at e ⊢
        omega
    have := hN.admissible _ hper (fun d => add_nonneg (hS.first.nonneg d) (hS.second.nonneg d)) k
    have := hS.first.nonneg k
    simp only [Pi.add_apply] at *
    omega
  · obtain ⟨v0, v1, v2, v3⟩ := T.values 0 (a - n') (Nat.zero_le b) (Nat.sub_le a n')
    obtain ⟨w0, w1, w2, w3⟩ := T'.values 0 n' (Nat.zero_le L') le_rfl
    rw [pos_seam _ _ _ n' hgt.le] at w0 w1 w2 w3
    simp only [(codeMap hN.dart).rot_four] at w0 w1 w2 w3
    refine ⟨(codeMap hN.dart).pos h 0 (a - n'),
      Or.inr ⟨((codeMap hN.dart).colour_pos h 0 _).trans hh, ?_, ?_, ?_, ?_⟩⟩ <;> rw [← hD]
    · simp [v0, w2, hb, show a - n' < a by omega]
    · simp [v1, w3, hL', hn']
    · simp [v2, w0]
    · simp [v3, w1, hb, show 0 < a - n' by omega]

include hN in
/-- **A common corner in the middle makes a reflex end of one of the two kinds.** -/
theorem IsSplit.exists_reflex (hx : IsGenerator circ x) (hz : IsGenerator circ z)
    (hS : IsSplit hN.dart P x z D y A B) {p : Fin m} (hpy : p ∈ y) (hpx : p ∉ x) (hpz : p ∉ z) :
    ∃ h, IsReflex hN.dart D h ∨ IsCoreflex hN.dart D h := by
  set M := codeMap hN.dart with hM
  have eA := hS.first.domain.2.2 p
  have eB := hS.second.domain.2.2 p
  simp only [hpy, hpx, hpz, if_true, if_false] at eA eB
  obtain ⟨k, hkp, hk, hB⟩ : ∃ k, k.1 = p ∧ endColour k = false ∧ B k ≠ 0 := by
    by_cases h0 : B (p, 0) = 0
    · refine ⟨(p, 2), rfl, show decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) = false by decide,
        fun h2 => ?_⟩
      have := hS.second.nonneg (p, 1)
      have := hS.second.nonneg (p, 3)
      omega
    · exact ⟨(p, 0), rfl, show decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) = false by decide, h0⟩
  have hB1 : B k = 1 := (hS.second.tip hN hS.generator hz
    (k := k) (fun w => hpz (hkp ▸ w.1 (hkp.symm ▸ hpy))) hB).1
  subst hkp
  have eA' := alternation_eq hN.dart A hk
  simp only [alternation] at eA'
  by_cases hr : A (M.rot k) = 0
  swap
  · exact hS.exists_reflex_of_apply_rot hN hx hz hpy hpx hpz hk hB1 hr
  have h3 : A (M.rot (M.rot (M.rot k))) ≠ 0 := by
    intro h3
    rw [eA'] at eA
    simp only [← hM] at eA
    have := hS.first.nonneg k
    have := hS.first.nonneg (M.rot (M.rot k))
    omega
  have hN' := isNiceClosedCode_reflect hN
  have hf : flipCorner (flipCorner k) = k := Prod.ext rfl (neg_neg k.2)
  have hcol : endColour (flipCorner k) = false :=
    (by decide : ∀ j : ZMod 4, decide (j = 1 ∨ j = 3) = false → decide (-j = 1 ∨ -j = 3) = false)
      k.2 hk
  have he : flipCorner ((codeMap hN'.dart).rot (flipCorner k)) = M.rot (M.rot (M.rot k)) :=
    Prod.ext rfl ((by decide : ∀ j : ZMod 4, -(-j + 1) = j + 1 + 1 + 1) k.2)
  obtain ⟨h, hh⟩ := (hS.reflect hN).exists_reflex_of_apply_rot hN' (isGenerator_swapCirc.2 hx)
    (isGenerator_swapCirc.2 hz) (k := flipCorner k) hpy hpx hpz hcol
    ((congrArg B hf).trans hB1) (fun e => h3 ((congrArg A he).symm.trans e))
  rcases hh with w | w
  · exact ⟨_, Or.inl (w.of_reflect hN)⟩
  · exact ⟨_, Or.inr (w.of_reflect hN)⟩

end FloerTheory.BorderedUniqueness.CodeSquare
