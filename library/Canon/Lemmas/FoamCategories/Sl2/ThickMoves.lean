/-
The moves of ladders with rungs labelled two, as isomorphisms of degree zero.
-/
import Canon.Lemmas.FoamCategories.Sl2.EndBottom
import Canon.Lemmas.FoamCategories.Sl2.MoveIsos
import Canon.Lemmas.FoamCategories.Sl2.RigidLadders

/-!
# Moves with rungs labelled `2`

Two equal thin rungs are the sum of the shifts of one rung labelled `2`. As thin rungs are rigid,
a rung labelled `2` next to an opposite thin rung is one thin rung and two opposite rungs
labelled `2` are none, by isomorphisms of degree zero.

## Main results

* `FoamCat.Sl2.rigid_nil`, `FoamCat.Sl2.splitsTwo_double`, `FoamCat.Sl2.rigid_single`.
* `FoamCat.Sl2.ladderIso_lowerThin`, `FoamCat.Sl2.ladderIso_raiseThin`,
  `FoamCat.Sl2.ladderIso_cancelThick`.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m]

/-- Two equal thin rungs are the sum of the shifts of the rung labelled `2`. -/
theorem splitsTwo_double (x : Option (Labels m)) (a : Step m) :
    SplitsTwo x [.single a, .single a] [.double a] := by
  set S := foamCell x [] (.split a) []
  set M := foamCell x [] (.merge a) []
  set Y := foamCell x [.single a] (.rungDot a) []
  set X := foamCell x [] (.rungDot a) [.single a]
  set s : ℤ := (a.1 : ℤ)
  have hss : s * s = 1 := Int.units_coe_mul_self a.1
  have hS : S ∈ cellsDeg x [.double a] [.single a, .single a] (-1) :=
    foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
  have hM : M ∈ cellsDeg x [.single a, .single a] [.double a] (-1) :=
    foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
  have hY : Y ∈ cellsDeg x [.single a, .single a] [.single a, .single a] 2 :=
    foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
  have hX : X ∈ cellsDeg x [.single a, .single a] [.single a, .single a] 2 :=
    foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
  have hSM : S * M ∈ foamIdeal x [.double a] [.double a] :=
    FoamRelations.split_merge a
  have hSYM : S * Y * M - s • 1 ∈ foamIdeal x [.double a] [.double a] :=
    FoamRelations.split_dot_merge a
  have hneck : Y * (M * S) - M * S * X - s • 1 ∈
      foamIdeal x [.single a, .single a] [.single a, .single a] :=
    FoamRelations.neck_rungs a
  have hp : Y * M ∈ cellsDeg x [.single a, .single a] [.double a] 1 :=
    cellsDeg_of_eq (mul_mem_cellsDeg hY hM) (by norm_num)
  have hq : s • S ∈ cellsDeg x [.double a] [.single a, .single a] (-1) :=
    Submodule.smul_mem _ s hS
  have hq' : -(s • (S * X)) ∈ cellsDeg x [.double a] [.single a, .single a] 1 :=
    neg_mem (Submodule.smul_mem _ s (cellsDeg_of_eq (mul_mem_cellsDeg hS hX) (by norm_num)))
  have e1 : s • S * (Y * M) - 1 ∈ foamIdeal x [.double a] [.double a] := by
    rw [smul_mul_assoc, ← mul_assoc]
    exact smul_sub_one_mem hss hSYM
  have e3 : s • S * M ∈ foamIdeal x [.double a] [.double a] := by
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ s hSM
  have e5 : Y * M * (s • S) + M * -(s • (S * X)) - 1 ∈
      foamIdeal x [.single a, .single a] [.single a, .single a] := by
    have e : Y * M * (s • S) + M * -(s • (S * X)) = s • (Y * (M * S) - M * S * X) := by
      simp only [mul_smul_comm, mul_neg, mul_assoc, sub_eq_add_neg, smul_add, smul_neg]
    rw [e]
    exact smul_sub_one_mem hss hneck
  have e2 : -(s • (S * X)) * M - 1 ∈ foamIdeal x [.double a] [.double a] := by
    have key : ∀ q q' : Cell m, q' * M - 1 =
        q * Y * (Y * M * q + M * q' - 1) * M - (q * (Y * M) - 1) * (q' * M) -
          q * Y * (Y * M) * (q * M) + (q * (Y * M) - 1) := fun q q' => by noncomm_ring
    rw [key (s • S)]
    exact add_mem (sub_mem (sub_mem
      (mul_mem_ideal_of_mem_cells
        (mul_mem_ideal_of_mem_cells' (mul_mem_cells hq.1 hY.1) e5) hM.1)
      (mul_mem_ideal_of_mem_cells e1 (mul_mem_cells hq'.1 hM.1)))
      (mul_mem_ideal_of_mem_cells' (mul_mem_cells (mul_mem_cells hq.1 hY.1) hp.1) e3)) e1
  have e4 : -(s • (S * X)) * (Y * M) ∈ foamIdeal x [.double a] [.double a] := by
    have key : ∀ q q' p : Cell m, q' * p = q' * (p * q + M * q' - 1) * p -
        q' * p * (q * p - 1) - (q' * M - 1) * (q' * p) := fun q q' p => by noncomm_ring
    rw [key (s • S)]
    exact sub_mem (sub_mem
      (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hq'.1 e5) hp.1)
      (mul_mem_ideal_of_mem_cells' (mul_mem_cells hq'.1 hp.1) e1))
      (mul_mem_ideal_of_mem_cells e2 (mul_mem_cells hq'.1 hp.1))
  exact ⟨Y * M, hp, s • S, hq, M, hM, -(s • (S * X)), hq', e1, e2, e3, e4, e5⟩

/-- **Trivial ladders are rigid.** -/
theorem rigid_nil (x : Option (Labels m)) : Rigid x [] :=
  rigid_nil_of_bottom fun _ => bottom_of_mem_foamCells

variable {a : Step m} {ℓ : Labels m}

omit [FoamRelations m] in
/-- The labels at the two uprights bound those that let a thin rung act. -/
theorem exists_act_single (hs : 1 ≤ (ℓ a.source : ℕ)) (ht : (ℓ a.target : ℕ) ≤ 1) :
    ∃ ℓ', (Rung.single a).act (some ℓ) = some ℓ' := by
  refine Option.isSome_iff_exists.1 ?_
  rw [Rung.act, dif_pos ⟨hs, by simp only [Rung.step, Rung.label]; omega⟩]
  rfl

/-- **Thin rungs are rigid.** -/
theorem rigid_single {ℓ' : Labels m} (h : (Rung.single a).act (some ℓ) = some ℓ') :
    Rigid (some ℓ) [.single a] := by
  obtain ⟨e1, e2⟩ := act_single_data h
  have hb : (ℓ a.source : ℕ) ≤ 2 ∧ (ℓ' a.target : ℕ) ≤ 2 :=
    ⟨by have := (ℓ a.source).isLt; omega, by have := (ℓ' a.target).isLt; omega⟩
  have hy : wordAct Rung.act [] (some ℓ) = some ℓ := rfl
  by_cases htube : (ℓ a.source : ℕ) = ℓ a.target + 1
  · have hi : LadderIso (some ℓ) [.single a.reverse, .single a] [] := by
      have := ladderIso_tube (a := a.reverse) (ℓ := ℓ)
        (by rw [a.target_reverse, a.source_reverse]; exact htube)
      rwa [Step.reverse_reverse] at this
    have hR := rigid_nil (some ℓ)
    have hd : unitShift a ℓ = 0 := by rw [unitShift]; omega
    refine ⟨(Cyclic.cons hy ?_).endScalar, fun d hd0 => (vanishes_cons_iff hy).2 ?_⟩
    · exact ((hR.1.cyclic).of_iso (LadderIso.refl _ _) hi).of_eq (by omega)
    · exact (hR.2 _ (by omega)).of_iso (LadderIso.refl _ _) hi
  by_cases hcirc : (ℓ a.source : ℕ) = 2
  · have hsp : SplitsTwo (some ℓ) [.single a.reverse, .single a] [] := by
      have := splitsTwo_circle (a := a.reverse) (ℓ := ℓ)
        (by rw [a.source_reverse]; exact Fin.ext (by simp; omega))
        (by rw [a.target_reverse]; exact Fin.ext (by simpa using hcirc))
      rwa [Step.reverse_reverse] at this
    have hR := rigid_nil (some ℓ)
    have hd : unitShift a ℓ = -1 := by rw [unitShift]; omega
    refine ⟨(Cyclic.cons hy ?_).endScalar, fun d hd0 => (vanishes_cons_iff hy).2 ?_⟩
    · exact hsp.cyclic_to (hR.1.cyclic.of_eq (by omega)) (hR.2 _ (by omega))
    · exact hsp.vanishes_to (hR.2 _ (by omega)) (hR.2 _ (by omega))
  have hsp : SplitsTwo (some ℓ') [.single a, .single a.reverse] [] :=
    splitsTwo_circle (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
  have hR := rigid_nil (some ℓ')
  have hd : unitShift a ℓ = 1 := by rw [unitShift]; omega
  refine ⟨(Cyclic.concat (u := []) h ?_).endScalar, fun d hd0 =>
    (vanishes_concat_iff (u := []) h).2 ?_⟩
  · exact hsp.cyclic_to (hR.1.cyclic.of_eq (by omega)) (hR.2 _ (by omega))
  · exact hsp.vanishes_to (hR.2 _ (by omega)) (hR.2 _ (by omega))

/-- Over labels `0` and `2`, a thin rung above a rung labelled `2` is one thin rung. -/
theorem ladderIso_lowerThin (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    LadderIso (some ℓ) [.single a, .double a.reverse] [.single a.reverse] := by
  obtain ⟨ν, hν⟩ := exists_act_single (a := a.reverse) (ℓ := ℓ)
    (by rw [a.source_reverse, ht]; decide) (by rw [a.target_reverse, hs]; decide)
  obtain ⟨f1, f2⟩ := act_single_data hν
  rw [a.source_reverse, ht] at f1
  rw [a.target_reverse, hs] at f2
  refine (rigid_single hν).ladderIso_of_splitsTwo
    (T := [.single a, .single a.reverse, .single a.reverse]) ?_ ?_
  · exact (splitsTwo_double (some ℓ) a.reverse).whisk_left [.single a]
  · have hsq : LadderIso (some ν) [.single a, .single a.reverse] [.single a.reverse, .single a] :=
      ladderIso_square a (Fin.ext (by simp at f2 ⊢; omega)) (Fin.ext (by simp at f1 ⊢; omega))
    have hy : wordAct Rung.act [.single a.reverse] (some ℓ) = some ν := hν
    have h0 := hsq.whisk_right (x := some ℓ) [.single a.reverse] hy
    have h1 : LadderIso (some ℓ) [.single a, .single a.reverse, .single a.reverse]
        [.single a.reverse, .single a, .single a.reverse] := h0
    have h2 : SplitsTwo (some ℓ) [.single a.reverse, .single a, .single a.reverse]
        [.single a.reverse] :=
      (splitsTwo_circle hs ht).whisk_left [.single a.reverse]
    exact h2.of_iso h1 (LadderIso.refl _ _)

/-- Between uprights labelled `1`, a rung labelled `2` above a thin rung is one thin rung. -/
theorem ladderIso_raiseThin (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) :
    LadderIso (some ℓ) [.double a, .single a.reverse] [.single a] := by
  obtain ⟨ν, hν⟩ := exists_act_single (a := a) (ℓ := ℓ) (by rw [hs]; decide) (by rw [ht]; decide)
  obtain ⟨f1, f2⟩ := act_single_data hν
  rw [hs] at f1
  rw [ht] at f2
  refine (rigid_single hν).ladderIso_of_splitsTwo
    (T := [.single a, .single a, .single a.reverse]) ?_ ?_
  · have h3 := (splitsTwo_double (wordAct Rung.act [.single a.reverse] (some ℓ)) a).whisk_right
      (x := some ℓ) [.single a.reverse] rfl
    exact h3
  · have h1 : LadderIso (some ℓ) [.single a, .single a, .single a.reverse]
        [.single a, .single a.reverse, .single a] :=
      (ladderIso_square a hs ht).whisk_left [.single a]
    have hsp : SplitsTwo (some ν) [.single a, .single a.reverse] [] :=
      splitsTwo_circle (Fin.ext (by simp at f1 ⊢; omega)) (Fin.ext (by simp at f2 ⊢; omega))
    have hy : wordAct Rung.act [.single a] (some ℓ) = some ν := hν
    have h3 := hsp.whisk_right (x := some ℓ) [.single a] hy
    have h2 : SplitsTwo (some ℓ) [.single a, .single a.reverse, .single a] [.single a] := h3
    exact h2.of_iso h1 (LadderIso.refl _ _)

/-- Over labels `0` and `2`, opposite rungs labelled `2` are none. -/
theorem ladderIso_cancelThick (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    LadderIso (some ℓ) [.double a, .double a.reverse] [] := by
  refine (rigid_nil (some ℓ)).ladderIso_of_splitsTwo
    (T := [.single a, .single a, .double a.reverse]) ?_ ?_
  · have h3 := (splitsTwo_double (wordAct Rung.act [.double a.reverse] (some ℓ)) a).whisk_right
      (x := some ℓ) [.double a.reverse] rfl
    exact h3
  · have h1 : LadderIso (some ℓ) [.single a, .single a, .double a.reverse]
        [.single a, .single a.reverse] :=
      (ladderIso_lowerThin hs ht).whisk_left [.single a]
    exact (splitsTwo_circle hs ht).of_iso h1 (LadderIso.refl _ _)

end FoamCat.Sl2
