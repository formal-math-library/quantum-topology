/-
The lowest quantum degree of the cables of the kinked mirror diagram in degree zero.
-/
import Canon.Lemmas.Diagram.CableNegative
import Canon.Lemmas.Khovanov.CableBound.KinkedMirrorBound
import Canon.Lemmas.Khovanov.CableBound.TopDegrees
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.Parallels
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Movies
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Reversal
import Canon.Lemmas.Lee.LinkingHeights

/-!
# The lowest line of the kinked mirror cables

The cable with `2r + 1` copies, oriented with the negative crossings of `r` reversed copies, has in
homological degree zero nothing below the quantum degree `-3 - 2r`, a line there and, two steps
of two above, less than `C(2r+1, 2)` dimensions.  The line is not zero, for all degrees together
have at least as many dimensions as there are middle choices of reversed copies.

## Main results

* `Kirby.ExoticTrace.two_mul_choose_le_sum_finrank_homology_cable`: the total lower bound.
* `Kirby.ExoticTrace.finrank_homology_cable_kinkedMirror_line`: zero below and one on the line.
* `Kirby.ExoticTrace.finrank_homology_cable_kinkedMirror_second_le`: one step above.
* `Kirby.ExoticTrace.finrank_homology_cable_kinkedMirror_add_one_le`: two steps above.
-/

open Diagram Diagram.PD Module Metric KhovanovB
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.ExoticTrace

/-- The Khovanov homology of a code depends on the orientation only by its number of negative
crossings. -/
theorem finrank_homology_congr {Q : PD} {o o' : Q.Orientation}
    (h : (Finset.univ.filter fun c => Q.sign o c = -1).card =
      (Finset.univ.filter fun c => Q.sign o' c = -1).card) (i j : ℤ) :
    finrank ℚ (homology ℚ Q o i j) = finrank ℚ (homology ℚ Q o' i j) := by
  have key : ∀ o'' : Q.Orientation, (Finset.univ.filter fun c => Q.sign o'' c = 1).card =
      Fintype.card Q.Crossing - (Finset.univ.filter fun c => Q.sign o'' c = -1).card :=
    fun o'' => by
    rw [← Finset.card_compl]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rw [sign_eq_ite_orientedState]
    split <;> decide
  have hp := (key o).trans ((congrArg (Fintype.card Q.Crossing - ·) h).trans (key o').symm)
  rw [finrank_homology, finrank_homology]
  exact congrArg₂ (fun a b : ℕ =>
    finrank ℚ (bracketHomology ℚ Q (i + a) (j + (-(b : ℤ) + 2 * a)))) h hp

/-- **The total lower bound.**  The cable of a diagram of a knot's mirror image with writhe minus
the framing, oriented with the negative crossings of `r` reversed among `2r + 1` copies, has at
least `2 * C(2r+1, r)` dimensions in homological degree zero. -/
theorem two_mul_choose_le_sum_finrank_homology_cable
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1) (r : ℕ)
    (od : (P.cable fun _ => 2 * r + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
        2 * P.writhe o * r * (r + 1)) :
    ∃ a M : ℤ, 2 * Nat.choose (2 * r + 1) r ≤
      ∑ j ∈ Finset.Icc a M, finrank ℚ (homology ℚ (P.cable fun _ => 2 * r + 1) od 0 j) := by
  classical
  obtain ⟨q, oE, D, comp, par, N, hq, hlk, hoE, hm, hL⟩ :=
    exists_cable_of_parallels T hP hw (2 * r + 1)
  obtain ⟨L₀, hL₀⟩ := T.exists_constLink q hq
  have hDN : D.IsDiagramOf N := by
    have hmir : ∀ l t, (L₀.sphereMirror l t : EuclideanSpace ℝ (Fin 4)) =
        Knot.sphereMirrorMap (T 0 (bif (fun _ => false) l then -t else t, q l)) := fun l t => by
      show Knot.sphereMirrorMap (L₀ l t : EuclideanSpace ℝ (Fin 4)) = _
      rw [hL₀]
      rfl
    have h := (hL (fun _ => false) _ hmir).2
    rwa [Knot.Link.reorient_false, PlaneDiagram.reorient_false] at h
  have hlkN : ∀ i j, i ≠ j → N.linkingNumber i j = P.writhe o := fun i j hij =>
    (hlk i j hij).trans hw.symm
  let δ : Fin (2 * r + 1) → Bool := fun i => decide ((i : ℕ) < r)
  have hδ : (Finset.univ.filter fun i => δ i).card = r := by
    have h : (Finset.univ.filter fun i => δ i) = Finset.univ.filter fun i : Fin (2 * r + 1) =>
        (i : ℕ) < r := Finset.filter_congr fun i _ => by simp [δ]
    rw [h, Fin.card_filter_val_lt]
    omega
  obtain ⟨oδ, hoδ⟩ := hm.exists_orientation_reorient δ
  have hcard : (Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign od c = -1).card =
      (Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign oδ c = -1).card := by
    have h := hm.card_negative_reorient_of_linkingNumber hDN (δ := fun _ => false)
      (l := P.writhe o) (fun i j hij => by rw [hlkN i j hij, if_pos rfl]) hoδ
    rw [P.card_negative_cable_const o _ oE hoE] at h
    simp only [Bool.false_bne, hδ, Bool.false_eq_true, Finset.filter_false, Finset.card_empty] at h
    have h' : ((Finset.univ.filter fun c =>
        (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
        (Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign oδ c = -1).card := by
      rw [hneg, h]
      push_cast
      ring
    exact_mod_cast h'
  have hl : ∀ i j, i ≠ j → (N.reorient δ).linkingNumber i j =
      if δ i = δ j then P.writhe o else -P.writhe o := by
    intro i j hij
    rw [Knot.Link.linkingNumber_reorient, hlkN i j hij]
    cases δ i <;> cases δ j <;> simp
  let g : EnhancedState (P.cable fun _ => 2 * r + 1) → ℤ := fun x => x.qDegree
    + ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign oδ c = 1).card : ℤ)
    - 2 * ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ)
  obtain ⟨M, hM⟩ := (Set.finite_range g).bddAbove
  obtain ⟨a, ha⟩ := (Set.finite_range g).bddBelow
  refine ⟨a, M, ?_⟩
  have key := card_le_sum_finrank_homology_of_reversals (hm.reorient δ hoδ) (middleReversals r δ)
    (a := a) (M := M)
    (fun ε hε o' ho' => (hm.reorient δ hoδ).card_negative_of_mem_middleReversals
      (hDN.reorient δ) hδ hl hε o' ho')
    (fun x => ⟨ha ⟨x, rfl⟩, hM ⟨x, rfl⟩⟩)
  rw [card_middleReversals] at key
  refine key.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  exact finrank_homology_congr hcard.symm 0 j

variable {o : (kinkedMirror 6).1.Orientation} (r : ℕ)
  {oδ : ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).Orientation}

/-- **Below the line and on it.** -/
theorem finrank_homology_cable_kinkedMirror_line
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (hP : (kinkedMirror 6).1.IsDiagramOfSphere o K.sphereMirror)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    (hw : (kinkedMirror 6).1.writhe o = 1)
    (hneg : ((Finset.univ.filter fun c =>
        ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (kinkedMirror 6).1.sign o c = -1).card +
        2 * (kinkedMirror 6).1.writhe o * r * (r + 1)) :
    (∀ j : ℤ, j < -2 * (r : ℤ) - 3 →
      finrank ℚ (homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * r + 1) oδ 0 j) = 0) ∧
    finrank ℚ (homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * r + 1) oδ 0
      (-2 * (r : ℤ) - 3)) = 1 := by
  have hle := finrank_homology_cable_kinkedMirror_le hw r oδ hneg
  refine ⟨fun j hj => ?_, le_antisymm ((hle _).trans ?_) ?_⟩
  · refine Nat.le_zero.1 ((hle j).trans ?_)
    rw [PlatWord.count_degrees_eq_zero le_rfl (by push_cast; omega)]
  · refine le_trans (le_of_eq (congrArg (fun k => (PlatWord.degrees r (2 * r)).count k) ?_))
      (PlatWord.count_degrees_least r (2 * r) le_rfl)
    push_cast
    ring
  by_contra h0
  obtain ⟨a, M, hsum⟩ := two_mul_choose_le_sum_finrank_homology_cable T hP
    (by rw [hw, hT, neg_neg]) r oδ hneg
  rw [← Finset.sum_erase _ (a := -2 * (r : ℤ) - 3) (by omega)] at hsum
  refine absurd ((hsum.trans (Finset.sum_le_sum fun j _ => hle j)).trans_lt
    (PlatWord.sum_count_degrees_lt r _ _ (fun a b h => by simpa using h) fun j hj => ?_))
    (lt_irrefl _)
  have := Finset.ne_of_mem_erase hj
  omega

/-- **One step above the line.**  At most as many dimensions as copies. -/
theorem finrank_homology_cable_kinkedMirror_second_le
    (hw : (kinkedMirror 6).1.writhe o = 1)
    (hneg : ((Finset.univ.filter fun c =>
        ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (kinkedMirror 6).1.sign o c = -1).card +
        2 * (kinkedMirror 6).1.writhe o * r * (r + 1)) :
    finrank ℚ (homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * r + 1) oδ 0
      (-1 - 2 * (r : ℤ))) ≤ 2 * r + 1 := by
  refine (finrank_homology_cable_kinkedMirror_le hw r oδ hneg _).trans
    (le_trans (le_of_eq ?_) (PlatWord.count_degrees_second r (2 * r) le_rfl))
  congr 1
  push_cast
  ring

/-- **Two steps above the line.**  For three or more copies less than `C(2r+1, 2)` dimensions,
for one copy none. -/
theorem finrank_homology_cable_kinkedMirror_add_one_le
    (hw : (kinkedMirror 6).1.writhe o = 1)
    (hneg : ((Finset.univ.filter fun c =>
        ((kinkedMirror 6).1.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => (kinkedMirror 6).1.sign o c = -1).card +
        2 * (kinkedMirror 6).1.writhe o * r * (r + 1)) :
    (1 ≤ r → finrank ℚ (homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * r + 1) oδ 0
      (1 - 2 * (r : ℤ))) + 1 ≤ (2 * r + 1).choose 2) ∧
    (r = 0 → finrank ℚ (homology ℚ ((kinkedMirror 6).1.cable fun _ => 2 * r + 1) oδ 0 1) = 0) := by
  refine ⟨fun hr => ?_, ?_⟩
  · have h := PlatWord.count_degrees_third r hr
    have h' := finrank_homology_cable_kinkedMirror_le hw r oδ hneg (1 - 2 * (r : ℤ))
    rw [show 2 * (1 - 2 * (r : ℤ)) + (36 * r + 15) = 32 * (r : ℤ) + 17 by ring] at h'
    omega
  · rintro rfl
    refine Nat.le_zero.1 ((finrank_homology_cable_kinkedMirror_le hw 0 oδ hneg 1).trans ?_)
    simp [PlatWord.degrees]

end Kirby.ExoticTrace

end
