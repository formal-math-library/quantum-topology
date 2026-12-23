/-
The invariance under the first move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstContraction
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstCurlMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstFamily
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstStraight
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelFamily
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalShiftedFamily
import Canon.Lemmas.LinkPoly.FoamEvaluation.SameCode

/-!
# Invariance under the first move

With the crossing of a curl local, the family of local complexes is the step between the smoothed
and the thick curl over each choice at the other crossings.  It contracts to the summand that is
the diagram with the curl pulled straight, and the powers of `q` agree: at a negative curl the
summand is put in by a circle with `N - 1` dots, at a positive one by a circle without dots.

* `GlFoam.DrawnDiagram.CurlStraightening.equivalent_localFamily`: the contraction.
* `GlFoam.DrawnDiagram.CurlMatch.gradedHomotopyEquivalent`: the equivalence.
* `GlFoam.gradedHomotopyEquivalent_of_first`: the move read on codes.
-/

open Diagram

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

namespace CurlStraightening

variable {E D' : DrawnDiagram} {c : Fin D'.numCrossings} {l : Bool}
  (S : CurlStraightening E D' c l) {p : ℕ} (hE : ∀ x, E.colour x = 1)
  (hD' : ∀ x, D'.colour x = 1) (eE : Fin p ⊕ Fin 0 ≃ Fin E.numCrossings)
  (e : Fin p ⊕ Fin 1 ≃ Fin D'.numCrossings)
  (he : ∀ b, e (.inl b) = (S.crossing (eE (.inl b))).1) (hec : e (.inr 0) = c) (N : ℕ)
include he hec

/-- The curl adds its share to the power of `q`. -/
theorem stateShift_eq (o : Fin p → Fin 2) (v : Fin 2) :
    D'.stateShift N (splitState hD' e (o, fun _ => v)) =
      E.stateShift N (splitState hE eE (o, Fin.elim0)) +
        D'.crossingSign c * ((N : ℤ) - 1 + (v : ℕ)) := by
  rw [stateShift, stateShift, ← e.sum_comp, ← eE.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fin.sum_univ_one, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty,
    add_zero]
  simp only [val_splitState, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [he b]
    by_cases hb : E.IsPositive (eE (.inl b)) <;>
      simp [crossingSign, baseShift, leftColour, rightColour, hD', hE, S.positive_iff, hb]
  · simp [baseShift, leftColour, rightColour, hD', hec]

omit he in
/-- The degree of a local choice. -/
theorem deg_eq (v : Fin 2) :
    (localFamily hD' e N ℤ).deg (fun _ => v) = -(D'.crossingSign c * ((v : ℕ) : ℤ)) := by
  simp [localFamily, StateFamily.ofMatrix, hec]

omit he hec in
/-- Without local crossings there is one choice. -/
theorem deg_elim0 : (localFamily hE eE N ℤ).deg Fin.elim0 = 0 := by
  simp [localFamily, StateFamily.ofMatrix]

variable {N}

open Classical in
/-- **The contraction at a curl.** -/
theorem equivalent_localFamily (hN : 2 ≤ N)
    (m : CurlMaps N (X := fun o => E.resolution (splitState hE eE (o, Fin.elim0)))
      (Y := fun o => D'.resolution (splitState hD' e (o, fun _ => 0)))
      (Z := fun o => D'.resolution (splitState hD' e (o, fun _ => 1)))
      (fun o o' => splitTransition hE eE N ℤ (o, Fin.elim0) (o', Fin.elim0))
      (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 0) (o', fun _ => 0))
      fun o o' => splitTransition hD' e N ℤ (o, fun _ => 1) (o', fun _ => 1))
    (hup : ∀ o, m.up o =
      riseMap N (splitState_curl hD' e hec o).1 (splitState_curl hD' e hec o).2)
    (hdown : ∀ o, m.down o =
      fallMap N (splitState_curl hD' e hec o).1 (splitState_curl hD' e hec o).2) :
    StateFamily.Equivalent (localFamily hD' e N ℤ) (localFamily hE eE N ℤ) := by
  subst hec
  have hF := isNaturalComplex_localFamily (N := N) (k := ℤ) hD' e (D'.isComplex N ℤ)
  have hF' := isNaturalComplex_localFamily (N := N) (k := ℤ) hE eE (E.isComplex N ℤ)
  have hall : ∀ a : Fin 1 → Fin 2, a = (fun _ => 0) ∨ a = fun _ => 1 := by decide
  have hne : (fun _ : Fin 1 => (0 : Fin 2)) ≠ fun _ => 1 := by decide
  have hs₀ := fun o => S.stateShift_eq hE hD' eE e he rfl N o 0
  have hs₁ := fun o => S.stateShift_eq hE hD' eE e he rfl N o 1
  have hd₀ := deg_eq hD' e rfl N 0
  have hd₁ := deg_eq hD' e rfl N 1
  have hdE := deg_elim0 hE eE N
  have hup' := splitState_curl hD' e rfl
  by_cases hp : D'.IsPositive (e (.inr 0))
  · obtain ⟨i, r, s, hi, hr, hs, ri, sd, si, hsum⟩ := m.exists_splitting_down hN
    simp only [crossingSign, if_pos hp, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      at hs₀ hs₁ hd₀ hd₁
    refine StateFamily.equivalent_of_split_target hne.symm (fun a => (hall a).symm)
      (by rw [hd₀, hd₁]; norm_num) (c := outerSign (0 : Fin 1) fun _ => (1 : Fin 2))
      (t := fun o => m.down o) (fun o x => ?_) hF hF' (outerSign_mul_self _ _)
      (isNaturalMap_of_isShiftedFamily hE eE hD' e (by rw [hd₀, hdE]; norm_num)
        (fun o => by rw [hs₀]; ring) hi)
      (isNaturalMap_of_isShiftedFamily hD' e hE eE (by rw [hd₀, hdE]; norm_num)
        (fun o => by rw [hs₀]; ring) hr)
      (isNaturalMap_of_isShiftedFamily hD' e hD' e (by rw [hd₀, hd₁]; norm_num)
        (fun o => by rw [hs₀, hs₁]; ring) hs)
      ri sd si hsum
    have hst : D'.IsStepAt (e (.inr 0)) (splitState hD' e (o, fun _ => 1))
        (splitState hD' e (o, fun _ => 0)) :=
      ⟨fun d hd => ((hup' o).1 d hd).symm, by rw [if_pos hp]; exact (hup' o).2⟩
    refine (localFamily_diff_apply hD' e N ℤ hst x).trans ?_
    rw [hdown o, stepFoam, dif_pos hp]
    rfl
  · obtain ⟨i, r, s, hi, hr, hs, ri, us, rs, hsum⟩ := m.exists_splitting_up hN
    simp only [crossingSign, if_neg hp, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      at hs₀ hs₁ hd₀ hd₁
    refine StateFamily.equivalent_of_split_source hne hall
      (by rw [hd₀, hd₁]; norm_num) (c := outerSign (0 : Fin 1) fun _ => (0 : Fin 2))
      (t := fun o => m.up o) (fun o x => ?_) hF hF' (outerSign_mul_self _ _)
      (isNaturalMap_of_isShiftedFamily hE eE hD' e (by rw [hd₀, hdE]; norm_num)
        (fun o => by rw [hs₀]; ring) hi)
      (isNaturalMap_of_isShiftedFamily hD' e hE eE (by rw [hd₀, hdE]; norm_num)
        (fun o => by rw [hs₀]; ring) hr)
      (isNaturalMap_of_isShiftedFamily hD' e hD' e (by rw [hd₀, hd₁]; norm_num)
        (fun o => by rw [hs₀, hs₁]; ring) hs)
      ri us rs hsum
    have hst : D'.IsStepAt (e (.inr 0)) (splitState hD' e (o, fun _ => 0))
        (splitState hD' e (o, fun _ => 1)) :=
      ⟨(hup' o).1, by rw [if_neg hp]; exact (hup' o).2⟩
    refine (localFamily_diff_apply hD' e N ℤ hst x).trans ?_
    rw [hup o, stepFoam, dif_neg hp]
    rfl

omit he hec in
include S hD' in
/-- **A curl pulled straight keeps the complex.** -/
theorem gradedHomotopyEquivalent (hc : D'.arcEnd (c, !l) = (c, l)) (hN : 2 ≤ N) :
    GradedHomotopyEquivalent N ℤ E D' := by
  have hE := S.colour_eq hD'
  let g : Fin E.numCrossings ⊕ Fin 1 → Fin D'.numCrossings :=
    Sum.elim (fun d => (S.crossing d).1) fun _ => c
  have hg : Function.Bijective g := by
    refine ⟨?_, fun d => ?_⟩
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (S.crossing.injective (Subtype.ext h))
      · exact absurd h (S.crossing a).2
      · exact absurd h.symm (S.crossing b).2
      · exact congrArg Sum.inr (Subsingleton.elim a b)
    · by_cases hd : d = c
      · exact ⟨.inr 0, hd.symm⟩
      · exact ⟨.inl (S.crossing.symm ⟨d, hd⟩), by simp [g]⟩
  let e := Equiv.ofBijective g hg
  let eE : Fin E.numCrossings ⊕ Fin 0 ≃ Fin E.numCrossings := Equiv.sumEmpty _ _
  have he : ∀ b, e (.inl b) = (S.crossing (eE (.inl b))).1 := fun _ => rfl
  obtain ⟨m, hup, hdown⟩ := S.exists_curlMaps N hD' hc hE e eE he rfl
  exact (gradedHomotopyEquivalent_of_localFamily hD' e hE eE
    (fun b => (S.positive_iff _).symm)
    (S.equivalent_localFamily hE hD' eE e he rfl hN m hup hdown)).symm

end CurlStraightening

/-- **Invariance under the first move.**  A diagram and the one with a curl have complexes that
are homotopy equivalent keeping the degrees. -/
theorem CurlMatch.gradedHomotopyEquivalent {D D' : DrawnDiagram} (m : CurlMatch D D')
    (hD : ∀ x, D.colour x = 1) (hD' : ∀ x, D'.colour x = 1) {N : ℕ} (hN : 2 ≤ N) :
    GradedHomotopyEquivalent N ℤ D D' := by
  obtain ⟨E, ⟨S⟩, ⟨M⟩⟩ := m.exists_straightening
  exact (M.gradedHomotopyEquivalent_of_one hD (S.colour_eq hD') N).trans
    (S.gradedHomotopyEquivalent hD' m.arc hN)

end DrawnDiagram

/-- Diagrams whose codes differ by a first move are homotopy equivalent keeping the degrees. -/
theorem gradedHomotopyEquivalent_of_first {N : ℕ} (hN : 2 ≤ N) {D D' : DrawnDiagram} {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} {τ : Bool × Bool}
    (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy P o)
    (hP' : D'.IsCodedBy P' o') (hm : PD.IsOrientedMove (.inl τ) ⟨P, o⟩ ⟨P', o'⟩) :
    DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' := by
  obtain ⟨m, -, -⟩ := DrawnDiagram.IsCodedBy.exists_curlMatch (X := ⟨P, o⟩) (Y := ⟨P', o'⟩) hP
    hP'
    (ccw := τ.1) (firstOver := τ.2) hm
  exact m.gradedHomotopyEquivalent hD hD' hN

end GlFoam
