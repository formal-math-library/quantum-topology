/-
The state sums of the potential function under a second Reidemeister move and a relabelling.
-/
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Lescop.BigonFaces
import Canon.Lemmas.Lescop.Matching
import Mathlib.Algebra.BigOperators.Fin

/-!
# The state sum of the potential function and the second Reidemeister move

Let a strand be pushed across another one inside a face.  For a base arc outside the two new
crossings, the states after the move that send a corner of these crossings to the face on the far
side of either strand cancel in pairs, and those left over correspond to the states before the
move and have the same weight.

## Main results

* `Lescop.isPotentialState_iff_isMatching`: states are matchings.
* `Lescop.potentialSum_insertBigon`: the state sum at an arc of the old diagram is unchanged.
-/

namespace Lescop

open Diagram Diagram.PD LinkPoly

variable {D : PD}

/-- A state of a diagram is a matching, read in any code that tells the faces apart and takes
every value. -/
theorem isPotentialState_iff_isMatching {K : Type*} (code : D.Dart → K)
    (hiff : ∀ a b, SameFace D a b ↔ code a = code b) (hsurj : Function.Surjective code)
    (b : D.Dart) (s : D.Crossing → ZMod 4) :
    IsPotentialState D b s ↔
      IsMatching (fun c => code (c, s c)) (code b) (code (D.edge b)) := by
  unfold IsPotentialState IsMatching Function.Injective
  simp only [hiff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h k => ?_, fun h d => ?_⟩)
  · obtain ⟨d, rfl⟩ := hsurj k
    exact (h d).imp id (Or.imp id fun ⟨c, hc⟩ => ⟨c, hc.symm⟩)
  · exact (h (code d)).imp id (Or.imp id fun ⟨c, hc⟩ => ⟨c, hc.symm⟩)

/-- A matching read through a bijection of the domain. -/
theorem isMatching_comp_equiv {C C' K : Type*} (e : C ≃ C') (g : C' → K) (A B : K) :
    IsMatching (fun c => g (e c)) A B ↔ IsMatching g A B := by
  unfold IsMatching
  refine and_congr ⟨fun h c => by simpa using h (e.symm c), fun h c => h (e c)⟩
    (and_congr ⟨fun h => ?_, fun h => h.comp e.injective⟩ ?_)
  · intro a a' haa
    simpa using h (a₁ := e.symm a) (a₂ := e.symm a') (by simpa using haa)
  · exact forall_congr' fun k => or_congr Iff.rfl (or_congr Iff.rfl
      ⟨fun ⟨c, hc⟩ => ⟨e c, hc⟩, fun ⟨c, hc⟩ => ⟨e.symm c, by simpa using hc⟩⟩)

/-- If a diagram has a state at an arc, different faces run along the two sides of the arc, by
Euler's count of the faces. -/
theorem not_sameFace_of_isPotentialState {b : D.Dart} {s : D.Crossing → ZMod 4}
    (h : IsPotentialState D b s) : ¬ SameFace D b (D.edge b) := by
  intro hb
  have hcard : D.numFaces ≤ D.numCrossings + 1 := by
    have h1 : D.numFaces = Nat.card (Quotient (faceSetoid D)) := by
      unfold PD.numFaces numCycles
      exact Fintype.card_eq_nat_card
    rw [h1]
    refine (Nat.card_le_card_of_surjective
      (fun o : Option D.Crossing => o.elim (faceOf D b) fun c => faceOf D (c, s c))
      fun f => ?_).trans (by simp)
    induction f using Quotient.inductionOn with
    | _ d =>
      rcases h.2.2 d with h' | h' | ⟨c, h'⟩
      · exact ⟨none, ((faceOf_eq_iff D).2 h').symm⟩
      · exact ⟨none, ((faceOf_eq_iff D).2 (h'.trans hb.symm)).symm⟩
      · exact ⟨some c, ((faceOf_eq_iff D).2 h').symm⟩
  have hp : 0 < D.numPieces :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b.1)⟩
  have := D.numFaces_eq
  omega

variable {x y : D.Dart} (ov : Bool) (hne : x ≠ D.edge y) (hsame : SameFace D x (D.edge y))
  (hxy : x ≠ y) (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y))

/-- The crossings of the diagram after the move: the two new ones and the old ones. -/
def bigonCrossings (D : PD) : Option (Option D.Crossing) ≃ Fin (D.numCrossings + 1 + 1) where
  toFun o := o.elim (Fin.last _) fun o => o.elim (Fin.last _).castSucc fun c => c.castSucc.castSucc
  invFun := Fin.lastCases none fun c => some (Fin.lastCases none (fun c' => some c') c)
  left_inv o := by rcases o with _ | _ | c <;> simp
  right_inv c := by
    induction c using Fin.lastCases with
    | last => simp
    | cast c => induction c using Fin.lastCases <;> simp

include hne hsame in
theorem exists_edge_code (b : D.Dart) :
    ∃ B : Option (Quotient (faceSetoid D)),
      faceCode D x y ((D.insertBigon x y ov hxy hface).edge (liftDart (liftDart b))) = some B ∧
        B.getD (faceOf D x) = faceOf D (D.edge b) := by
  by_cases h1 : b = x
  · subst h1
    rw [insertBigon_edge_left]
    exact ⟨halfCode D b y (D.edge b), by simp [faceCode, bigonProj_last], halfCode_getD _⟩
  by_cases h2 : b = y
  · subst h2
    rw [insertBigon_edge_right]
    refine ⟨halfCode D x b x, by simp [faceCode, bigonProj_last, show (1 : ZMod 4) ≠ 0 by decide],
      ?_⟩
    rw [halfCode_getD]
    exact (faceOf_eq_iff D).2 hsame
  rw [insertBigon_edge_liftDart D x y ov hxy hface h1 h2]
  by_cases h3 : D.edge b = x
  · rw [if_pos h3, h3]
    refine ⟨halfCode D x y (D.edge y), by simp [faceCode, bigonProj_inner,
      show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide], ?_⟩
    rw [halfCode_getD]
    exact (faceOf_eq_iff D).2 hsame.symm
  by_cases h4 : D.edge b = y
  · rw [if_neg h3, if_pos h4, h4]
    exact ⟨halfCode D x y y, by simp [faceCode, bigonProj_inner,
      show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide], halfCode_getD _⟩
  · rw [if_neg h3, if_neg h4]
    exact ⟨_, faceCode_lift _, halfCode_getD _⟩

variable {R : Type*} [CommRing R]

/-- The weights at the two new crossings: the corners at the face on the far side of either
strand cancel, and those at the two halves of the cut face have weight `1`. -/
theorem bigon_weights (o : D.Orientation) (hout : o.out y = !o.out x)
    (x' : (D.insertBigon x y ov hxy hface).Dart → Rˣ) (u v : Rˣ)
    (hq0 : x' (Fin.last (D.numCrossings + 1), 0) = u)
    (hp1 : x' (liftDart (Fin.last D.numCrossings, 1)) = u)
    (hq1 : x' (Fin.last (D.numCrossings + 1), 1) = v)
    (hp0 : x' (liftDart (Fin.last D.numCrossings, 0)) = v) :
    let o' := D.insertBigonOrientation x y ov hxy hface o
    let q : ZMod 4 → R := fun i => potentialWeight (D.insertBigon x y ov hxy hface) o' x'
      (Fin.last (D.numCrossings + 1), i)
    let p : ZMod 4 → R := fun i => potentialWeight (D.insertBigon x y ov hxy hface) o' x'
      (liftDart (Fin.last D.numCrossings, i))
    q 3 * p 0 + q 0 * p 1 = 0 ∧ q 3 * p 2 + q 2 * p 1 = 0 ∧ q 3 * p 3 = 1 ∧ q 1 * p 1 = 1 := by
  intro o' q p
  have hoq : (D.insertBigon x y ov hxy hface).oddOver (Fin.last (D.numCrossings + 1)) = !ov := by
    rw [PD.oddOver, insertBigon_isOver_last]
    cases ov <;> decide
  have hop : (D.insertBigon x y ov hxy hface).oddOver (Fin.last D.numCrossings).castSucc = ov := by
    show (D.insertBigon x y ov hxy hface).isOver (liftDart (Fin.last D.numCrossings, 1)) = ov
    rw [insertBigon_isOver_inner]
    cases ov <;> decide
  have hq : ∀ i, o'.out (Fin.last (D.numCrossings + 1), i) =
      bigonOut (o.out x) (o.out y) i := fun i => insertBigonOut_last D x y o.out i
  have hp : ∀ i, o'.out ((Fin.last D.numCrossings).castSucc, i) =
      bigonOut (o.out y) (o.out x) i := fun i => insertBigonOut_inner D x y o.out i
  simp only [q, p, potentialWeight, liftDart, PD.sign, hoq, hop, hq, hp, hout]
  simp only [liftDart] at hp0 hp1
  cases ov <;> cases o.out x <;>
    simp [bigonOut, hq0, hq1, hp0, hp1, show (1 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide, show ((3 : ZMod 4) - 1) = 2 by decide,
      show ((2 : ZMod 4) - 1) = 1 by decide, show ((0 : ZMod 4) - 1) = 3 by decide] <;>
    grind [Units.inv_mul, Units.mul_inv]

/-- A crossing of the old diagram keeps its weights. -/
theorem potentialWeight_lift (o : D.Orientation) (x₀ : D.Dart → Rˣ)
    (x' : (D.insertBigon x y ov hxy hface).Dart → Rˣ)
    (hx : ∀ d, x' (liftDart (liftDart d)) = x₀ d) (d : D.Dart) :
    potentialWeight (D.insertBigon x y ov hxy hface)
        (D.insertBigonOrientation x y ov hxy hface o) x' (liftDart (liftDart d)) =
      potentialWeight D o x₀ d := by
  obtain ⟨c, i⟩ := d
  have ho : (D.insertBigon x y ov hxy hface).oddOver c.castSucc.castSucc = D.oddOver c :=
    insertBigon_isOver_liftDart D x y ov hxy hface (c, 1)
  have hd : ∀ j, (D.insertBigonOrientation x y ov hxy hface o).out (c.castSucc.castSucc, j) =
      o.out (c, j) := fun j => insertBigonOrientation_out o (c, j)
  have hv : ∀ j, x' (c.castSucc.castSucc, j) = x₀ (c, j) := fun j => hx (c, j)
  simp only [potentialWeight, liftDart, PD.sign, ho, hd, hv]
  cases o.out (c, i - 1) <;> cases o.out (c, i) <;> rfl

include hne hsame in
/-- The states at the new crossings over one choice at the old crossings add up to the value of
that choice. -/
theorem sum_bigon_choices (b : D.Dart) (s : D.Crossing → ZMod 4) (wq wp : ZMod 4 → R)
    (hw : wq 3 * wp 0 + wq 0 * wp 1 = 0 ∧ wq 3 * wp 2 + wq 2 * wp 1 = 0 ∧
      wq 3 * wp 3 = 1 ∧ wq 1 * wp 1 = 1) :
    (∑ i : ZMod 4, ∑ j : ZMod 4,
      if IsPotentialState (D.insertBigon x y ov hxy hface) (liftDart (liftDart b))
          (Fin.snoc (Fin.snoc s j) i) then wq i * wp j else 0) =
      if IsPotentialState D b s then 1 else 0 := by
  classical
  obtain ⟨B, hB, hBF⟩ := exists_edge_code ov hne hsame hxy hface b
  let M : Option (Quotient (faceSetoid D)) → Prop := fun z =>
    IsMatching (fun o : Option D.Crossing => o.elim z fun c => halfCode D x y (c, s c))
      (halfCode D x y b) B
  have hX : IsPotentialState D b s ↔ (M none ∨ M (some (faceOf D x))) := by
    rw [isPotentialState_iff_isMatching (faceOf D) (fun a b => (faceOf_eq_iff D).symm)
      Quotient.mk_surjective]
    have hiff := (isMatching_getD_iff (faceOf D x) (fun c => halfCode D x y (c, s c))
      (halfCode D x y b) B ?_).1
    · simpa [halfCode_getD, hBF] using hiff
    · intro hm
      simp only [halfCode_getD, hBF] at hm ⊢
      rw [← isPotentialState_iff_isMatching (faceOf D) (fun a b => (faceOf_eq_iff D).symm)
        Quotient.mk_surjective] at hm
      exact fun h => not_sameFace_of_isPotentialState hm ((faceOf_eq_iff D).1 h)
  have hexcl : ¬ (M none ∧ M (some (faceOf D x))) := by
    refine (isMatching_getD_iff (faceOf D x) (fun c => halfCode D x y (c, s c))
      (halfCode D x y b) B ?_).2
    intro hm
    simp only [halfCode_getD, hBF] at hm ⊢
    rw [← isPotentialState_iff_isMatching (faceOf D) (fun a b => (faceOf_eq_iff D).symm)
      Quotient.mk_surjective] at hm
    exact fun h => not_sameFace_of_isPotentialState hm ((faceOf_eq_iff D).1 h)
  have hY : ∀ i j, IsPotentialState (D.insertBigon x y ov hxy hface) (liftDart (liftDart b))
      (Fin.snoc (Fin.snoc s j) i) ↔
      (faceCode D x y (Fin.last (D.numCrossings + 1), i) = none ∧
          ∃ z, faceCode D x y (liftDart (Fin.last D.numCrossings, j)) = some z ∧ M z) ∨
        (faceCode D x y (liftDart (Fin.last D.numCrossings, j)) = none ∧
          ∃ z, faceCode D x y (Fin.last (D.numCrossings + 1), i) = some z ∧ M z) := by
    intro i j
    rw [isPotentialState_iff_isMatching (faceCode D x y)
      (sameFace_insertBigon_iff ov hne hsame hxy hface) (faceCode_surjective hne hsame),
      hB, faceCode_lift, ← isMatching_bigon, ← isMatching_comp_equiv (bigonCrossings D)]
    refine Iff.of_eq (congrArg (fun g => IsMatching g _ _) (funext fun o => ?_))
    rcases o with _ | _ | c
    · simp [bigonCrossings]
    · simp [bigonCrossings, liftDart]
    · simp [bigonCrossings, faceCode, bigonProj]
  simp only [hY, hX]
  obtain ⟨h0, h2, h3, h1⟩ := hw
  have hq : ∀ i, faceCode D x y (Fin.last (D.numCrossings + 1), i) =
      if i = 0 then some (halfCode D x y (D.edge x)) else if i = 1 then some none
      else if i = 2 then some (halfCode D x y y) else none := fun i => by
    simp only [faceCode, bigonProj_last]
    split_ifs <;> simp [halfCode_self]
  have hp : ∀ j, faceCode D x y (liftDart (Fin.last D.numCrossings, j)) =
      if j = 0 then some (halfCode D x y (D.edge x)) else if j = 1 then none
      else if j = 2 then some (halfCode D x y y) else some (some (faceOf D x)) := fun j => by
    simp only [faceCode, bigonProj_inner]
    split_ifs <;> simp [halfCode_edge hne hsame]
  simp only [hq, hp]
  have h4 : ∀ F : ZMod 4 → R, ∑ i, F i = F 0 + F 1 + F 2 + F 3 := fun F => Fin.sum_univ_four F
  simp only [h4,
    show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
    show (3 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide, if_true, if_false]
  by_cases a : M (halfCode D x y (D.edge x)) <;> by_cases c : M (halfCode D x y y) <;>
    by_cases e : M none <;> by_cases f : M (some (faceOf D x)) <;>
    simp [a, c, e, f] at hexcl ⊢ <;> grind

include hne hsame in
/-- The state sum at an arc of the old diagram is unchanged by the move. -/
theorem potentialSum_insertBigon (o : D.Orientation) (hout : o.out y = !o.out x)
    (x₀ : D.Dart → Rˣ) (x' : (D.insertBigon x y ov hxy hface).Dart → Rˣ)
    (hx : ∀ d, x' (liftDart (liftDart d)) = x₀ d)
    (hq0 : x' (Fin.last (D.numCrossings + 1), 0) = x₀ x)
    (hp1 : x' (liftDart (Fin.last D.numCrossings, 1)) = x₀ x)
    (hq1 : x' (Fin.last (D.numCrossings + 1), 1) = x₀ y)
    (hp0 : x' (liftDart (Fin.last D.numCrossings, 0)) = x₀ y) (b : D.Dart) :
    potentialSum (D.insertBigon x y ov hxy hface)
        (D.insertBigonOrientation x y ov hxy hface o) x' (Sum.inl (liftDart (liftDart b))) =
      potentialSum D o x₀ (Sum.inl b) := by
  classical
  rw [potentialSum, potentialSum]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  have hs : ∀ F : (Fin (D.numCrossings + 1 + 1) → ZMod 4) → R,
      ∑ S, F S = ∑ s : D.Crossing → ZMod 4, ∑ i : ZMod 4, ∑ j : ZMod 4,
        F (Fin.snoc (Fin.snoc s j) i) := by
    intro F
    rw [← (Fin.snocEquiv fun _ : Fin (D.numCrossings + 1 + 1) => ZMod 4).sum_comp,
      Fintype.sum_prod_type]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (Fin.snocEquiv fun _ : Fin (D.numCrossings + 1) => ZMod 4).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  refine (hs _).trans (Finset.sum_congr rfl fun s _ => ?_)
  calc _ = (∏ c, potentialWeight D o x₀ (c, s c)) * ∑ i : ZMod 4, ∑ j : ZMod 4,
        (if IsPotentialState (D.insertBigon x y ov hxy hface) (liftDart (liftDart b))
            (Fin.snoc (Fin.snoc s j) i) then
          potentialWeight (D.insertBigon x y ov hxy hface)
              (D.insertBigonOrientation x y ov hxy hface o) x'
              (Fin.last (D.numCrossings + 1), i) *
            potentialWeight (D.insertBigon x y ov hxy hface)
              (D.insertBigonOrientation x y ov hxy hface o) x'
              (liftDart (Fin.last D.numCrossings, j)) else 0) := by
        simp only [Finset.mul_sum, mul_ite, mul_zero]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        refine if_congr Iff.rfl ?_ rfl
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ← potentialWeight_lift ov hxy hface o x₀ x' hx,
          liftDart]
        ring
    _ = _ := by
        rw [sum_bigon_choices ov hne hsame hxy hface b s _ _
          (bigon_weights ov hxy hface o hout x' _ _ hq0 hp1 hq1 hp0), mul_ite, mul_one,
          mul_zero]

end Lescop
