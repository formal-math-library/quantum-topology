import Canon.Lemmas.Links2.Proofs.StrandShift.Evaluation
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.HalfTurn
import Canon.Lemmas.TemperleyLieb.Pivotal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalSlide

/-!
# Half turns in an algebra with a strand shift

In an algebra with a strand shift the proofs say of two elements that one is the half turn of the
other. This is the official half turn of combinations of Temperley–Lieb diagrams: the two elements
are the values of a combination of diagrams and of its official half turn.

## Main results

* `isTurn_iff`: the two notions agree, in every algebra with a strand shift.
-/

noncomputable section

namespace Published2.Links.StrandShift

open Canon CategoryTheory Published2.Links.TemperleyLieb Published2.TemperleyLieb

universe u v

variable {n m k c d : ℕ}

/-- The official half turn reverses composites. -/
theorem halfTurnLin_compose {R : Type u} [CommRing R] (δ : R)
    (x : TemperleyLiebB.Diagram n m →₀ R) (y : TemperleyLiebB.Diagram m k →₀ R) :
    halfTurnLin (TemperleyLiebB.compose δ x y) =
      TemperleyLiebB.compose δ (halfTurnLin y) (halfTurnLin x) := by
  let f : TemperleyLiebB.TLCat.obj R δ n ⟶ TemperleyLiebB.TLCat.obj R δ m := x
  let g : TemperleyLiebB.TLCat.obj R δ m ⟶ TemperleyLiebB.TLCat.obj R δ k := y
  have h := comp_rightAdjointMate (f := f) (g := g)
  rwa [TemperleyLiebB.TLCat.rightAdjointMate_eq_rotLin,
    TemperleyLiebB.TLCat.rightAdjointMate_eq_rotLin,
    TemperleyLiebB.TLCat.rightAdjointMate_eq_rotLin] at h

/-- The official half turn of the diagram of a planar matching. -/
theorem halfTurnLin_single {R : Type u} [CommRing R] (D : PlanarMatching n m) (r : R) :
    halfTurnLin (Finsupp.single (matchingEquiv n m D) r) =
      Finsupp.single (matchingEquiv m n D.rotate) r := by
  rw [matchingEquiv_rotate]
  exact TemperleyLiebB.rotLin_single _ _

variable {K : Type u} [Field K] {δ : K} {A : Type v} [Ring A] [Algebra K A]
  {S : Canon.StrandShift δ A}

/-- The value of the half turn of a cap is a cup behind the strands on the right of the cap. -/
theorem evaluate_halfTurnLin_capAt (i : Fin (n + 1)) :
    evaluate S n (n + 2)
        (halfTurnLin (Finsupp.single (matchingEquiv _ _ (PlanarMatching.capAt i)) 1)) =
      S.sh (n - i) S.cup := by
  rw [halfTurnLin_single, capAt_rotate, matchingEquiv_cupAt, evaluate_cupAt, Fin.val_rev,
    Nat.add_sub_add_right]

/-- The value of the half turn of a cup is a cap behind the strands on the right of the cup. -/
theorem evaluate_halfTurnLin_cupAt (i : Fin (n + 1)) :
    evaluate S (n + 2) n
        (halfTurnLin (Finsupp.single (matchingEquiv _ _ (PlanarMatching.cupAt i)) 1)) =
      S.sh (n - i) S.cap := by
  rw [halfTurnLin_single, cupAt_rotate, matchingEquiv_capAt, evaluate_capAt, Fin.val_rev,
    Nat.add_sub_add_right]

/-- The value of the official half turn of a diagram is the half turn of the value. -/
theorem isTurn_evaluate_single (D : PlanarMatching n m) :
    S.IsTurn n m (evaluate S n m (Finsupp.single (matchingEquiv n m D) 1))
      (evaluate S m n (halfTurnLin (Finsupp.single (matchingEquiv n m D) 1))) := by
  have hcomp {n m k : ℕ} {D : PlanarMatching n m} {E : PlanarMatching m k}
      (h : D.loopCount E = 0) : Finsupp.single (matchingEquiv n k (D.comp E)) (1 : K) =
        TemperleyLiebB.compose δ (Finsupp.single (matchingEquiv n m D) 1)
          (Finsupp.single (matchingEquiv m k E) 1) := by
    rw [TemperleyLiebB.compose_single_single, ← matchingEquiv_comp, ← loopCount_eq, h, pow_zero,
      mul_one, mul_one]
  induction D using matching_induction with
  | id n =>
    rw [halfTurnLin_single, id_rotate, matchingEquiv_id, evaluate_id]
    exact .id n
  | @cap n m i D h =>
    rw [← capAt_comp_eq, hcomp (loopCount_capAt i D), halfTurnLin_compose, evaluate_compose,
      evaluate_compose, evaluate_halfTurnLin_capAt, matchingEquiv_capAt, evaluate_capAt]
    exact (StrandShift.IsTurn.cap (Nat.le_of_lt_succ i.isLt)).comp h
  | @cup n m i D h =>
    rw [hcomp (loopCount_cupAt i D), halfTurnLin_compose, evaluate_compose, evaluate_compose,
      evaluate_halfTurnLin_cupAt, matchingEquiv_cupAt, evaluate_cupAt]
    exact h.comp (StrandShift.IsTurn.cup (Nat.le_of_lt_succ i.isLt))

/-- Planar matchings of `c` and `d` points exist when `c + d` is even. -/
theorem exists_matching (h : Even (c + d)) : Nonempty (PlanarMatching c d) := by
  have key (n k : ℕ) : Nonempty (PlanarMatching (n + 2 * k) n) := by
    induction k with
    | zero => exact ⟨PlanarMatching.id n⟩
    | succ k ih => exact ih.map (PlanarMatching.insertCap 0)
  obtain ⟨r, hr⟩ := h
  rcases le_total c d with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, d = c + 2 * k := ⟨r - c, by omega⟩
    exact (key c k).map PlanarMatching.reflect
  · obtain ⟨k, rfl⟩ : ∃ k, c = d + 2 * k := ⟨r - d, by omega⟩
    exact key d k

/-- Half turns in an algebra with a strand shift are the official half turns: `f'` is the half turn
of `f`, as elements between `c` and `d` strands, exactly when `f` is the value of some combination
of official diagrams and `f'` is the value of its official half turn. Here `c + d` is even, since
otherwise there are no diagrams and no element has a half turn. -/
theorem isTurn_iff {f f' : A} :
    S.IsTurn c d f f' ↔ Even (c + d) ∧ ∃ x : TemperleyLiebB.Diagram c d →₀ K,
      evaluate S c d x = f ∧ evaluate S d c (halfTurnLin x) = f' := by
  constructor
  · intro h
    induction h with
    | id c =>
      refine ⟨⟨c, rfl⟩, _, evaluate_id c, ?_⟩
      rw [← matchingEquiv_id, halfTurnLin_single, id_rotate, matchingEquiv_id, evaluate_id]
    | @cup c k h =>
      refine ⟨⟨c + 1, by omega⟩, _, evaluate_cupAt h, ?_⟩
      rw [← matchingEquiv_cupAt ⟨k, Nat.lt_succ_of_le h⟩, evaluate_halfTurnLin_cupAt]
    | @cap c k h =>
      refine ⟨⟨c + 1, by omega⟩, _, evaluate_capAt h, ?_⟩
      rw [← matchingEquiv_capAt ⟨k, Nat.lt_succ_of_le h⟩, evaluate_halfTurnLin_capAt]
    | comp _ _ hf hg =>
      obtain ⟨h₁, x, rfl, rfl⟩ := hf
      obtain ⟨h₂, y, rfl, rfl⟩ := hg
      exact ⟨by grind, TemperleyLiebB.compose δ x y, evaluate_compose x y,
        by rw [halfTurnLin_compose, evaluate_compose]⟩
    | add _ _ hf hg =>
      obtain ⟨h, x, rfl, rfl⟩ := hf
      obtain ⟨-, y, rfl, rfl⟩ := hg
      exact ⟨h, x + y, map_add _ _ _, by rw [map_add, map_add]⟩
    | smul a _ hf =>
      obtain ⟨h, x, rfl, rfl⟩ := hf
      exact ⟨h, a • x, map_smul _ _ _, by rw [map_smul, map_smul]⟩
  · rintro ⟨h, x, rfl, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero =>
      obtain ⟨D⟩ := exists_matching h
      simpa using (isTurn_evaluate_single (S := S) D).smul 0
    | add x y hx hy => simpa only [map_add] using hx.add hy
    | single D a =>
      obtain ⟨D, rfl⟩ := (matchingEquiv c d).surjective D
      simpa only [← map_smul, Finsupp.smul_single_one] using
        (isTurn_evaluate_single (S := S) D).smul a

end Published2.Links.StrandShift
