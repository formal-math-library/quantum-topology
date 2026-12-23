/-
The summands of one-summand, stacked, moved and crossing complexes.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.SignedCrossing
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift
import Canon.Lemmas.BarNatan.JonesWenzl.AboveShift
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands

/-!
# The summands of complexes of words

To a complex of tangles we attach the degrees, planar diagrams, numbers of circles and quantum
shifts of its summands, and compute them for the complexes of which words are made.

## Main results

* `FoamCat.summandData_oneSummand`, `FoamCat.summandData_stackComplex`,
  `FoamCat.summandData_signedCrossing`, `FoamCat.summandData_shiftedComplex`.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {a b c n : ℕ}

/-- The degree, diagram, number of circles and shift of each summand. -/
def summandData (K : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ) :
    Set (ℤ × Diagram a b × ℕ × ℤ) :=
  Set.range fun x : ComplexSummand K =>
    ((x.1 : ℤ), ((K.X x.1).X x.2).smoothing.toDiagram, ((K.X x.1).X x.2).smoothing.loopCount,
      ((K.X x.1).X x.2).shift)

/-- The data of a stack of two summands. -/
def stackData (x : ℤ × Diagram b c × ℕ × ℤ) (y : ℤ × Diagram a b × ℕ × ℤ) :
    ℤ × Diagram a c × ℕ × ℤ :=
  (x.1 + y.1, y.2.1.comp x.2.1, x.2.2.1 + y.2.2.1 + y.2.1.loops x.2.1, x.2.2.2 + y.2.2.2)

/-- A complex of one summand has that summand. -/
theorem summandData_oneSummand [Nontrivial R] (r : ℤ) (X : ShiftedDotted R (a + b)) :
    summandData (oneSummand (ComplexShape.up ℤ) r X) =
      {(r, X.smoothing.toDiagram, X.smoothing.loopCount, X.shift)} := by
  ext y
  constructor
  · rintro ⟨⟨⟨p, hp⟩, x⟩, rfl⟩
    obtain rfl : p = r := x.down
    rfl
  · rintro rfl
    exact ⟨⟨⟨r, not_isZero_of_summand (M := (oneSummand (ComplexShape.up ℤ) r X).X r) ⟨rfl⟩⟩,
      ⟨rfl⟩⟩, rfl⟩

/-- The summands of a stack are the stacks of summands. -/
theorem summandData_stackComplex [Nontrivial R]
    {X : CochainComplex (Mat_ (ShiftedDotted R (b + c))) ℤ}
    {Y : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ} (hX : boundedAbove X)
    (hY : boundedAbove Y) :
    summandData (stackComplex (Or.inl rfl) X Y hX hY) =
      Set.image2 stackData (summandData X) (summandData Y) := by
  ext y
  constructor
  · rintro ⟨⟨⟨p, hp⟩, w, hw⟩, rfl⟩
    refine ⟨_, ⟨w 0, rfl⟩, _, ⟨w 1, rfl⟩, ?_⟩
    have e : (((stackComplex (Or.inl rfl) X Y hX hY).X p).X ⟨w, hw⟩) =
        stackObj ((X.X (w 0).1).X (w 0).2) ((Y.X (w 1).1).X (w 1).2) :=
      congrArg (stackOp a b c R).obj (funext fun i => match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl)
    refine Prod.ext ((Fin.sum_univ_two _).symm.trans hw) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (toDiagram_stackObj _ _).symm.trans (congrArg (·.smoothing.toDiagram) e.symm)
    · exact (loopCount_stackObj _ _).symm.trans (congrArg (·.smoothing.loopCount) e.symm)
    · exact (shift_stackObj _ _).symm.trans (congrArg ShiftedDotted.shift e.symm)
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
    let w : ∀ i, ComplexSummand (stackFamily X Y i) := fun
      | ⟨0, _⟩ => x
      | ⟨1, _⟩ => z
    let v : ((stackComplex (Or.inl rfl) X Y hX hY).X ((x.1 : ℤ) + z.1)).ι :=
      ⟨w, Fin.sum_univ_two fun i => ((w i).1 : ℤ)⟩
    have e : ((stackComplex (Or.inl rfl) X Y hX hY).X _).X v =
        stackObj ((X.X x.1).X x.2) ((Y.X z.1).X z.2) :=
      congrArg (stackOp a b c R).obj (funext fun i => match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl)
    refine ⟨⟨⟨_, not_isZero_of_summand v⟩, v⟩, Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · exact (congrArg (·.smoothing.toDiagram) e).trans (toDiagram_stackObj _ _)
    · exact (congrArg (·.smoothing.loopCount) e).trans (loopCount_stackObj _ _)
    · exact (congrArg ShiftedDotted.shift e).trans (shift_stackObj _ _)

/-- The only summand of an embedded object is that object. -/
theorem embedding_summand {k : ℕ} (M : Mat_ (ShiftedDotted R k)) (Y : ShiftedDotted R k)
    (h : M = (Mat_.embedding (ShiftedDotted R k)).obj Y) :
    (∀ i, M.X i = Y) ∧ Nonempty M.ι := by
  subst h
  exact ⟨fun _ => rfl, ⟨PUnit.unit⟩⟩

/-- The complex of a crossing has its two smoothings, in adjacent degrees. -/
theorem summandData_signedCrossing [Nontrivial R] (i : ℕ) (h : i + 1 < n) (o : Bool) (s : ℤ)
    {p q : ℤ} (hpq : (ComplexShape.up ℤ).Rel p q) :
    summandData (signedCrossing R i h o s hpq) =
      {(p, crossingDiagram i h o false, 0, s), (q, crossingDiagram i h o true, 0, s + 1)} := by
  have hne : q ≠ p := fun e => by simp [ComplexShape.up] at hpq; omega
  have h0 : (signedCrossing R i h o s hpq).X p =
      (Mat_.embedding (ShiftedDotted R (n + n))).obj (crossingObj R i h o false s) := dif_pos rfl
  have h1 : (signedCrossing R i h o s hpq).X q =
      (Mat_.embedding (ShiftedDotted R (n + n))).obj (crossingObj R i h o true (s + 1)) := by
    dsimp only [signedCrossing, twoTermOf, HomologicalComplex.double]
    rw [if_neg hne, if_pos rfl]
  ext y
  constructor
  · rintro ⟨⟨⟨d, hd⟩, x⟩, rfl⟩
    have hd' : d = p ∨ d = q := by
      by_contra h'
      rw [not_or] at h'
      exact hd (HomologicalComplex.isZero_double_X _ hpq _ h'.1 h'.2)
    rcases hd' with rfl | rfl
    · left
      simp only [(embedding_summand _ _ h0).1 x, toDiagram_crossingObj, loopCount_crossingObj,
        shift_crossingObj]
    · right
      simp only [(embedding_summand _ _ h1).1 x, toDiagram_crossingObj, loopCount_crossingObj,
        shift_crossingObj]
      exact Set.mem_singleton _
  · rintro (rfl | rfl)
    · obtain ⟨hx, ⟨x⟩⟩ := embedding_summand _ _ h0
      exact ⟨⟨⟨p, not_isZero_of_summand x⟩, x⟩,
        by simp [hx x, toDiagram_crossingObj, loopCount_crossingObj, shift_crossingObj]⟩
    · obtain ⟨hx, ⟨x⟩⟩ := embedding_summand _ _ h1
      exact ⟨⟨⟨q, not_isZero_of_summand x⟩, x⟩,
        by simp [hx x, toDiagram_crossingObj, loopCount_crossingObj, shift_crossingObj]⟩

/-- A moved complex has the moved summands. -/
theorem summandData_shiftedComplex [Nontrivial R] (h q : ℤ)
    (K : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ) :
    summandData (shiftedComplex (ShiftedDotted.shiftBy R (a + b) q) h (Or.inl rfl) K) =
      (fun x => (x.1 + h, x.2.1, x.2.2.1, x.2.2.2 + q)) '' summandData K := by
  ext y
  constructor
  · rintro ⟨⟨⟨p, hp⟩, x⟩, rfl⟩
    refine ⟨_, ⟨⟨⟨p - h, not_isZero_of_summand (M := K.X (p - h)) x⟩, x⟩, rfl⟩, ?_⟩
    exact Prod.ext (sub_add_cancel p h) rfl
  · rintro ⟨_, ⟨⟨⟨p, hp⟩, x⟩, rfl⟩, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r, p = r - h := ⟨p + h, (add_sub_cancel_right p h).symm⟩
    exact ⟨⟨⟨r, not_isZero_of_summand (M := (shiftedComplex (ShiftedDotted.shiftBy R (a + b) q) h
      (Or.inl rfl) K).X r) x⟩, x⟩, Prod.ext (sub_add_cancel r h).symm rfl⟩

end FoamCat

end
