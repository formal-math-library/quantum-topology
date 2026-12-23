/-
The Khovanov–Rozansky complex along a chain of oriented code moves.
-/
import Canon.Lemmas.KhovanovRozansky.WiringPotential
import Canon.Lemmas.KhovanovRozansky.Moves.Shift
import Canon.Lemmas.Tangle.CodeMoves

/-!
# The complex of a tangle diagram along a chain of code moves

The invariance of the complex of factorizations of a marked oriented tangle diagram under the
Reidemeister moves is assembled here from the statements about the single moves.  Those statements
are about the complex of the dart wiring of a diagram code (`KhovanovRozansky.Raw.dartComplex`);
they are collected in one hypothesis, `KhovanovRozansky.DartMoves n`, so that this file does not
depend on their proofs.

A move of type I shifts the `ℤ/2`-grading once and changes the number of crossings by one, so the
complex of the dart wiring with the grading shifted once for every crossing
(`KhovanovRozansky.shiftedDartComplex`) is kept by every code move.

## Main results

* `KhovanovRozansky.DartMoves`: the statements about the single moves.
* `KhovanovRozansky.DartMoves.complexEquiv_of_isCodeMove`: a code move keeps the shifted complex.
* `KhovanovRozansky.DartMoves.complexEquiv_strict_of_eqvGen`: two marked oriented codes joined by
  a chain of code moves, with numbers of crossings of the same parity, have equivalent complexes.
-/

open MatrixFactorization CategoryTheory

namespace TangleB.RawPD

variable {a b : ℕ}

/-- Erasing crossings lowers the number of crossings by the number of erased ones. -/
theorem ErasesVia.numCrossings_eq {D' D : RawPD a b} {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r) :
    D'.numCrossings = D.numCrossings + cs.toFinset.card := by
  obtain ⟨-, hf, hcs, -, -⟩ := h
  have h1 : (Finset.univ.image f) = cs.toFinsetᶜ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl, List.mem_toFinset]
    rw [hcs c]
    push Not
    rfl
  have h2 : (Finset.univ.image f).card = D.numCrossings := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have h3 := Finset.card_compl cs.toFinset
  rw [Fintype.card_fin] at h3
  have h4 := Finset.card_le_univ cs.toFinset
  rw [Fintype.card_fin] at h4
  rw [h1] at h2
  omega

/-- Relabelled diagrams have the same number of crossings. -/
theorem IsoCarrying.numCrossings_eq {D D' : RawPD a b} {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (h : D.IsoCarrying D' dir dir') : D.numCrossings = D'.numCrossings := by
  obtain ⟨-, e, -⟩ := h
  simpa using Fintype.card_congr e

end TangleB.RawPD

namespace KhovanovRozansky

variable {a b : ℕ}

/-- The statements about the single moves, for the complexes of the dart wirings of tangle diagram
codes with the potential `∑ ± xᵢⁿ⁺¹`: the marks do not matter; erasing crossings of a code is
replacing them by the arcs through them; relabelling; at a curl the crossing may be replaced by
the arcs through it at the cost of one shift of the `ℤ/2`-grading; at a face with two sides, one
strand in front at both crossings, the two crossings may be replaced by the arcs through them;
and the strand in front of the other two may be moved across a face with three sides. -/
structure DartMoves (n : ℕ) : Prop where
  /-- The marks do not matter. -/
  marks : ∀ {a b : ℕ} (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p),
    ComplexEquiv (complex.strict n D o m ε hε) (dartComplex n D o ε)
  /-- Erasing crossings. -/
  erase : ∀ {a b : ℕ} {D D' : TangleB.RawPD a b} (o : D.Orientation) (o' : D'.Orientation)
    (cs : List D'.Crossing), cs.Nodup → D'.ErasesCarrying cs D o'.out o.out →
    ∀ (ε : Fin a ⊕ Fin b → Bool), (∀ p, o.out (Sum.inr p) = ε p) →
    ComplexEquiv (Raw.dartComplex n D o ε)
      (wiringComplex n (Raw.dartCodesErased D' o' cs) (Sum.inr : Fin a ⊕ Fin b → D'.Dart)
        (boundaryPotential n ε))
  /-- Relabelling. -/
  iso : ∀ {a b : ℕ} {D D' : TangleB.RawPD a b} (o : D.Orientation) (o' : D'.Orientation),
    D.IsoCarrying D' o.out o'.out → ∀ (ε : Fin a ⊕ Fin b → Bool),
    (∀ p, o.out (Sum.inr p) = ε p) →
      ComplexEquiv (Raw.dartComplex n D o ε) (Raw.dartComplex n D' o' ε)
  /-- Move I. -/
  curl : ∀ {a b : ℕ} (D : TangleB.RawPD a b) (o : D.Orientation) (ε : Fin a ⊕ Fin b → Bool),
    (∀ p, o.out (Sum.inr p) = ε p) → ∀ (c : D.Crossing) (j : ZMod 4),
    D.edge (Sum.inl (c, j)) = Sum.inl (c, j + 1) →
    ComplexEquiv (Raw.dartComplex n D o ε)
      (shiftIter 1 (wiringComplex n (Raw.dartCodesErased D o [c])
        (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε)))
  /-- Move II. -/
  bigon : ∀ {a b : ℕ} (D : TangleB.RawPD a b) (o : D.Orientation) (ε : Fin a ⊕ Fin b → Bool),
    (∀ p, o.out (Sum.inr p) = ε p) → ∀ x y : D.Crossing × ZMod 4, x.1 ≠ y.1 →
    D.edge (Sum.inl (x.1, x.2 + 1)) = Sum.inl y → D.edge (Sum.inl (y.1, y.2 + 1)) = Sum.inl x →
    D.isOver x ≠ D.isOver y →
    ComplexEquiv (Raw.dartComplex n D o ε)
      (wiringComplex n (Raw.dartCodesErased D o [x.1, y.1])
        (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε))
  /-- Move III. -/
  triangle : ∀ {a b : ℕ} (D : TangleB.RawPD a b) (o : D.Orientation) (ε : Fin a ⊕ Fin b → Bool),
    (∀ p, o.out (Sum.inr p) = ε p) → ∀ x y z : D.Crossing × ZMod 4, x.1 ≠ y.1 → y.1 ≠ z.1 →
    x.1 ≠ z.1 → D.edge (Sum.inl (x.1, x.2 + 1)) = Sum.inl y →
    D.edge (Sum.inl (y.1, y.2 + 1)) = Sum.inl z → D.edge (Sum.inl (z.1, z.2 + 1)) = Sum.inl x →
    D.isOver x = true → D.isOver z = false →
    ∀ (o' : (D.flipTriangle x y z).Orientation), (∀ d, o'.out d = o.out d) →
    ComplexEquiv (Raw.dartComplex n D o ε) (Raw.dartComplex n (D.flipTriangle x y z) o' ε)

/-- The complex of the dart wiring of an oriented code with the `ℤ/2`-grading shifted once for
every crossing: the object that the code moves keep. -/
noncomputable def shiftedDartComplex (n : ℕ) (ε : Fin a ⊕ Fin b → Bool)
    (X : Σ D : TangleB.RawPD a b, D.Orientation) :
    CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ :=
  shiftIter X.1.numCrossings (Raw.dartComplex n X.1 X.2 ε)

namespace DartMoves

variable {n : ℕ}

/-- A code move keeps the complex of the dart wiring, shifted once for every crossing. -/
theorem complexEquiv_of_isCodeMove (H : DartMoves n) (ε : Fin a ⊕ Fin b → Bool)
    {X Y : Σ D : TangleB.RawPD a b, D.Orientation} (h : TangleB.RawPD.IsCodeMove X Y)
    (hε : ∀ p, X.2.out (Sum.inr p) = ε p) :
    ComplexEquiv (shiftedDartComplex n ε X) (shiftedDartComplex n ε Y) := by
  have hεY : ∀ p, Y.2.out (Sum.inr p) = ε p := fun p => (h.out_inr p).trans (hε p)
  obtain ⟨D, o⟩ := X
  obtain ⟨D', o'⟩ := Y
  unfold shiftedDartComplex
  simp only at hε hεY ⊢
  rcases h with h | ⟨d, hd, h⟩ | ⟨p, q, hpq, h₁, h₂, hp, hq, h⟩ |
    ⟨p, q, s, hpq, hqs, hps, h₁, h₂, h₃, hp, hs, h⟩
  · -- relabelling
    rw [h.numCrossings_eq]
    exact (H.iso o o' h ε hε).shiftIter _
  · -- `D'` is `D` with a curl added
    have hnum : D'.numCrossings = D.numCrossings + 1 := by
      obtain ⟨f, r, hvia, -⟩ := h
      simpa using hvia.numCrossings_eq
    have e : ComplexEquiv (Raw.dartComplex n D' o' ε) (shiftIter 1 (Raw.dartComplex n D o ε)) :=
      (H.curl D' o' ε hεY d.1 d.2 hd).trans
        ((H.erase o o' [d.1] (List.nodup_singleton _) h ε hε).symm.shiftIter 1)
    refine ComplexEquiv.symm ((e.shiftIter _).trans ?_)
    rw [← shiftIter_add]
    exact complexEquiv_shiftIter_of_even _ ⟨D.numCrossings + 1, by omega⟩
  · -- `D'` is `D` with a bigon added
    have hnum : D'.numCrossings = D.numCrossings + 2 := by
      obtain ⟨f, r, hvia, -⟩ := h
      have := hvia.numCrossings_eq
      rwa [show ([p.1, q.1] : List D'.Crossing).toFinset.card = 2 by
        simp [Finset.card_pair hpq]] at this
    have e : ComplexEquiv (Raw.dartComplex n D' o' ε) (Raw.dartComplex n D o ε) :=
      (H.bigon D' o' ε hεY p q hpq h₁ h₂ (by rw [hp, hq]; simp)).trans
        (H.erase o o' [p.1, q.1] (by simp [hpq]) h ε hε).symm
    refine ComplexEquiv.symm ((e.shiftIter _).trans ?_)
    exact complexEquiv_shiftIter_of_even _ ⟨D.numCrossings + 1, by omega⟩
  · -- `D'` is `D` with a triangle flipped, relabelled
    let o₁ : (D.flipTriangle p q s).Orientation := o.flipTriangle h₁ h₂ h₃
    have ho₁ : ∀ d, o₁.out d = o.out d := fun _ => rfl
    have h' : (D.flipTriangle p q s).IsoCarrying D' o₁.out o'.out := by
      rwa [show o₁.out = o.out from funext ho₁]
    rw [show D.numCrossings = D'.numCrossings from h.numCrossings_eq]
    exact ((H.triangle D o ε hε p q s hpq hqs hps h₁ h₂ h₃ hp hs o₁ ho₁).trans
      (H.iso o₁ o' h' ε fun x => (ho₁ _).trans (hε x))).shiftIter _

/-- A chain of code moves and their inverses keeps the directions at the end points and the
shifted complex of the dart wiring. -/
theorem complexEquiv_of_eqvGen (H : DartMoves n) (ε : Fin a ⊕ Fin b → Bool)
    {X Y : Σ D : TangleB.RawPD a b, D.Orientation}
    (h : Relation.EqvGen TangleB.RawPD.IsCodeMove X Y) :
    ((∀ p, X.2.out (Sum.inr p) = ε p) ↔ ∀ p, Y.2.out (Sum.inr p) = ε p) ∧
      ((∀ p, X.2.out (Sum.inr p) = ε p) →
        ComplexEquiv (shiftedDartComplex n ε X) (shiftedDartComplex n ε Y)) := by
  induction h with
  | rel X Y h =>
    exact ⟨⟨fun hX p => (h.out_inr p).trans (hX p), fun hY p => (h.out_inr p).symm.trans (hY p)⟩,
      fun hX => H.complexEquiv_of_isCodeMove ε h hX⟩
  | refl X => exact ⟨Iff.rfl, fun _ => ComplexEquiv.refl _⟩
  | symm X Y _ ih => exact ⟨ih.1.symm, fun hY => (ih.2 (ih.1.mpr hY)).symm⟩
  | trans X Y Z _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun hX => (ih₁.2 hX).trans (ih₂.2 (ih₁.1.mp hX))⟩

/-- Two oriented codes joined by a chain of code moves and their inverses are directed alike at
the end points. -/
theorem out_inr_of_eqvGen {D D' : TangleB.RawPD a b} {o : D.Orientation} {o' : D'.Orientation}
    (h : Relation.EqvGen (TangleB.RawPD.IsCodeMove (a := a) (b := b)) ⟨D, o⟩ ⟨D', o'⟩)
    (p : Fin a ⊕ Fin b) : o'.out (Sum.inr p) = o.out (Sum.inr p) := by
  have key : ∀ X Y : Σ D : TangleB.RawPD a b, D.Orientation,
      Relation.EqvGen TangleB.RawPD.IsCodeMove X Y → Y.2.out (Sum.inr p) = X.2.out (Sum.inr p) := by
    intro X Y h
    induction h with
    | rel X Y h => exact h.out_inr p
    | refl X => rfl
    | symm X Y _ ih => exact ih.symm
    | trans X Y Z _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  exact key _ _ h

/-- **The complex along a chain of moves.**  Two marked oriented diagram codes whose raw codes are
joined by a chain of code moves and their inverses, and whose numbers of crossings have the same
parity, have equivalent complexes of factorizations.  The codes along the chain need not be
planar. -/
theorem complexEquiv_strict_of_eqvGen (H : DartMoves n) {D D' : TangleB.PD a b}
    (o : D.Orientation) (o' : D'.Orientation) (m : Marking D) (m' : Marking D')
    (hchain : Relation.EqvGen (TangleB.RawPD.IsCodeMove (a := a) (b := b))
      ⟨D.toRaw, o.toRaw⟩ ⟨D'.toRaw, o'.toRaw⟩)
    (hc : Even (D.numCrossings + D'.numCrossings)) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) (hε' : ∀ p, o'.out (Sum.inr p) = ε p) :
    ComplexEquiv (complex.strict n D o m ε hε) (complex.strict n D' o' m' ε hε') := by
  have e0 : ComplexEquiv (shiftIter D.numCrossings (Raw.dartComplex n D.toRaw o.toRaw ε))
      (shiftIter D'.numCrossings (Raw.dartComplex n D'.toRaw o'.toRaw ε)) :=
    (H.complexEquiv_of_eqvGen ε hchain).2 hε
  have e1 : ComplexEquiv (shiftIter D.numCrossings (Raw.dartComplex n D.toRaw o.toRaw ε))
      (shiftIter D.numCrossings (Raw.dartComplex n D'.toRaw o'.toRaw ε)) :=
    e0.trans (complexEquiv_shiftIter_of_even _ (by rwa [add_comm]))
  have e2 : ComplexEquiv (dartComplex n D o ε) (dartComplex n D' o' ε) := by
    have := e1.shiftIter D.numCrossings
    rw [← shiftIter_add, ← shiftIter_add, dartComplex_toRaw, dartComplex_toRaw] at this
    exact ((complexEquiv_shiftIter_of_even _ (j := 0) ⟨D.numCrossings, by omega⟩).trans this).trans
      (complexEquiv_shiftIter_of_even _ (k := 0) ⟨D.numCrossings, by omega⟩)
  exact ((H.marks D o m ε hε).trans e2).trans (H.marks D' o' m' ε hε').symm

end DartMoves

end KhovanovRozansky
