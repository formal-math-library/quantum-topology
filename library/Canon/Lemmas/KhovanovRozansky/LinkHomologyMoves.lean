/-
The link homology of Khovanov and Rozansky does not change under the moves of diagram codes.
-/
import Canon.Lemmas.KhovanovRozansky.LinkHomologyMarks
import Canon.Lemmas.KhovanovRozansky.Moves.AttachBraid
import Canon.Lemmas.KhovanovRozansky.Moves.BigonAntiparallel
import Canon.Lemmas.KhovanovRozansky.Moves.DartMoves
import Canon.Lemmas.MatrixFactorization.ShiftCohomology

/-!
# Invariance of the link homology

A chain of code moves between two oriented link diagrams gives an equivalence between the
complexes of factorizations of the two diagrams, each with its `ℤ/2`-grading shifted once for
every crossing.  The shift `⟨1⟩` exchanges the cohomology of a factorization in the two
parities.  So the homology of the two diagrams agrees one parity at a time when the numbers of
crossings have the same parity, and with the two parities exchanged otherwise; the link
homology, which is the sum over both parities, is the same for the two diagrams in both cases.

## Main results

* `MatrixFactorization.shiftFunctorCompCohomologyIso`: the cohomology of `M⟨1⟩` in one parity is
  the cohomology of `M` in the other, naturally in `M`.
* `KhovanovRozansky.nonempty_homology_linearEquiv_shiftIter`: the same for the homology of a
  complex of factorizations shifted `k` times.
* `KhovanovRozansky.nonempty_homology_linkComplex_linearEquiv_of_eqvGen`: two oriented link
  diagrams joined by a chain of code moves have the same homology one parity at a time, up to
  the exchange of the parities when the numbers of crossings differ by an odd number.
* `KhovanovRozansky.nonempty_linkHomology_linearEquiv_of_eqvGen`: they have isomorphic link
  homology.
-/

open CategoryTheory MatrixFactorization

namespace MatrixFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The cohomology of `M⟨1⟩` in parity `ε` is the cohomology of `M` in parity `ε + 1`, naturally
in the graded factorization `M`. -/
noncomputable def shiftFunctorCompCohomologyIso (ε : ZMod 2) (j : ℤ) :
    shiftFunctor ι n w ⋙ toHmfAll ι n w ⋙ cohomologyFunctor ε j ≅
      toHmfAll ι n w ⋙ cohomologyFunctor (ε + 1) j :=
  NatIso.ofComponents (fun M => (M.cohomologyShiftEquiv ε j).toModuleIso) (by
    intro X Y f
    ext x
    obtain ⟨x, rfl⟩ := GradedFactorization.cohomologyClass_surjective _ ε j x
    rfl)

end MatrixFactorization

namespace KhovanovRozansky

variable {κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ}

/-- The homology in parity `ε` of the complex of rational vector spaces of a complex of graded
factorizations with the shift `⟨1⟩` applied to every term is the homology in parity `ε + 1` of
that of the complex. -/
theorem nonempty_homology_linearEquiv_shift (X : CochainComplex (GradedFactorization κ n w) ℤ)
    (ε : ZMod 2) (i j : ℤ) :
    Nonempty
      ((((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (hmfComplex (((shiftFunctor κ n w).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X))).homology i ≃ₗ[ℚ]
        (((cohomologyFunctor (ε + 1) j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (hmfComplex X)).homology i) := by
  have e : ((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (hmfComplex (((shiftFunctor κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≅
      ((cohomologyFunctor (ε + 1) j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (hmfComplex X) :=
    (NatIso.mapHomologicalComplex (shiftFunctorCompCohomologyIso ε j) (ComplexShape.up ℤ)).app X
  exact ⟨((HomologicalComplex.homologyFunctor _ _ i).mapIso e).toLinearEquiv⟩

/-- The homology in parity `ε` of the complex of rational vector spaces of a complex of graded
factorizations shifted `k` times is the homology in parity `ε + k` of that of the complex. -/
theorem nonempty_homology_linearEquiv_shiftIter
    (X : CochainComplex (GradedFactorization κ n w) ℤ) (k : ℕ) (ε : ZMod 2) (i j : ℤ) :
    Nonempty
      ((((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (hmfComplex (shiftIter k X))).homology i ≃ₗ[ℚ]
        (((cohomologyFunctor (ε + k) j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (hmfComplex X)).homology i) := by
  induction k generalizing ε with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact ⟨LinearEquiv.refl _ _⟩
  | succ k ih =>
    rw [shiftIter_succ, Nat.cast_succ, add_comm (k : ZMod 2) 1, ← add_assoc]
    obtain ⟨e₁⟩ := nonempty_homology_linearEquiv_shift (shiftIter k X) ε i j
    obtain ⟨e₂⟩ := ih (ε + 1)
    exact ⟨e₁.trans e₂⟩

/-- Two families of vector spaces indexed by the two parities that agree up to a shift of the
parity have isomorphic sums. -/
theorem nonempty_prod_linearEquiv_of_add (A B : ZMod 2 → Type) [∀ ε, AddCommGroup (A ε)]
    [∀ ε, Module ℚ (A ε)] [∀ ε, AddCommGroup (B ε)] [∀ ε, Module ℚ (B ε)] (c : ZMod 2)
    (h : ∀ ε ε' : ZMod 2, ε' = ε + c → Nonempty (A ε ≃ₗ[ℚ] B ε')) :
    Nonempty ((A 0 × A 1) ≃ₗ[ℚ] (B 0 × B 1)) := by
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h2 c with rfl | rfl
  · obtain ⟨e₀⟩ := h 0 0 (by decide)
    obtain ⟨e₁⟩ := h 1 1 (by decide)
    exact ⟨e₀.prodCongr e₁⟩
  · obtain ⟨e₀⟩ := h 0 1 (by decide)
    obtain ⟨e₁⟩ := h 1 0 (by decide)
    exact ⟨(e₀.prodCongr e₁).trans (LinearEquiv.prodComm ℚ _ _)⟩

/-- **The complex of a link diagram under code moves, one parity at a time.**  Two oriented link
diagrams whose codes are joined by a chain of relabellings, of Reidemeister moves of codes and of
their inverses have complexes of rational vector spaces with isomorphic homology, for every `n`:
in the same parity when the numbers of crossings of the two diagrams have the same parity, and
in opposite parities otherwise. -/
theorem nonempty_homology_linkComplex_linearEquiv_of_eqvGen (n : ℕ) {D D' : Diagram.PD}
    (o : D.Orientation) (o' : D'.Orientation)
    (hchain : Relation.EqvGen (TangleB.RawPD.IsCodeMove (a := 0) (b := 0))
      ⟨(TangleB.PD.ofLinkCode D).toRaw, (linkOrientation D o).toRaw⟩
      ⟨(TangleB.PD.ofLinkCode D').toRaw, (linkOrientation D' o').toRaw⟩) (ε ε' : ZMod 2)
    (hε₂ : ε' = ε + ((D.numCrossings : ZMod 2) + (D'.numCrossings : ZMod 2))) (i j : ℤ) :
    Nonempty ((linkComplex n D o ε j).homology i ≃ₗ[ℚ] (linkComplex n D' o' ε' j).homology i) := by
  have H : DartMoves n :=
    DartMoves.of_local (wiringBigonParallel n) (wiringBigonAntiparallel n) (wiringBraidMixed n)
  have hε : ∀ p : Fin 0 ⊕ Fin 0, (linkOrientation D o).out (Sum.inr p) = false :=
    fun p => p.elim (fun i => i.elim0) fun i => i.elim0
  have hε' : ∀ p : Fin 0 ⊕ Fin 0, (linkOrientation D' o').out (Sum.inr p) = false :=
    fun p => p.elim (fun i => i.elim0) fun i => i.elim0
  have e₀ := (H.complexEquiv_of_eqvGen (fun _ => false) hchain).2 hε
  have m₁ := H.marks (TangleB.PD.ofLinkCode D) (linkOrientation D o)
    (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false) hε
  have m₂ := H.marks (TangleB.PD.ofLinkCode D') (linkOrientation D' o')
    (Marking.minimal (TangleB.PD.ofLinkCode D')) (fun _ => false) hε'
  obtain ⟨φ⟩ := ((m₁.shiftIter D.numCrossings).trans e₀).trans (m₂.shiftIter D'.numCrossings).symm
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  obtain ⟨a₁⟩ := nonempty_homology_linearEquiv_shiftIter
    (complex.strict n (TangleB.PD.ofLinkCode D) (linkOrientation D o)
      (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false) hε)
    D.numCrossings (ε + (D.numCrossings : ZMod 2)) i j
  obtain ⟨a₂⟩ := nonempty_homology_linearEquiv_shiftIter
    (complex.strict n (TangleB.PD.ofLinkCode D') (linkOrientation D' o')
      (Marking.minimal (TangleB.PD.ofLinkCode D')) (fun _ => false) hε')
    D'.numCrossings (ε + (D.numCrossings : ZMod 2)) i j
  obtain ⟨b₁⟩ := nonempty_complexCohomology_linearEquiv (Iso.refl _)
    (ε + (D.numCrossings : ZMod 2)) i j
    (K := hmfComplex (shiftIter D.numCrossings
      (complex.strict n (TangleB.PD.ofLinkCode D) (linkOrientation D o)
        (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false) hε)))
  obtain ⟨b₂⟩ := nonempty_complexCohomology_linearEquiv φ (ε + (D.numCrossings : ZMod 2)) i j
  rw [add_assoc, h2, add_zero] at a₁
  rw [← hε₂.trans (add_assoc _ _ _).symm] at a₂
  exact ⟨a₁.symm.trans ((b₁.symm.trans b₂).trans a₂)⟩

/-- **Invariance of the link homology under code moves.**  Two oriented link diagrams whose
codes are joined by a chain of relabellings, of Reidemeister moves of codes and of their inverses
have isomorphic link homology in every bidegree, for every `n`. -/
theorem nonempty_linkHomology_linearEquiv_of_eqvGen (n : ℕ) {D D' : Diagram.PD}
    (o : D.Orientation) (o' : D'.Orientation)
    (hchain : Relation.EqvGen (TangleB.RawPD.IsCodeMove (a := 0) (b := 0))
      ⟨(TangleB.PD.ofLinkCode D).toRaw, (linkOrientation D o).toRaw⟩
      ⟨(TangleB.PD.ofLinkCode D').toRaw, (linkOrientation D' o').toRaw⟩) (i j : ℤ) :
    Nonempty (linkHomology n D o i j ≃ₗ[ℚ] linkHomology n D' o' i j) :=
  nonempty_prod_linearEquiv_of_add (fun ε => (linkComplex n D o ε j).homology i)
    (fun ε => (linkComplex n D' o' ε j).homology i)
    ((D.numCrossings : ZMod 2) + (D'.numCrossings : ZMod 2)) fun ε ε' hε₂ =>
      nonempty_homology_linkComplex_linearEquiv_of_eqvGen n o o' hchain ε ε' hε₂ i j

end KhovanovRozansky
