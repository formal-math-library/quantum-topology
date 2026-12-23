import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.FixedPieces
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.TwistedBasis

/-!
# The twisted pieces of the canonical basis

Every element of the canonical basis of a Cartan datum is given by an indecomposable piece of the
unfolded datum that the rotation fixes, with an isomorphism onto its image: its pairings with the
words are the traces for this twisted piece. These pieces are those of the elements of the canonical
basis of the unfolded datum that the rotation fixes.

* `FurtherTheorems.CanonicalBasis.FoldedPieces`: the rotation and its twisted pieces.
* `FurtherTheorems.CanonicalBasis.nonempty_foldedPieces`: they exist.
-/

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB QuantumGroup.PositivityRoute
open scoped RatFunc

variable {I : Type} [LinearOrder I] [Fintype I] (C : CartanDatum I) (ν : I → ℕ)

/-- The rotation of the words of the weight `μ` of the fibres, with twisted pieces for the words of
fibres and for the elements of the canonical basis. -/
structure FoldedPieces (μ : FoldVertex C → ℕ) where
  /-- The rotation. -/
  twist : Twist ((operatorLaws (unfold C) (pairing_unfold_self C)).wordHoms μ)
  /-- The rotation of the words. -/
  twist_obj : ∀ u, (twist.obj u).1 = u.1.map (rotation C)
  /-- The rotation of the variables. -/
  perm : Equiv.Perm (Var μ)
  /-- The rotation keeps the levels. -/
  perm_apply : ∀ x, (perm x).1 = rotation C x.1 ∧ ((perm x).2 : ℕ) = x.2
  /-- The rotation of the operators. -/
  twist_map : ∀ f, twist.map f = permOperators μ perm f
  /-- The words of fibres. -/
  word : Word ν → TwistedPiece twist
  /-- The piece of a word of fibres. -/
  toPiece_word : ∀ w u, u.1 = foldList C w.1 → (word w).toPiece =
    (operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece u
  /-- A word of fibres is fixed by the rotation. -/
  inv_word : ∀ w, (word w).inv = 1
  /-- The pieces of the canonical basis. -/
  piece : WeightBasis C ν → TwistedPiece twist
  /-- The pieces are not zero. -/
  idem_ne_zero : ∀ b, (piece b).idem ≠ 0
  /-- The pieces have scalar endomorphisms in degree `0`. -/
  exists_eq_smul : ∀ b, ∀ f ∈ (piece b).homs (piece b).toPiece 0, ∃ z : ℝ, f = z • (piece b).idem
  /-- The traces of a piece are the coefficients of Lusztig's form. -/
  twistTrace_piece : ∀ b w n, (piece b).twistTrace (word w) n =
    (realSeries (form C (b.1 : LusztigAlgebraB C) (mk C (LusztigFree.word w.1)))).coeff n
  /-- The elements of the canonical basis of the unfolded datum. -/
  lift : WeightBasis C ν → WeightBasis (unfold C) μ
  /-- The homomorphisms to the words are counted by the form of the unfolded datum. -/
  finrank_homs : ∀ b u n, (Module.finrank ℝ ((piece b).homs
    ((operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece u) n) : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form (unfold C) ((lift b).1 : LusztigAlgebraB _)
        (mk (unfold C) (LusztigFree.word u.1)))).coeff n
  /-- The image consists of the elements with the same pairings with a word and its rotation. -/
  exists_lift_eq : ∀ b' : WeightBasis (unfold C) μ,
    (∀ u : List (FoldVertex C), (∀ x, u.count x = μ x) →
      form (unfold C) (b'.1 : LusztigAlgebraB _)
          (mk (unfold C) (LusztigFree.word (u.map (rotation C)))) =
        form (unfold C) (b'.1 : LusztigAlgebraB _) (mk (unfold C) (LusztigFree.word u))) →
    ∃ b, lift b = b'

variable {ν}

/-- The twisted pieces exist. -/
theorem nonempty_foldedPieces {μ : FoldVertex C → ℕ} (hμ : μ = foldWeight C ν) :
    Nonempty (FoldedPieces C ν μ) := by
  subst hμ
  obtain ⟨J, _, P, b, hP, hs, hdec, hbinj, hw, hb, hhom⟩ :=
    exists_basicFamily_canonicalBasis (unfold C) (pairing_unfold_self C) (foldWeight C ν)
  have hw' := fun j => (hw (b j)).1 ⟨j, rfl⟩
  obtain ⟨e, he⟩ := exists_equiv_twistedPiece C hb hP hs hdec hw' hbinj
  choose R hR hRt using he
  exact ⟨{
    twist := wordTwist C ν
    twist_obj := fun _ => rfl
    perm := rotateVar C ν
    perm_apply := fun _ => ⟨rfl, rfl⟩
    twist_map := fun _ => rfl
    word := fibrePiece C
    toPiece_word := fun w u hu => by
      obtain rfl : u = foldWord C w := Subtype.ext hu
      rfl
    inv_word := fun _ => rfl
    piece := R
    idem_ne_zero := fun b => by
      rw [hR]
      exact hP.piece_idem_ne_zero _
    exists_eq_smul := fun b => by
      rw [hR]
      exact hs _
    twistTrace_piece := hRt
    lift := fun c => ⟨b (e c).1, hw' _⟩
    finrank_homs := fun b u n => by
      rw [hR]
      exact hhom _ u n
    exists_lift_eq := fun b' h => by
      obtain ⟨j, hj⟩ := (hw b'.1).2 b'.2
      have h1 := fixes_of_form_eq C hP hdec hw' hb hbinj hhom (j := j) (by
        rw [hj]
        exact h)
      exact ⟨e.symm ⟨j, h1⟩, Subtype.ext (by simpa using hj)⟩ }⟩

end FurtherTheorems.CanonicalBasis
