/-
The lowest parts of elements of the algebra of words of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Relations
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.TripleWords

/-!
# Lowest parts of words

The triple of enhanced knot contact homology is built from the words of lowest degree: words in pure
chords of degree `0`, and such words with one mixed chord at the end or at the beginning.  These are
the values on all words of a ring map and of two maps to free modules over it.

## Main definitions

* `KnotContact.lowestRing`: the part of a word in pure chords of degree `0`.
* `KnotContact.lowestLeft`, `KnotContact.lowestRight`: the coefficients of the one mixed chord.

## Main results

* `KnotContact.lowestRing_pureWords`, `KnotContact.lowestLeft_mul_leftWords`,
  `KnotContact.lowestRight_rightWords_mul`: their values on the chains of the triple.
-/

open MulOpposite
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

section Eval

variable {X E : Type} [Ring E] (g : Multiplicative (ℤ × ℤ) →* E) (f : X → E)

/-- The ring map with given values on the classes and on the letters that sets `U` to one. -/
def evalWords : WordAlgebra ℤ[T;T⁻¹] X →+* E :=
  MonoidAlgebra.liftNCRingHom ((Int.castRingHom E).comp (LaurentPolynomial.eval₂ (.id ℤ) 1))
    (Monoid.Coprod.lift g (FreeMonoid.lift f)) fun _ _ => Int.cast_commute _ _

theorem evalWords_inl (γ : Multiplicative (ℤ × ℤ)) :
    evalWords g f (MonoidAlgebra.of _ _ (Monoid.Coprod.inl γ)) = g γ := by
  simp [evalWords]

theorem evalWords_chordLetter (x : X) :
    evalWords g f (MonoidAlgebra.of _ _ (chordLetter x)) = f x := by
  simp [evalWords, chordLetter]

theorem evalWords_smul (r : ℤ[T;T⁻¹]) (w : WordAlgebra ℤ[T;T⁻¹] X) :
    evalWords g f (r • w) = (LaurentPolynomial.eval₂ (.id ℤ) 1 r : ℤ) • evalWords g f w := by
  rw [Algebra.smul_def, map_mul, zsmul_eq_mul]
  congr 1
  simp [evalWords]

end Eval

section Triangular

variable {S M : Type} [Ring S] [AddCommGroup M] [Module S M]

/-- The endomorphism `(m, n) ↦ (s m + n v, ε n)`. -/
private def triangularEnd (s : S) (v : M) (ε : ℤ) : Module.End ℤ (M × ℤ) :=
  (AddMonoidHom.mk' (fun z => (s • z.1 + z.2 • v, ε * z.2)) fun z z' => by
    simp only [Prod.fst_add, Prod.snd_add, smul_add, add_smul, mul_add, Prod.mk_add_mk]
    rw [add_add_add_comm]).toIntLinearMap

private theorem triangularEnd_apply (s : S) (v : M) (ε : ℤ) (z : M × ℤ) :
    triangularEnd s v ε z = (s • z.1 + z.2 • v, ε * z.2) :=
  rfl

/-- The diagonal endomorphisms of a map to a ring. -/
private def diagonalEnd {G : Type} [Monoid G] (g : G →* S) : G →* Module.End ℤ (M × ℤ) where
  toFun γ := triangularEnd (g γ) 0 1
  map_one' := LinearMap.ext fun z => by
    rw [triangularEnd_apply, map_one, one_smul, smul_zero, add_zero, one_mul]
    rfl
  map_mul' γ δ := LinearMap.ext fun z => by
    rw [Module.End.mul_apply]
    simp only [triangularEnd_apply, map_mul, mul_smul, smul_zero, add_zero, one_mul]

end Triangular

variable {K : SpaceKnot} {p : Space}

/-- The classes of the torus in the free algebra. -/
private def classElement (A : Type) : Multiplicative (ℤ × ℤ) →* ChordAlgebra A :=
  (MonoidAlgebra.of ℤ _).comp Monoid.Coprod.inl

open Classical in
/-- A pure chord of degree `0` as a letter, and zero for the other chords. -/
private def lowestLetter (x : LinkChord K p) : ChordAlgebra (PureChord K p 0) :=
  if h : x.IsPure ∧ x.degree = 0 then wordElement (chordLetter ⟨x, h⟩) else 0

open Classical in
/-- A chord with the property `P` and of degree `n` as a basis element, zero for the others. -/
private def basisLetter {A : Type} [Ring A] (P : LinkChord K p → Prop) (n : ℕ) (x : LinkChord K p) :
    {x : LinkChord K p // P x ∧ x.degree = n} →₀ A :=
  if h : P x ∧ x.degree = n then Finsupp.single ⟨x, h⟩ 1 else 0

/-- The part of a combination of words in pure chords of degree `0`, with `U` set to one. -/
def lowestRing : WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) →+* ChordAlgebra (PureChord K p 0) :=
  evalWords (classElement _) lowestLetter

/-- Words acting on the free left module, a chord to `K` from the point being sent to itself. -/
private def leftEnd : WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) →+*
    Module.End ℤ ((ToKnotChord K p 0 →₀ ChordAlgebra (PureChord K p 0)) × ℤ) :=
  evalWords (diagonalEnd (classElement (PureChord K p 0))) fun x =>
    triangularEnd (lowestLetter x) (basisLetter LinkChord.IsToKnot 0 x) 0

/-- Words acting from the right on the free right module, a chord to the point from `K` being sent
to itself. -/
private def rightEnd : WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) →+*
    (Module.End ℤ ((FromKnotChord K p 1 →₀ ChordAlgebra (PureChord K p 0)) × ℤ))ᵐᵒᵖ :=
  evalWords ((diagonalEnd ((classElement (PureChord K p 0)).toOpposite
      fun γ δ => (Commute.all γ δ).map _)).toOpposite fun γ δ => (Commute.all γ δ).map _) fun x =>
    op (triangularEnd (op (lowestLetter x)) (basisLetter LinkChord.IsFromKnot 1 x) 0)

/-- The coefficients, on the left, of the chord to `K` from the point in the words with one such
chord, at the end. -/
def lowestLeft : WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) →+
    ToKnotChord K p 0 →₀ ChordAlgebra (PureChord K p 0) :=
  (AddMonoidHom.fst _ _).comp (AddMonoidHom.mk' (fun w => leftEnd w (0, 1)) fun w w' => by
    rw [map_add, LinearMap.add_apply])

/-- The coefficients, on the right, of the chord to the point from `K` in the words with one such
chord, at the beginning. -/
def lowestRight : WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) →+
    FromKnotChord K p 1 →₀ ChordAlgebra (PureChord K p 0) :=
  (AddMonoidHom.fst _ _).comp (AddMonoidHom.mk' (fun w => (rightEnd w).unop (0, 1)) fun w w' => by
    rw [map_add, unop_add, LinearMap.add_apply])

section Values

variable (w u : WordAlgebra ℤ[T;T⁻¹] (LinkChord K p))

theorem lowestRing_inl (γ : Multiplicative (ℤ × ℤ)) :
    lowestRing (K := K) (p := p) (MonoidAlgebra.of _ _ (Monoid.Coprod.inl γ)) =
      wordElement (Monoid.Coprod.inl γ) :=
  evalWords_inl _ _ γ

theorem lowestRing_chordLetter (c : PureChord K p 0) :
    lowestRing (MonoidAlgebra.of _ _ (chordLetter c.1)) = wordElement (chordLetter c) :=
  (evalWords_chordLetter _ _ c.1).trans (dif_pos c.2)

theorem lowestRing_chordLetter_eq_zero {x : LinkChord K p} (h : ¬(x.IsPure ∧ x.degree = 0)) :
    lowestRing (MonoidAlgebra.of _ _ (chordLetter x)) = 0 :=
  (evalWords_chordLetter _ _ x).trans (dif_neg h)

theorem lowestRing_smul (r : ℤ[T;T⁻¹]) :
    lowestRing (r • w) = (LaurentPolynomial.eval₂ (.id ℤ) 1 r : ℤ) • lowestRing w :=
  evalWords_smul _ _ r w

/-- Words act on the free left module by their lowest parts. -/
private theorem leftEnd_apply (m : ToKnotChord K p 0 →₀ ChordAlgebra (PureChord K p 0)) :
    leftEnd w (m, 0) = (lowestRing w • m, 0) := by
  induction w using WordAlgebra.induction generalizing m with
  | inl γ =>
    rw [leftEnd, evalWords_inl, lowestRing_inl]
    refine (triangularEnd_apply _ _ _ _).trans ?_
    rw [smul_zero, add_zero, mul_zero]
    rfl
  | letter x =>
    rw [leftEnd, evalWords_chordLetter, lowestRing, evalWords_chordLetter]
    refine (triangularEnd_apply _ _ _ _).trans ?_
    rw [zero_smul, add_zero, mul_zero]
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, hb, ha, map_mul]
    exact congrArg (·, 0) (mul_smul (lowestRing a) (lowestRing b) m).symm
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, hb, ha, map_add, add_smul, Prod.mk_add_mk, add_zero]
  | smul r a ha =>
    rw [leftEnd, evalWords_smul, lowestRing_smul, LinearMap.smul_apply, ← leftEnd, ha, smul_assoc,
      Prod.smul_mk, smul_zero]

/-- Words act on the free right module by their lowest parts. -/
private theorem rightEnd_apply (m : FromKnotChord K p 1 →₀ ChordAlgebra (PureChord K p 0)) :
    (rightEnd w).unop (m, 0) = (op (lowestRing w) • m, 0) := by
  induction w using WordAlgebra.induction generalizing m with
  | inl γ =>
    rw [rightEnd, evalWords_inl, lowestRing_inl]
    refine (triangularEnd_apply _ _ _ _).trans ?_
    rw [smul_zero, add_zero, mul_zero]
    rfl
  | letter x =>
    rw [rightEnd, evalWords_chordLetter, lowestRing, evalWords_chordLetter]
    refine (triangularEnd_apply _ _ _ _).trans ?_
    rw [zero_smul, add_zero, mul_zero]
  | mul a b ha hb =>
    rw [map_mul, unop_mul, Module.End.mul_apply, ha, hb, map_mul, op_mul]
    exact congrArg (·, 0) (mul_smul (op (lowestRing b)) (op (lowestRing a)) m).symm
  | add a b ha hb =>
    rw [map_add, unop_add, LinearMap.add_apply, hb, ha, map_add, op_add, add_smul, Prod.mk_add_mk,
      add_zero]
  | smul r a ha =>
    rw [rightEnd, evalWords_smul, lowestRing_smul, unop_smul, LinearMap.smul_apply, ← rightEnd, ha,
      op_smul, smul_assoc, Prod.smul_mk, smul_zero]

/-- The coefficient of the chord to `K` from the point at the end of a word. -/
theorem lowestLeft_mul_chordLetter (b : ToKnotChord K p 0) :
    lowestLeft (w * MonoidAlgebra.of _ _ (chordLetter b.1)) =
      Finsupp.single b (lowestRing w) := by
  have h : leftEnd (K := K) (p := p) (MonoidAlgebra.of _ _ (chordLetter b.1)) (0, 1) =
      (Finsupp.single b 1, 0) := by
    rw [leftEnd, evalWords_chordLetter]
    refine (triangularEnd_apply _ _ _ _).trans ?_
    rw [smul_zero, zero_add, one_smul, zero_mul, basisLetter, dif_pos b.2]
  refine (congrArg Prod.fst (?_ : leftEnd _ (0, 1) =
    (lowestRing w • Finsupp.single b 1, 0))).trans ?_
  · rw [map_mul, Module.End.mul_apply, h, leftEnd_apply]
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- There is no coefficient if another letter is at the end. -/
theorem lowestLeft_mul_chordLetter_eq_zero {x : LinkChord K p}
    (h : ¬(x.IsToKnot ∧ x.degree = 0)) :
    lowestLeft (w * MonoidAlgebra.of _ _ (chordLetter x)) = 0 := by
  have h1 : leftEnd (K := K) (p := p) (MonoidAlgebra.of _ _ (chordLetter x)) (0, 1) = 0 := by
    rw [leftEnd, evalWords_chordLetter]
    refine (triangularEnd_apply _ _ _ _).trans ?_
    rw [smul_zero, zero_add, one_smul, zero_mul, basisLetter, dif_neg h]
    rfl
  refine (congrArg Prod.fst (?_ : leftEnd _ (0, 1) = 0))
  rw [map_mul, Module.End.mul_apply, h1, map_zero]

/-- The coefficient of the chord to the point from `K` at the beginning of a word. -/
theorem lowestRight_chordLetter_mul (c : FromKnotChord K p 1) :
    lowestRight (MonoidAlgebra.of _ _ (chordLetter c.1) * w) =
      Finsupp.single c (lowestRing w) := by
  have h : (rightEnd (K := K) (p := p) (MonoidAlgebra.of _ _ (chordLetter c.1))).unop (0, 1) =
      (Finsupp.single c 1, 0) := by
    rw [rightEnd, evalWords_chordLetter]
    refine (triangularEnd_apply _ _ _ _).trans ?_
    rw [smul_zero, zero_add, one_smul, zero_mul, basisLetter, dif_pos c.2]
  refine (congrArg Prod.fst (?_ : (rightEnd _).unop (0, 1) =
    (op (lowestRing w) • Finsupp.single c 1, 0))).trans ?_
  · rw [map_mul, unop_mul, Module.End.mul_apply, h, rightEnd_apply]
  · rw [Finsupp.smul_single, op_smul_eq_mul, one_mul]

/-- There is no coefficient if another letter is at the beginning. -/
theorem lowestRight_chordLetter_mul_eq_zero {x : LinkChord K p}
    (h : ¬(x.IsFromKnot ∧ x.degree = 1)) :
    lowestRight (MonoidAlgebra.of _ _ (chordLetter x) * w) = 0 := by
  have h1 : (rightEnd (K := K) (p := p) (MonoidAlgebra.of _ _ (chordLetter x))).unop (0, 1) =
      0 := by
    rw [rightEnd, evalWords_chordLetter]
    refine (triangularEnd_apply _ _ _ _).trans ?_
    rw [smul_zero, zero_add, one_smul, zero_mul, basisLetter, dif_neg h]
    rfl
  refine (congrArg Prod.fst (?_ : (rightEnd _).unop (0, 1) = 0))
  rw [map_mul, unop_mul, Module.End.mul_apply, h1, map_zero]

end Values

section Words

variable {P : LinkChord K p → Prop}

theorem pureWords_inl (γ : Multiplicative (ℤ × ℤ)) :
    pureWords (P := P) (wordElement (Monoid.Coprod.inl γ)) =
      MonoidAlgebra.of _ _ (Monoid.Coprod.inl γ) := by
  simp [pureWords, wordElement]

theorem pureWords_chordLetter (c : {c // P c}) :
    pureWords (wordElement (chordLetter c)) = MonoidAlgebra.of _ _ (chordLetter c.1) := by
  simp [pureWords, wordElement, chordLetter]

/-- The lowest part of a combination of words in pure chords of degree `0`. -/
theorem lowestRing_pureWords (z : ChordAlgebra (PureChord K p 0)) :
    lowestRing (pureWords z) = z := by
  induction z using WordAlgebra.induction with
  | inl γ => exact (congrArg lowestRing (pureWords_inl γ)).trans (lowestRing_inl γ)
  | letter c =>
    exact (congrArg lowestRing (pureWords_chordLetter c)).trans (lowestRing_chordLetter c)
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, ha]

/-- The lowest part of a combination of words in pure chords. -/
theorem lowestRing_pureWords_eq_toDegreeZero (z : ChordAlgebra (AnyPureChord K p)) :
    lowestRing (pureWords z) = toDegreeZero z := by
  induction z using WordAlgebra.induction with
  | inl γ =>
    refine ((congrArg lowestRing (pureWords_inl γ)).trans (lowestRing_inl γ)).trans ?_
    simp [toDegreeZero, wordElement]
  | letter c =>
    refine (congrArg lowestRing (pureWords_chordLetter c)).trans ?_
    by_cases h : c.1.degree = 0
    · refine (lowestRing_chordLetter ⟨c.1, c.2, h⟩).trans ?_
      simp [toDegreeZero, chordLetter, h]
    · refine (lowestRing_chordLetter_eq_zero fun h' => h h'.2).trans ?_
      simp [toDegreeZero, chordLetter, h]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]

theorem leftWords_single (b : ToKnotChord K p 0) (r : ChordAlgebra (PureChord K p 0)) :
    leftWords (Finsupp.single b r) = pureWords r * MonoidAlgebra.of _ _ (chordLetter b.1) :=
  Finsupp.sum_single_index (by rw [map_zero, zero_mul])

theorem leftWords_add (x y : ToKnotChord K p 0 →₀ ChordAlgebra (PureChord K p 0)) :
    leftWords (x + y) = leftWords x + leftWords y :=
  Finsupp.sum_add_index' (fun b => by rw [map_zero, zero_mul]) fun b r s => by
    rw [map_add, add_mul]

theorem rightWords_single (c : FromKnotChord K p 1) (s : ChordAlgebra (PureChord K p 0)) :
    rightWords (Finsupp.single c s) = MonoidAlgebra.of _ _ (chordLetter c.1) * pureWords s :=
  Finsupp.sum_single_index (by rw [map_zero, mul_zero])

theorem rightWords_add (x y : FromKnotChord K p 1 →₀ ChordAlgebra (PureChord K p 0)) :
    rightWords (x + y) = rightWords x + rightWords y :=
  Finsupp.sum_add_index' (fun b => by rw [map_zero, mul_zero]) fun b r s => by
    rw [map_add, mul_add]

/-- The coefficients of a multiple of words with a chord to `K` from the point at the end. -/
theorem lowestLeft_mul_leftWords (w : WordAlgebra ℤ[T;T⁻¹] (LinkChord K p))
    (x : ToKnotChord K p 0 →₀ ChordAlgebra (PureChord K p 0)) :
    lowestLeft (w * leftWords x) = lowestRing w • x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [leftWords]
  | add x y hx hy => rw [leftWords_add, mul_add, map_add, hx, hy, smul_add]
  | single b r =>
    rw [leftWords_single, ← mul_assoc, lowestLeft_mul_chordLetter, map_mul, lowestRing_pureWords,
      Finsupp.smul_single, smul_eq_mul]

/-- The coefficients of a multiple of words with a chord to the point from `K` at the beginning. -/
theorem lowestRight_rightWords_mul (w : WordAlgebra ℤ[T;T⁻¹] (LinkChord K p))
    (y : FromKnotChord K p 1 →₀ ChordAlgebra (PureChord K p 0)) :
    lowestRight (rightWords y * w) = op (lowestRing w) • y := by
  induction y using Finsupp.induction_linear with
  | zero => simp [rightWords]
  | add x y hx hy =>
    rw [rightWords_add, add_mul, map_add, hx, hy]
    exact (smul_add (op (lowestRing w)) x y).symm
  | single c s =>
    rw [rightWords_single, mul_assoc, lowestRight_chordLetter_mul, map_mul, lowestRing_pureWords,
      Finsupp.smul_single, op_smul_eq_mul]

end Words

end KnotContact

end
