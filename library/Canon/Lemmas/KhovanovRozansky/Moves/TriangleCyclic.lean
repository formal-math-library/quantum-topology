/-
Move III for the local wiring of a triangle whose sides are directed around it.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.BigonStrand
import Canon.Lemmas.KhovanovRozansky.Moves.BraidMixed
import Canon.Lemmas.KhovanovRozansky.Moves.TriangleLocal

/-!
# Move III for a triangle with sides directed around it

When the three sides of a triangle of a tangle diagram are directed around it, the three strands
cannot be drawn as a braid, and move III does not come from the braid relation alone.  A pair of
opposite crossings of two of the strands is created next to the triangle; one of the two new
crossings and two of the old ones form a triangle whose sides are not directed around it, so the
braid relation applies; afterwards two crossings of opposite signs bound a face with two sides,
and they are removed.  The two strands of the pair have opposite directions, and the face that
is created and the face that is removed are directed around in opposite senses, so both forms of
move II for strands with opposite directions are used.

Every step is locality, a contraction of an arc or a reordering, on wirings with at most five
crossings whose variables are numbered; the conditions on the numberings are decided.

* `KhovanovRozansky.WiringBigonAntiparallelMirror n`: move II for two strands with opposite
  directions, the face between the crossings directed the other way; it is the statement of
  `KhovanovRozansky.WiringBigonAntiparallel.mirror`, which derives it from
  `KhovanovRozansky.WiringBigonAntiparallel n` by turning the two crossings over.
* `KhovanovRozansky.WiringCalculus.complexEquiv_wiringComplex_cyclic_false`,
  `KhovanovRozansky.WiringCalculus.complexEquiv_wiringComplex_cyclic_true`: move III in strand
  form for the two senses in which the sides are directed around the triangle.
* `KhovanovRozansky.Triangle.complexEquiv_codes_flipped`: move III for the local wiring of every
  triangle whose three strands lie in three layers.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {ι : Type} {n : ℕ}

/-- Move II on wirings for `sl(n)`, two strands with opposite directions, in the position in
which the right strand runs upwards, from `0` to `2`, and the left strand downwards, from `1` to
`3`; they cross twice, with the signs `s` (lower crossing) and `!s` (upper crossing); between the
crossings the strand from `0` carries the variable `4` and the strand from `1` the variable `5`.
Over the four ends the complex is that of the two arcs from `0` to `2` and from `1` to `3`.  The
wiring is that of `KhovanovRozansky.WiringBigonAntiparallel n` with both crossings turned
over. -/
def WiringBigonAntiparallelMirror (n : ℕ) : Prop :=
  ∀ s : Bool, ComplexEquiv
    (wiringComplex n [PieceCode.crossing s (3 : Fin 6) 4 5 0, .crossing (!s) 2 5 4 1]
      (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (strandPotential n 2))
    (wiringComplex n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] id (strandPotential n 2))

/-- Move II for two strands with opposite directions, with the boundary written out. -/
theorem WiringBigonAntiparallel.vec (hIIb : WiringBigonAntiparallel n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing s (4 : Fin 6) 3 0 5, .crossing (!s) 5 2 1 4]
        (![0, 1, 2, 3] : Fin 4 → Fin 6) (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin 4) 2, .arc 1 3] id (strandPotential n 2)) := by
  have h := hIIb s
  rwa [castLE_four_six] at h

/-- Move II for two strands with opposite directions, with the boundary written out, the lower
crossing having the sign `!s` and the upper crossing the sign `s`. -/
theorem WiringBigonAntiparallel.vec_not (hIIb : WiringBigonAntiparallel n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing (!s) (4 : Fin 6) 3 0 5, .crossing s 5 2 1 4]
        (![0, 1, 2, 3] : Fin 4 → Fin 6) (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin 4) 2, .arc 1 3] id (strandPotential n 2)) := by
  have h := hIIb.vec (!s)
  rwa [Bool.not_not] at h

/-- Move II for two strands with opposite directions in the other position, with the boundary
written out. -/
theorem WiringBigonAntiparallelMirror.vec (hIIb' : WiringBigonAntiparallelMirror n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing s (3 : Fin 6) 4 5 0, .crossing (!s) 2 5 4 1]
        (![0, 1, 2, 3] : Fin 4 → Fin 6) (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin 4) 2, .arc 1 3] id (strandPotential n 2)) := by
  have h := hIIb' s
  rwa [castLE_four_six] at h

/-- Move II for two strands with opposite directions in the other position, with the boundary
written out, the lower crossing having the sign `!s` and the upper crossing the sign `s`. -/
theorem WiringBigonAntiparallelMirror.vec_not (hIIb' : WiringBigonAntiparallelMirror n)
    (s : Bool) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing (!s) (3 : Fin 6) 4 5 0, .crossing s 2 5 4 1]
        (![0, 1, 2, 3] : Fin 4 → Fin 6) (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin 4) 2, .arc 1 3] id (strandPotential n 2)) := by
  have h := hIIb'.vec (!s)
  rwa [Bool.not_not] at h

/-- Move III for three strands in three layers, with the boundary written out. -/
theorem WiringBraidMixed.vec (hbraid : WiringBraidMixed n) (s₁ s₂ s₃ : Bool)
    (hs : ¬ (s₁ ≠ s₂ ∧ s₂ ≠ s₃)) :
    ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing s₁ (6 : Fin 9) 7 1 0, .crossing s₂ 8 5 2 7, .crossing s₃ 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing s₃ (6 : Fin 9) 7 2 1, .crossing s₂ 3 8 6 0, .crossing s₁ 4 5 7 8]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) := by
  have h := hbraid s₁ s₂ s₃ hs
  rwa [castLE_six_nine] at h

/-- **From three strands in strand form to wirings with arcs.**  Let `L` and `L'` be wirings over
finitely many variables that consist, up to the order of their factors, of arcs from variables
`p x` to the variables `x` of a list `xs` and of other codes; let the contraction of these arcs
turn them, in suitable names `σ`, `σ'` of the remaining nine variables, into rearrangements of
wirings `A` and `B`, the six ends being placed by the same map.  If `A` and `B` have equivalent
complexes over the six ends, so have `L` and `L'`.  The conditions are gathered in seven
hypotheses, each of which is decidable for explicit wirings. -/
theorem WiringCalculus.complexEquiv_of_threeStrands (C : WiringCalculus n) [Fintype ι]
    [DecidableEq ι] (L L' l l' : List (PieceCode ι)) (A B : List (PieceCode (Fin 9)))
    (j : Fin (3 + 3) → ι) (f : Fin (3 + 3) → Fin 9) (e e' : Fin 9 → ι) (σ σ' : ι → Fin 9)
    (xs : List ι) (p : ι → ι)
    (hAB : ComplexEquiv (wiringComplex n A f (strandPotential n 3))
      (wiringComplex n B f (strandPotential n 3)))
    (h₁ : Function.Injective f ∧ Function.Injective e ∧ Function.Injective e' ∧
      (∀ x, σ (e x) = x) ∧ ∀ x, σ' (e' x) = x)
    (h₂ : xs.Nodup ∧ ∀ x ∈ xs, p x ∉ xs)
    (h₂' : (∀ x ∈ xs, σ (p x) = σ x) ∧ ∀ x ∈ xs, σ' (p x) = σ' x)
    (h₂'' : (∀ x, x ∈ xs ↔ ∀ y, e y ≠ x) ∧ ∀ x, x ∈ xs ↔ ∀ y, e' y ≠ x)
    (h₃ : (∀ i, j i = e (f i)) ∧ ∀ i, j i = e' (f i))
    (h₄ : L.Perm (xs.map (fun x => PieceCode.arc (p x) x) ++ l) ∧
      L'.Perm (xs.map (fun x => PieceCode.arc (p x) x) ++ l') ∧
      (l.map (PieceCode.map σ)).Perm A ∧ (l'.map (PieceCode.map σ')).Perm B)
    (h₅ : (∀ v, wiringWeight L v = strandWeight j v) ∧
      ∀ v, wiringWeight L' v = strandWeight j v) :
    ComplexEquiv (wiringComplex n L j (strandPotential n 3))
      (wiringComplex n L' j (strandPotential n 3)) := by
  obtain ⟨hf, he, he', hσe, hσe'⟩ := h₁
  obtain ⟨hxs, hpk⟩ := h₂
  obtain ⟨hp, hp'⟩ := h₂'
  obtain ⟨hmem, hmem'⟩ := h₂''
  obtain ⟨hj, hj'⟩ := h₃
  obtain ⟨hL, hL', hA, hB⟩ := h₄
  obtain ⟨hw, hw'⟩ := h₅
  obtain rfl : j = e ∘ f := funext hj
  have hff : e ∘ f = e' ∘ f := funext hj'
  have harc : (fun x => PieceCode.arc (p x) x) = parentArc p fun _ => true := rfl
  rw [harc] at hL hL'
  exact C.complexEquiv_of_strandForm e e' he he' σ σ' hσe hσe' xs xs hxs hxs hmem hmem' p p
    (fun _ => true) (fun _ => true) hp hp' hpk hpk _ _ hf hf hff (strandPotential n 3) l l'
    L L' _ _ hL hL' hA hB (wiringPiece_fst_eq_rename_strandPotential L _ hw)
    (wiringPiece_fst_eq_rename_strandPotential L' _ hw') 0 hAB

/-- **Move III for a triangle with sides directed around it, in strand form.**  Three strands
run from `0` to `4`, from `1` to `5` and from `2` to `3`; each pair crosses once, and the edges
`6`, `7`, `8` between the crossings bound a triangle, directed around it.  When the three strands
lie in three layers, the complex over the six ends is that of the wiring in which the three
strands cross in the other order.  A pair of opposite crossings is created on the edges `0` and
`5`, the braid relation is applied to one of them and two of the old crossings, and the pair of
opposite crossings that has appeared is removed. -/
theorem WiringCalculus.complexEquiv_wiringComplex_cyclic_false (C : WiringCalculus n)
    (H : WiringLocality n) (hIIb : WiringBigonAntiparallel n) (hbraid : WiringBraidMixed n)
    (u₀ u₁ u₂ : Bool) (h : ¬ (u₀ = u₁ ∧ u₁ = u₂)) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing u₀ (3 : Fin 9) 6 8 0, .crossing u₁ 4 7 6 1,
        .crossing u₂ 5 8 7 2] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₀ (8 : Fin 9) 4 2 6, .crossing u₁ 6 5 0 7,
        .crossing u₂ 7 3 1 8] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) := by
  have hIIb' : WiringBigonAntiparallelMirror n := hIIb.mirror
  have hs : ¬ (u₀ ≠ (!u₁) ∧ (!u₁) ≠ u₂) := by
    revert h
    cases u₀ <;> cases u₁ <;> cases u₂ <;> decide
  -- two arcs on the edges 0 and 5
  have h1 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (9 : Fin 10) 5, .crossing u₀ 3 6 8 0, .crossing u₁ 4 7 6 1,
        .crossing u₂ 9 8 7 2] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₀ (3 : Fin 9) 6 8 0, .crossing u₁ 4 7 6 1,
        .crossing u₂ 5 8 7 2] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) :=
    C.contract'_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 5] 9 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  have h2 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (0 : Fin 11) 10, .arc 9 5, .crossing u₀ 3 6 8 10,
        .crossing u₁ 4 7 6 1, .crossing u₂ 9 8 7 2] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
        (strandPotential n 3))
      (wiringComplex n [PieceCode.arc (9 : Fin 10) 5, .crossing u₀ 3 6 8 0, .crossing u₁ 4 7 6 1,
        .crossing u₂ 9 8 7 2] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3)) :=
    C.contract_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0] 10 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  -- a pair of opposite crossings on the two arcs
  have h3 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (0 : Fin 11) 10, .arc 9 5, .crossing u₀ 3 6 8 10,
        .crossing u₁ 4 7 6 1, .crossing u₂ 9 8 7 2] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
        (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₁ (11 : Fin 13) 5 0 12, .crossing (!u₁) 12 10 9 11,
        .crossing u₀ 3 6 8 10, .crossing u₁ 4 7 6 1, .crossing u₂ 9 8 7 2]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3)) :=
    H.of_eq (id : Fin 4 → Fin 4) (![0, 1, 2, 3] : Fin 4 → Fin 6) (![0, 9, 10, 5] : Fin 4 → Fin 11)
      (![0, 9, 10, 5, 11, 12] : Fin 6 → Fin 13)
      (id : Fin 11 → Fin 11) (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 11 → Fin 13)
        (![0, 9, 10, 5] : Fin 4 → Fin 11) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
      [.arc 0 2, .arc 1 3] [.crossing u₁ 4 3 0 5, .crossing (!u₁) 5 2 1 4]
      [.crossing u₀ 3 6 8 10, .crossing u₁ 4 7 6 1, .crossing u₂ 9 8 7 2] (strandPotential n 2)
      (hIIb.vec u₁).symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  -- the braid relation for three of the five crossings
  have p4 : [PieceCode.crossing u₁ (11 : Fin 13) 5 0 12, .crossing (!u₁) 12 10 9 11,
      .crossing u₀ 3 6 8 10, .crossing u₁ 4 7 6 1, .crossing u₂ 9 8 7 2].Perm
      [PieceCode.crossing u₂ (9 : Fin 13) 8 7 2, .crossing (!u₁) 12 10 9 11, .crossing u₀ 3 6 8 10,
        .crossing u₁ 11 5 0 12, .crossing u₁ 4 7 6 1] := by
    cases u₀ <;> cases u₁ <;> cases u₂ <;> decide
  have h5 : ComplexEquiv
      (wiringComplex n [PieceCode.crossing u₂ (9 : Fin 13) 8 7 2, .crossing (!u₁) 12 10 9 11,
        .crossing u₀ 3 6 8 10, .crossing u₁ 11 5 0 12, .crossing u₁ 4 7 6 1]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₀ (10 : Fin 13) 11 2 8, .crossing (!u₁) 12 6 7 11,
        .crossing u₂ 9 3 12 10, .crossing u₁ 8 5 0 9, .crossing u₁ 4 7 6 1]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3)) :=
    H.of_eq (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9)
      (![11, 2, 7, 12, 3, 6, 9, 8, 10] : Fin 9 → Fin 13)
      (![8, 2, 7, 9, 3, 6, 10, 11, 12] : Fin 9 → Fin 13)
      (![0, 1, 2, 3, 4, 5, 6, 7, 11, 12] : Fin 10 → Fin 13)
        (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : Fin 10 → Fin 13) (![8, 2, 7, 9, 3, 6] : Fin 6 → Fin 10)
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10)
      [.crossing u₂ 6 7 2 1, .crossing (!u₁) 3 8 6 0, .crossing u₀ 4 5 7 8] [.crossing u₀ 6 7 1 0,
        .crossing (!u₁) 8 5 2 7, .crossing u₂ 3 4 8 6]
      [.crossing u₁ 8 5 0 9, .crossing u₁ 4 7 6 1] (strandPotential n 3)
      (hbraid.vec u₀ (!u₁) u₂ hs).symm (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  -- the pair of opposite crossings that has appeared is removed
  have p6 : [PieceCode.crossing u₀ (10 : Fin 13) 11 2 8, .crossing (!u₁) 12 6 7 11,
      .crossing u₂ 9 3 12 10, .crossing u₁ 8 5 0 9, .crossing u₁ 4 7 6 1].Perm
      [PieceCode.crossing (!u₁) (12 : Fin 13) 6 7 11, .crossing u₁ 4 7 6 1, .crossing u₀ 10 11 2 8,
        .crossing u₂ 9 3 12 10, .crossing u₁ 8 5 0 9] := by
    cases u₀ <;> cases u₁ <;> cases u₂ <;> decide
  have h7 : ComplexEquiv
      (wiringComplex n [PieceCode.crossing (!u₁) (12 : Fin 13) 6 7 11, .crossing u₁ 4 7 6 1,
        .crossing u₀ 10 11 2 8, .crossing u₂ 9 3 12 10, .crossing u₁ 8 5 0 9]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3))
      (wiringComplex n [PieceCode.arc (9 : Fin 11) 4, .arc 1 10, .crossing u₀ 8 9 2 6,
        .crossing u₂ 7 3 10 8, .crossing u₁ 6 5 0 7] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
        (strandPotential n 3)) :=
    H.of_eq (![0, 1, 2, 3] : Fin 4 → Fin 6) (id : Fin 4 → Fin 4)
      (![11, 1, 4, 12, 6, 7] : Fin 6 → Fin 13) (![9, 1, 4, 10] : Fin 4 → Fin 11)
      (![0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12] : Fin 11 → Fin 13) (id : Fin 11 → Fin 11)
        (![9, 1, 4, 10] : Fin 4 → Fin 11) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
      [.crossing (!u₁) 3 4 5 0, .crossing u₁ 2 5 4 1] [.arc 0 2, .arc 1 3]
      [.crossing u₀ 8 9 2 6, .crossing u₂ 7 3 10 8, .crossing u₁ 6 5 0 7] (strandPotential n 2)
      (hIIb'.vec_not u₁) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  have h8 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (9 : Fin 11) 4, .arc 1 10, .crossing u₀ 8 9 2 6,
        .crossing u₂ 7 3 10 8, .crossing u₁ 6 5 0 7] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
        (strandPotential n 3))
      (wiringComplex n [PieceCode.arc (1 : Fin 10) 9, .crossing u₀ 8 4 2 6, .crossing u₂ 7 3 9 8,
        .crossing u₁ 6 5 0 7] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3)) :=
    C.contract'_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 4, 9] 9 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  have h9 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (1 : Fin 10) 9, .crossing u₀ 8 4 2 6, .crossing u₂ 7 3 9 8,
        .crossing u₁ 6 5 0 7] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₀ (8 : Fin 9) 4 2 6, .crossing u₂ 7 3 1 8,
        .crossing u₁ 6 5 0 7] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) :=
    C.contract_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 1] 9 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  have p10 : [PieceCode.crossing u₀ (8 : Fin 9) 4 2 6, .crossing u₂ 7 3 1 8,
      .crossing u₁ 6 5 0 7].Perm
      [PieceCode.crossing u₀ (8 : Fin 9) 4 2 6, .crossing u₁ 6 5 0 7, .crossing u₂ 7 3 1 8] := by
    cases u₀ <;> cases u₁ <;> cases u₂ <;> decide
  exact ((((((((h1.symm.trans h2.symm).trans h3).trans (C.perm p4 _ _)).trans h5).trans
    (C.perm p6 _ _)).trans h7).trans h8).trans h9).trans (C.perm p10 _ _)

/-- **Move III for a triangle with sides directed around it the other way, in strand form.**
Three strands run from `0` to `5`, from `1` to `3` and from `2` to `4`; each pair crosses once,
and the edges `6`, `7`, `8` between the crossings bound a triangle, directed around it.  When the
three strands lie in three layers, the complex over the six ends is that of the wiring in which
the three strands cross in the other order.  A pair of opposite crossings is created on the
edges `0` and `4`, the braid relation is applied to one of them and two of the old crossings,
and the pair of opposite crossings that has appeared is removed. -/
theorem WiringCalculus.complexEquiv_wiringComplex_cyclic_true (C : WiringCalculus n)
    (H : WiringLocality n) (hIIb : WiringBigonAntiparallel n) (hbraid : WiringBraidMixed n)
    (u₀ u₁ u₂ : Bool) (h : ¬ (u₀ = u₁ ∧ u₁ = u₂)) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing u₀ (8 : Fin 9) 3 0 6, .crossing u₁ 6 4 1 7,
        .crossing u₂ 7 5 2 8] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₀ (5 : Fin 9) 8 6 1, .crossing u₁ 3 7 8 2,
        .crossing u₂ 4 6 7 0] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) := by
  have hIIb' : WiringBigonAntiparallelMirror n := hIIb.mirror
  have hs : ¬ (u₁ ≠ (!u₂) ∧ (!u₂) ≠ u₀) := by
    revert h
    cases u₀ <;> cases u₁ <;> cases u₂ <;> decide
  -- two arcs on the edges 0 and 4
  have h1 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (9 : Fin 10) 4, .crossing u₀ 8 3 0 6, .crossing u₁ 6 9 1 7,
        .crossing u₂ 7 5 2 8] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₀ (8 : Fin 9) 3 0 6, .crossing u₁ 6 4 1 7,
        .crossing u₂ 7 5 2 8] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) :=
    C.contract'_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 4] 9 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  have h2 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (0 : Fin 11) 10, .arc 9 4, .crossing u₀ 8 3 10 6,
        .crossing u₁ 6 9 1 7, .crossing u₂ 7 5 2 8] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
        (strandPotential n 3))
      (wiringComplex n [PieceCode.arc (9 : Fin 10) 4, .crossing u₀ 8 3 0 6, .crossing u₁ 6 9 1 7,
        .crossing u₂ 7 5 2 8] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3)) :=
    C.contract_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0] 10 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  -- a pair of opposite crossings on the two arcs
  have h3 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (0 : Fin 11) 10, .arc 9 4, .crossing u₀ 8 3 10 6,
        .crossing u₁ 6 9 1 7, .crossing u₂ 7 5 2 8] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
        (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₂ (4 : Fin 13) 11 12 0, .crossing (!u₂) 10 12 11 9,
        .crossing u₀ 8 3 10 6, .crossing u₁ 6 9 1 7, .crossing u₂ 7 5 2 8]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3)) :=
    H.of_eq (id : Fin 4 → Fin 4) (![0, 1, 2, 3] : Fin 4 → Fin 6) (![0, 9, 10, 4] : Fin 4 → Fin 11)
      (![0, 9, 10, 4, 11, 12] : Fin 6 → Fin 13)
      (id : Fin 11 → Fin 11) (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 11 → Fin 13)
        (![0, 9, 10, 4] : Fin 4 → Fin 11) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
      [.arc 0 2, .arc 1 3] [.crossing u₂ 3 4 5 0, .crossing (!u₂) 2 5 4 1]
      [.crossing u₀ 8 3 10 6, .crossing u₁ 6 9 1 7, .crossing u₂ 7 5 2 8] (strandPotential n 2)
      (hIIb'.vec u₂).symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  -- the braid relation for three of the five crossings
  have p4 : [PieceCode.crossing u₂ (4 : Fin 13) 11 12 0, .crossing (!u₂) 10 12 11 9,
      .crossing u₀ 8 3 10 6, .crossing u₁ 6 9 1 7, .crossing u₂ 7 5 2 8].Perm
      [PieceCode.crossing u₁ (6 : Fin 13) 9 1 7, .crossing (!u₂) 10 12 11 9, .crossing u₀ 8 3 10 6,
        .crossing u₂ 4 11 12 0, .crossing u₂ 7 5 2 8] := by
    cases u₀ <;> cases u₁ <;> cases u₂ <;> decide
  have h5 : ComplexEquiv
      (wiringComplex n [PieceCode.crossing u₁ (6 : Fin 13) 9 1 7, .crossing (!u₂) 10 12 11 9,
        .crossing u₀ 8 3 10 6, .crossing u₂ 4 11 12 0, .crossing u₂ 7 5 2 8]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₀ (10 : Fin 13) 11 8 1, .crossing (!u₂) 7 12 10 6,
        .crossing u₁ 3 9 11 12, .crossing u₂ 4 8 9 0, .crossing u₂ 6 5 2 7]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3)) :=
    H.of_eq (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9)
      (![7, 1, 11, 8, 3, 12, 6, 9, 10] : Fin 9 → Fin 13)
      (![6, 1, 8, 7, 3, 9, 10, 11, 12] : Fin 9 → Fin 13)
      (![0, 1, 2, 3, 4, 5, 7, 8, 11, 12] : Fin 10 → Fin 13)
        (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : Fin 10 → Fin 13) (![6, 1, 8, 7, 3, 9] : Fin 6 → Fin 10)
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10)
      [.crossing u₁ 6 7 1 0, .crossing (!u₂) 8 5 2 7, .crossing u₀ 3 4 8 6] [.crossing u₀ 6 7 2 1,
        .crossing (!u₂) 3 8 6 0, .crossing u₁ 4 5 7 8]
      [.crossing u₂ 4 8 9 0, .crossing u₂ 6 5 2 7] (strandPotential n 3)
      (hbraid.vec u₁ (!u₂) u₀ hs) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  -- the pair of opposite crossings that has appeared is removed
  have p6 : [PieceCode.crossing u₀ (10 : Fin 13) 11 8 1, .crossing (!u₂) 7 12 10 6,
      .crossing u₁ 3 9 11 12, .crossing u₂ 4 8 9 0, .crossing u₂ 6 5 2 7].Perm
      [PieceCode.crossing (!u₂) (7 : Fin 13) 12 10 6, .crossing u₂ 6 5 2 7, .crossing u₀ 10 11 8 1,
        .crossing u₁ 3 9 11 12, .crossing u₂ 4 8 9 0] := by
    cases u₀ <;> cases u₁ <;> cases u₂ <;> decide
  have h7 : ComplexEquiv
      (wiringComplex n [PieceCode.crossing (!u₂) (7 : Fin 13) 12 10 6, .crossing u₂ 6 5 2 7,
        .crossing u₀ 10 11 8 1, .crossing u₁ 3 9 11 12, .crossing u₂ 4 8 9 0]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3))
      (wiringComplex n [PieceCode.arc (8 : Fin 11) 5, .arc 2 10, .crossing u₀ 8 9 6 1,
        .crossing u₁ 3 7 9 10, .crossing u₂ 4 6 7 0] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
        (strandPotential n 3)) :=
    H.of_eq (![0, 1, 2, 3] : Fin 4 → Fin 6) (id : Fin 4 → Fin 4)
      (![10, 2, 5, 12, 7, 6] : Fin 6 → Fin 13) (![8, 2, 5, 10] : Fin 4 → Fin 11)
      (![0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12] : Fin 11 → Fin 13) (id : Fin 11 → Fin 11)
        (![8, 2, 5, 10] : Fin 4 → Fin 11) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
      [.crossing (!u₂) 4 3 0 5, .crossing u₂ 5 2 1 4] [.arc 0 2, .arc 1 3]
      [.crossing u₀ 8 9 6 1, .crossing u₁ 3 7 9 10, .crossing u₂ 4 6 7 0] (strandPotential n 2)
      (hIIb.vec_not u₂) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  have h8 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (8 : Fin 11) 5, .arc 2 10, .crossing u₀ 8 9 6 1,
        .crossing u₁ 3 7 9 10, .crossing u₂ 4 6 7 0] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
        (strandPotential n 3))
      (wiringComplex n [PieceCode.arc (2 : Fin 10) 9, .crossing u₀ 5 8 6 1, .crossing u₁ 3 7 8 9,
        .crossing u₂ 4 6 7 0] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3)) :=
    C.contract'_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 5, 8, 9] 8 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  have h9 : ComplexEquiv
      (wiringComplex n [PieceCode.arc (2 : Fin 10) 9, .crossing u₀ 5 8 6 1, .crossing u₁ 3 7 8 9,
        .crossing u₂ 4 6 7 0] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3))
      (wiringComplex n [PieceCode.crossing u₀ (5 : Fin 9) 8 6 1, .crossing u₁ 3 7 8 2,
        .crossing u₂ 4 6 7 0] (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) :=
    C.contract_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 2] 9 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _
        (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide))
  exact (((((((h1.symm.trans h2.symm).trans h3).trans (C.perm p4 _ _)).trans h5).trans
    (C.perm p6 _ _)).trans h7).trans h8).trans h9

namespace Triangle

/-- Move III for the local wiring of a triangle at whose corners the strands arrive, so that
the sides are directed around it. -/
private theorem complexEquiv_codes_flipped_cyclic_false (C : WiringCalculus n)
    (H : WiringLocality n) (hIIb : WiringBigonAntiparallel n) (hbraid : WiringBraidMixed n)
    (u₀ u₁ u₂ : Bool) (hu : ¬ (u₀ = u₁ ∧ u₁ = u₂)) :
    ComplexEquiv
      (wiringComplex n (codes false false false u₀ u₁ u₂) (ends false false false)
        (strandPotential n 3))
      (wiringComplex n (flipped false false false u₀ u₁ u₂) (ends false false false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_threeStrands _ _ (crossings false false false u₀ u₁ u₂)
    (flippedCrossings false false false u₀ u₁ u₂) _ _ _ ![0, 1, 2, 3, 4, 5]
    ![(0, 2), (1, 2), (2, 2), (0, 1), (1, 1), (2, 1), (0, 0), (1, 0), (2, 0)]
    ![(0, 2), (1, 2), (2, 2), (0, 1), (1, 1), (2, 1), (0, 0), (1, 0), (2, 0)]
    (fun v => [6, 3, 0, 8, 7, 4, 1, 6, 8, 5, 2, 7].getD (dartIndex v) 0)
    (fun v => [6, 3, 0, 8, 7, 4, 1, 6, 8, 5, 2, 7].getD (dartIndex v) 0)
    [(1, 3), (2, 3), (0, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (2, 0), (1, 0), (1, 1), (1, 2), (0, 0), (2, 0), (2, 1),
      (2, 2), (1, 0)].getD (dartIndex v) v)
    (C.complexEquiv_wiringComplex_cyclic_false H hIIb hbraid u₀ u₁ u₂ hu)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide)
    (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide)

/-- Move III for the local wiring of a triangle at whose corners the strands leave, so that
the sides are directed around it the other way. -/
private theorem complexEquiv_codes_flipped_cyclic_true (C : WiringCalculus n)
    (H : WiringLocality n) (hIIb : WiringBigonAntiparallel n) (hbraid : WiringBraidMixed n)
    (u₀ u₁ u₂ : Bool) (hu : ¬ (u₀ = u₁ ∧ u₁ = u₂)) :
    ComplexEquiv
      (wiringComplex n (codes true true true u₀ u₁ u₂) (ends true true true)
        (strandPotential n 3))
      (wiringComplex n (flipped true true true u₀ u₁ u₂) (ends true true true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_threeStrands _ _ (crossings true true true u₀ u₁ u₂)
    (flippedCrossings true true true u₀ u₁ u₂) _ _ _ ![0, 1, 2, 3, 4, 5]
    ![(0, 3), (1, 3), (2, 3), (0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (0, 1)]
    ![(0, 3), (1, 3), (2, 3), (0, 0), (1, 0), (2, 0), (0, 1), (2, 1), (1, 1)]
    (fun v => [3, 8, 6, 0, 4, 6, 7, 1, 5, 7, 8, 2].getD (dartIndex v) 0)
    (fun v => [3, 6, 8, 0, 4, 8, 7, 1, 5, 7, 6, 2].getD (dartIndex v) 0)
    [(0, 2), (1, 2), (2, 2)]
    (fun v => [(0, 0), (0, 1), (1, 1), (0, 3), (1, 0), (1, 1), (2, 1), (1, 3), (2, 0), (2, 1),
      (0, 1), (2, 3)].getD (dartIndex v) v)
    (C.complexEquiv_wiringComplex_cyclic_true H hIIb hbraid u₀ u₁ u₂ hu)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide)
    (by cases u₀ <;> cases u₁ <;> cases u₂ <;> decide)

/-- **Move III for the local wiring of a triangle.**  When the three strands lie in three
layers (the strands through the three corner darts are not all in front and not all behind at
their crossings), the local wiring of the triangle and that of the flipped triangle have
equivalent complexes over the six outer ends.  The inputs are the calculus of wirings,
locality, move II for two strands with opposite directions and the braid relation for three
layers. -/
theorem complexEquiv_codes_flipped (C : WiringCalculus n) (H : WiringLocality n)
    (hIIb : WiringBigonAntiparallel n) (hbraid : WiringBraidMixed n) (a b c u₀ u₁ u₂ : Bool)
    (hu : ¬ (u₀ = u₁ ∧ u₁ = u₂)) :
    ComplexEquiv
      (wiringComplex n (codes a b c u₀ u₁ u₂) (ends a b c) (strandPotential n 3))
      (wiringComplex n (flipped a b c u₀ u₁ u₂) (ends a b c) (strandPotential n 3)) := by
  by_cases h : a = b ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h
    cases a
    · exact complexEquiv_codes_flipped_cyclic_false C H hIIb hbraid u₀ u₁ u₂ hu
    · exact complexEquiv_codes_flipped_cyclic_true C H hIIb hbraid u₀ u₁ u₂ hu
  · exact complexEquiv_codes_flipped_of_ne C hbraid a b c u₀ u₁ u₂ hu h

end Triangle

end KhovanovRozansky
