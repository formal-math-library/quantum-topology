/-
Move III on wirings in braid form, mixed signs, from the move with one sign and move IIa.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.LocalInner
import Canon.Lemmas.KhovanovRozansky.Moves.StrandWeight

/-!
# Move III on wirings of three strands: mixed signs

Move III for three upward strands whose crossings have one sign, together with move II for two
upward strands, gives move III for all signs that do not alternate
(`KhovanovRozansky.WiringCalculus.wiringBraidMixed`): in the braid group
`σ₁σ₂σ₁⁻¹ = σ₂⁻¹(σ₂σ₁σ₂)σ₁⁻¹ = σ₂⁻¹(σ₁σ₂σ₁)σ₁⁻¹ = σ₂⁻¹σ₁σ₂`, and likewise
`σ₁⁻¹σ₂σ₁ = σ₁⁻¹(σ₂σ₁σ₂)σ₂⁻¹ = σ₁⁻¹(σ₁σ₂σ₁)σ₂⁻¹ = σ₂σ₁σ₂⁻¹`.  On wirings, a pair of crossings
of opposite signs is created on two arcs at the bottom (or at the top) of the three strands, the
three crossings of one sign are moved, and the pair of opposite crossings that has appeared at
the other end is removed; every step is locality, a contraction of an arc or a reordering.

The calculus of wirings, locality and the two moves are taken as hypotheses, so that this file
depends on their statements only.

* `KhovanovRozansky.WiringBraid n`: move III for three crossings of one sign.
* `KhovanovRozansky.WiringCalculus.wiringBraidMixed`: move III for signs that do not alternate.
-/

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

variable {ι ι' κ ν ν' μ lam : Type} {n : ℕ}

/-- Move III on wirings for `sl(n)`, three strands with the same direction, the three crossings
having the same sign `s`.  The strands run upwards, entering at `0`, `1`, `2` and leaving at `3`,
`4`, `5` (from left to right).  On the left side the strands in the positions `(1, 2)`, `(2, 3)`,
`(1, 2)` cross, from bottom to top; on the right side those in the positions `(2, 3)`, `(1, 2)`,
`(2, 3)`; the inner variables are `6`, `7`, `8`.  Over the six ends the two complexes are
equivalent. -/
def WiringBraid (n : ℕ) : Prop :=
  ∀ s : Bool, ComplexEquiv
    (wiringComplex n
      [PieceCode.crossing s (6 : Fin 9) 7 1 0, .crossing s 8 5 2 7, .crossing s 3 4 8 6]
      (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3))
    (wiringComplex n
      [PieceCode.crossing s (6 : Fin 9) 7 2 1, .crossing s 3 8 6 0, .crossing s 4 5 7 8]
      (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3))

/-- The inclusion of the four ends of two strands among six variables, written out. -/
theorem castLE_four_six :
    (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) = ![0, 1, 2, 3] := by
  decide

/-- The inclusion of the six ends of three strands among nine variables, written out. -/
theorem castLE_six_nine :
    (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) = ![0, 1, 2, 3, 4, 5] := by
  decide

/-- Contraction of an arc that ends at the variable `i` that disappears, for a wiring and a
boundary that are given with equations, and with the conditions on the maps in a form that can
be decided. -/
theorem WiringCalculus.contract_of_eq (C : WiringCalculus n) (e : ι' → ι) (σ : ι → ι')
    (i j : ι) {l : List (PieceCode ι)} {l' : List (PieceCode ι')} {f : κ → ι} {f' : κ → ι'}
    {w : MvPolynomial κ ℚ} (he : Function.Injective e) (hi : ∀ x, (∀ y, e y ≠ x) ↔ x = i)
    (hij : j ≠ i) (hσe : ∀ x, σ (e x) = x) (hσ : σ i = σ j) (hf' : Function.Injective f')
    (hf : f = e ∘ f') (hl' : l' = l.map (PieceCode.map σ))
    (hw : (wiringPiece n (PieceCode.arc j i :: l)).1 = rename f w) :
    ComplexEquiv (wiringComplex n (PieceCode.arc j i :: l) f w) (wiringComplex n l' f' w) := by
  subst hf hl'
  refine C.contract e he (fun x => ?_) hij σ hσe hσ f' hf' w l hw
  rw [← hi x, Set.mem_range, not_exists]

/-- Contraction of an arc that starts at the variable `i` that disappears, for a wiring and a
boundary that are given with equations, and with the conditions on the maps in a form that can
be decided. -/
theorem WiringCalculus.contract'_of_eq (C : WiringCalculus n) (e : ι' → ι) (σ : ι → ι')
    (i j : ι) {l : List (PieceCode ι)} {l' : List (PieceCode ι')} {f : κ → ι} {f' : κ → ι'}
    {w : MvPolynomial κ ℚ} (he : Function.Injective e) (hi : ∀ x, (∀ y, e y ≠ x) ↔ x = i)
    (hij : j ≠ i) (hσe : ∀ x, σ (e x) = x) (hσ : σ i = σ j) (hf' : Function.Injective f')
    (hf : f = e ∘ f') (hl' : l' = l.map (PieceCode.map σ))
    (hw : (wiringPiece n (PieceCode.arc i j :: l)).1 = rename f w) :
    ComplexEquiv (wiringComplex n (PieceCode.arc i j :: l) f w) (wiringComplex n l' f' w) := by
  subst hf hl'
  refine C.contract' e he (fun x => ?_) hij σ hσe hσ f' hf' w l hw
  rw [← hi x, Set.mem_range, not_exists]

/-- Locality without a shift of the parity, for wirings and boundaries that are given with
equations, and with the conditions on the maps in a form that can be decided. -/
theorem WiringLocality.of_eq (H : WiringLocality n) (jν : μ → ν) (jν' : μ → ν') (iν : ν → ι)
    (iν' : ν' → ι') (g : lam → ι) (g' : lam → ι') (k : μ → lam) (f₀ : κ → lam)
    (l₁ : List (PieceCode ν)) (l₁' : List (PieceCode ν')) (l₀ : List (PieceCode lam))
    (w₁ : MvPolynomial μ ℚ) {w : MvPolynomial κ ℚ} {l : List (PieceCode ι)}
    {l' : List (PieceCode ι')} {f : κ → ι} {f' : κ → ι'}
    (hloc : ComplexEquiv (wiringComplex n l₁ jν w₁) (wiringComplex n l₁' jν' w₁))
    (hiν : Function.Injective iν) (hiν' : Function.Injective iν') (hg : Function.Injective g)
    (hg' : Function.Injective g') (hk : Function.Injective k) (hf₀ : Function.Injective f₀)
    (hsq : ∀ x, iν (jν x) = g (k x)) (hsq' : ∀ x, iν' (jν' x) = g' (k x))
    (hcov : ∀ x, (∃ y, iν y = x) ∨ ∃ y, g y = x)
    (hcov' : ∀ x, (∃ y, iν' y = x) ∨ ∃ y, g' y = x)
    (hint : ∀ x y, iν x = g y → ∃ z, jν z = x)
    (hint' : ∀ x y, iν' x = g' y → ∃ z, jν' z = x)
    (hl : l = l₁.map (PieceCode.map iν) ++ l₀.map (PieceCode.map g))
    (hl' : l' = l₁'.map (PieceCode.map iν') ++ l₀.map (PieceCode.map g'))
    (hf : f = g ∘ f₀) (hf' : f' = g' ∘ f₀)
    (hw₁ : (wiringPiece n l₁).1 = rename jν w₁) (hw₁' : (wiringPiece n l₁').1 = rename jν' w₁)
    (hw : (wiringPiece n l).1 = rename f w) :
    ComplexEquiv (wiringComplex n l f w) (wiringComplex n l' f' w) := by
  subst hl hl' hf hf'
  exact H jν jν' iν iν' g g' k f₀ hiν hiν' hg hg' hk hf₀ hsq hsq' hcov hcov' hint hint'
    l₁ l₁' l₀ w₁ w 0 hw₁ hw₁' hw hloc

/-- Move II for two upward strands with the boundary written out. -/
theorem WiringBigonParallel.vec (hII : WiringBigonParallel n) (t : Bool) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing t (4 : Fin 6) 5 1 0, .crossing (!t) 2 3 5 4]
        (![0, 1, 2, 3] : Fin 4 → Fin 6) (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin 4) 2, .arc 1 3] id (strandPotential n 2)) := by
  have h := hII t
  rwa [castLE_four_six] at h

/-- Move II for two upward strands with the boundary written out, the lower crossing having the
sign `!s` and the upper crossing the sign `s`. -/
theorem WiringBigonParallel.vec_not (hII : WiringBigonParallel n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing (!s) (4 : Fin 6) 5 1 0, .crossing s 2 3 5 4]
        (![0, 1, 2, 3] : Fin 4 → Fin 6) (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin 4) 2, .arc 1 3] id (strandPotential n 2)) := by
  have h := hII.vec (!s)
  rwa [Bool.not_not] at h

/-- Move III for three crossings of one sign with the boundary written out. -/
theorem WiringBraid.vec (hIII : WiringBraid n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing s (6 : Fin 9) 7 1 0, .crossing s 8 5 2 7, .crossing s 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing s (6 : Fin 9) 7 2 1, .crossing s 3 8 6 0, .crossing s 4 5 7 8]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) := by
  have h := hIII s
  rwa [castLE_six_nine] at h

/-- Move III in braid form when the first two crossings of the left side have the sign `s` and
the third the sign `!s`: `σ₁σ₂σ₁⁻¹ = σ₂⁻¹σ₁σ₂`.  A pair of opposite crossings of the second and
third strand is created at the bottom, the three crossings of the sign `s` are moved, and the
pair of opposite crossings of the first and second strand at the top is removed. -/
theorem WiringCalculus.complexEquiv_wiringComplex_braid_not_last (C : WiringCalculus n)
    (H : WiringLocality n) (hII : WiringBigonParallel n) (hIII : WiringBraid n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing s (6 : Fin 9) 7 1 0, .crossing s 8 5 2 7, .crossing (!s) 3 4 8 6]
        (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing (!s) (6 : Fin 9) 7 2 1, .crossing s 3 8 6 0, .crossing s 4 5 7 8]
        (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3)) := by
  rw [castLE_six_nine]
  -- two arcs at the bottom of the second and the third strand
  have h1a : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (1 : Fin 11) 9, .arc 2 10, .crossing s 6 7 9 0, .crossing s 8 5 10 7,
          .crossing (!s) 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.arc (2 : Fin 10) 9, .crossing s 6 7 1 0, .crossing s 8 5 9 7,
          .crossing (!s) 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3)) :=
    C.contract_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 9] 9 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  have h1b : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (2 : Fin 10) 9, .crossing s 6 7 1 0, .crossing s 8 5 9 7,
          .crossing (!s) 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing s (6 : Fin 9) 7 1 0, .crossing s 8 5 2 7, .crossing (!s) 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) :=
    C.contract_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 2] 9 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  -- a pair of opposite crossings on the two arcs
  have h2 : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (1 : Fin 11) 9, .arc 2 10, .crossing s 6 7 9 0, .crossing s 8 5 10 7,
          .crossing (!s) 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing (!s) (11 : Fin 13) 12 2 1, .crossing s 9 10 12 11,
          .crossing s 6 7 9 0, .crossing s 8 5 10 7, .crossing (!s) 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3)) :=
    H.of_eq (id : Fin 4 → Fin 4) (![0, 1, 2, 3] : Fin 4 → Fin 6) (![1, 2, 9, 10] : Fin 4 → Fin 11)
      (![1, 2, 9, 10, 11, 12] : Fin 6 → Fin 13) (id : Fin 11 → Fin 11)
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 11 → Fin 13) (![1, 2, 9, 10] : Fin 4 → Fin 11)
      (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
      [.arc 0 2, .arc 1 3] [.crossing (!s) 4 5 1 0, .crossing s 2 3 5 4]
      [.crossing s 6 7 9 0, .crossing s 8 5 10 7, .crossing (!s) 3 4 8 6] (strandPotential n 2)
      (hII.vec_not s).symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  -- the three crossings of one sign are moved
  have h3 : ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing s (9 : Fin 13) 10 12 11, .crossing s 6 7 9 0, .crossing s 8 5 10 7,
          .crossing (!s) 11 12 2 1, .crossing (!s) 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing s (9 : Fin 13) 10 11 0, .crossing s 7 5 12 10, .crossing s 6 8 7 9,
          .crossing (!s) 11 12 2 1, .crossing (!s) 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3)) :=
    H.of_eq (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9)
      (![0, 11, 12, 6, 8, 5, 9, 10, 7] : Fin 9 → Fin 13)
      (![0, 11, 12, 6, 8, 5, 9, 10, 7] : Fin 9 → Fin 13)
      (![0, 1, 2, 3, 4, 5, 6, 8, 11, 12] : Fin 10 → Fin 13)
      (![0, 1, 2, 3, 4, 5, 6, 8, 11, 12] : Fin 10 → Fin 13) (![0, 8, 9, 6, 7, 5] : Fin 6 → Fin 10)
      (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10)
      [.crossing s 6 7 2 1, .crossing s 3 8 6 0, .crossing s 4 5 7 8]
      [.crossing s 6 7 1 0, .crossing s 8 5 2 7, .crossing s 3 4 8 6]
      [.crossing (!s) 8 9 2 1, .crossing (!s) 3 4 7 6] (strandPotential n 3)
      (hIII.vec s).symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  -- the pair of opposite crossings at the top is removed
  have h4 : ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing s (6 : Fin 13) 8 7 9, .crossing (!s) 3 4 8 6, .crossing s 9 10 11 0,
          .crossing s 7 5 12 10, .crossing (!s) 11 12 2 1]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.arc (7 : Fin 11) 3, .arc 6 4, .crossing s 7 8 9 0, .crossing s 6 5 10 8,
          .crossing (!s) 9 10 2 1]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11) (strandPotential n 3)) :=
    H.of_eq (![0, 1, 2, 3] : Fin 4 → Fin 6) (id : Fin 4 → Fin 4)
      (![9, 7, 3, 4, 6, 8] : Fin 6 → Fin 13) (![7, 6, 3, 4] : Fin 4 → Fin 11)
      (![0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12] : Fin 11 → Fin 13) (id : Fin 11 → Fin 11)
      (![7, 6, 3, 4] : Fin 4 → Fin 11) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
      [.crossing s 4 5 1 0, .crossing (!s) 2 3 5 4] [.arc 0 2, .arc 1 3]
      [.crossing s 7 8 9 0, .crossing s 6 5 10 8, .crossing (!s) 9 10 2 1] (strandPotential n 2)
      (hII.vec s) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  have h5a : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (7 : Fin 11) 3, .arc 6 4, .crossing s 7 8 9 0, .crossing s 6 5 10 8,
          .crossing (!s) 9 10 2 1]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.arc (6 : Fin 10) 4, .crossing s 3 7 8 0, .crossing s 6 5 9 7,
          .crossing (!s) 8 9 2 1]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3)) :=
    C.contract'_of_eq ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 3, 7, 8, 9] 7 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  have h5b : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (6 : Fin 10) 4, .crossing s 3 7 8 0, .crossing s 6 5 9 7,
          .crossing (!s) 8 9 2 1]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing s (3 : Fin 9) 8 6 0, .crossing s 4 5 7 8, .crossing (!s) 6 7 2 1]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) :=
    C.contract'_of_eq ![0, 1, 2, 3, 4, 5, 8, 9, 7] ![0, 1, 2, 3, 4, 5, 4, 8, 6, 7] 6 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  -- the reorderings between the steps
  have p2 : [PieceCode.crossing (!s) (11 : Fin 13) 12 2 1, .crossing s 9 10 12 11,
      .crossing s 6 7 9 0, .crossing s 8 5 10 7, .crossing (!s) 3 4 8 6].Perm
      [PieceCode.crossing s (9 : Fin 13) 10 12 11, .crossing s 6 7 9 0, .crossing s 8 5 10 7,
        .crossing (!s) 11 12 2 1, .crossing (!s) 3 4 8 6] := by
    cases s <;> decide
  have p3 : [PieceCode.crossing s (9 : Fin 13) 10 11 0, .crossing s 7 5 12 10,
      .crossing s 6 8 7 9, .crossing (!s) 11 12 2 1, .crossing (!s) 3 4 8 6].Perm
      [PieceCode.crossing s (6 : Fin 13) 8 7 9, .crossing (!s) 3 4 8 6, .crossing s 9 10 11 0,
        .crossing s 7 5 12 10, .crossing (!s) 11 12 2 1] := by
    cases s <;> decide
  have p5 : [PieceCode.crossing s (3 : Fin 9) 8 6 0, .crossing s 4 5 7 8,
      .crossing (!s) 6 7 2 1].Perm
      [PieceCode.crossing (!s) (6 : Fin 9) 7 2 1, .crossing s 3 8 6 0, .crossing s 4 5 7 8] := by
    cases s <;> decide
  exact ((((((((h1a.trans h1b).symm.trans h2).trans (C.perm p2 _ _)).trans h3).trans
    (C.perm p3 _ _)).trans h4).trans h5a).trans h5b).trans (C.perm p5 _ _)

/-- Move III in braid form when the first crossing of the left side has the sign `!s` and the
other two the sign `s`: `σ₁⁻¹σ₂σ₁ = σ₂σ₁σ₂⁻¹`.  A pair of opposite crossings of the second and
third strand is created at the top, the three crossings of the sign `s` are moved, and the pair
of opposite crossings of the first and second strand at the bottom is removed. -/
theorem WiringCalculus.complexEquiv_wiringComplex_braid_not_first (C : WiringCalculus n)
    (H : WiringLocality n) (hII : WiringBigonParallel n) (hIII : WiringBraid n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing (!s) (6 : Fin 9) 7 1 0, .crossing s 8 5 2 7, .crossing s 3 4 8 6]
        (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing s (6 : Fin 9) 7 2 1, .crossing s 3 8 6 0, .crossing (!s) 4 5 7 8]
        (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3)) := by
  rw [castLE_six_nine]
  -- two arcs at the top of the second and the third strand
  have h1a : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (9 : Fin 11) 4, .arc 10 5, .crossing (!s) 6 7 1 0, .crossing s 8 10 2 7,
          .crossing s 3 9 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.arc (9 : Fin 10) 5, .crossing (!s) 6 7 1 0, .crossing s 8 9 2 7,
          .crossing s 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3)) :=
    C.contract'_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 4, 9] 9 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  have h1b : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (9 : Fin 10) 5, .crossing (!s) 6 7 1 0, .crossing s 8 9 2 7,
          .crossing s 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing (!s) (6 : Fin 9) 7 1 0, .crossing s 8 5 2 7, .crossing s 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) :=
    C.contract'_of_eq ![0, 1, 2, 3, 4, 5, 6, 7, 8] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 5] 9 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  -- a pair of opposite crossings on the two arcs
  have h2 : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (9 : Fin 11) 4, .arc 10 5, .crossing (!s) 6 7 1 0, .crossing s 8 10 2 7,
          .crossing s 3 9 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing s (11 : Fin 13) 12 10 9, .crossing (!s) 4 5 12 11,
          .crossing (!s) 6 7 1 0, .crossing s 8 10 2 7, .crossing s 3 9 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3)) :=
    H.of_eq (id : Fin 4 → Fin 4) (![0, 1, 2, 3] : Fin 4 → Fin 6) (![9, 10, 4, 5] : Fin 4 → Fin 11)
      (![9, 10, 4, 5, 11, 12] : Fin 6 → Fin 13) (id : Fin 11 → Fin 11)
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 11 → Fin 13) (![9, 10, 4, 5] : Fin 4 → Fin 11)
      (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
      [.arc 0 2, .arc 1 3] [.crossing s 4 5 1 0, .crossing (!s) 2 3 5 4]
      [.crossing (!s) 6 7 1 0, .crossing s 8 10 2 7, .crossing s 3 9 8 6] (strandPotential n 2)
      (hII.vec s).symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  -- the three crossings of one sign are moved
  have h3 : ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing s (8 : Fin 13) 10 2 7, .crossing s 3 9 8 6, .crossing s 11 12 10 9,
          .crossing (!s) 4 5 12 11, .crossing (!s) 6 7 1 0]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing s (8 : Fin 13) 10 7 6, .crossing s 9 12 2 10, .crossing s 3 11 9 8,
          .crossing (!s) 4 5 12 11, .crossing (!s) 6 7 1 0]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3)) :=
    H.of_eq (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9)
      (![6, 7, 2, 3, 11, 12, 8, 10, 9] : Fin 9 → Fin 13)
      (![6, 7, 2, 3, 11, 12, 8, 10, 9] : Fin 9 → Fin 13)
      (![0, 1, 2, 3, 4, 5, 6, 7, 11, 12] : Fin 10 → Fin 13)
      (![0, 1, 2, 3, 4, 5, 6, 7, 11, 12] : Fin 10 → Fin 13) (![6, 7, 2, 3, 8, 9] : Fin 6 → Fin 10)
      (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10)
      [.crossing s 6 7 2 1, .crossing s 3 8 6 0, .crossing s 4 5 7 8]
      [.crossing s 6 7 1 0, .crossing s 8 5 2 7, .crossing s 3 4 8 6]
      [.crossing (!s) 4 5 9 8, .crossing (!s) 6 7 1 0] (strandPotential n 3)
      (hIII.vec s).symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  -- the pair of opposite crossings at the bottom is removed
  have h4 : ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing (!s) (6 : Fin 13) 7 1 0, .crossing s 8 10 7 6, .crossing s 9 12 2 10,
          .crossing s 3 11 9 8, .crossing (!s) 4 5 12 11]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 13) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.arc (0 : Fin 11) 6, .arc 1 8, .crossing s 7 10 2 8, .crossing s 3 9 7 6,
          .crossing (!s) 4 5 10 9]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11) (strandPotential n 3)) :=
    H.of_eq (![0, 1, 2, 3] : Fin 4 → Fin 6) (id : Fin 4 → Fin 4)
      (![0, 1, 8, 10, 6, 7] : Fin 6 → Fin 13) (![0, 1, 6, 8] : Fin 4 → Fin 11)
      (![0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12] : Fin 11 → Fin 13) (id : Fin 11 → Fin 11)
      (![0, 1, 6, 8] : Fin 4 → Fin 11) (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11)
      [.crossing (!s) 4 5 1 0, .crossing s 2 3 5 4] [.arc 0 2, .arc 1 3]
      [.crossing s 7 10 2 8, .crossing s 3 9 7 6, .crossing (!s) 4 5 10 9] (strandPotential n 2)
      (hII.vec_not s) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide)
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by decide))
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  have h5a : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (0 : Fin 11) 6, .arc 1 8, .crossing s 7 10 2 8, .crossing s 3 9 7 6,
          .crossing (!s) 4 5 10 9]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 11) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.arc (1 : Fin 10) 7, .crossing s 6 9 2 7, .crossing s 3 8 6 0,
          .crossing (!s) 4 5 9 8]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3)) :=
    C.contract_of_eq ![0, 1, 2, 3, 4, 5, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9] 6 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  have h5b : ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (1 : Fin 10) 7, .crossing s 6 9 2 7, .crossing s 3 8 6 0,
          .crossing (!s) 4 5 9 8]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 10) (strandPotential n 3))
      (wiringComplex n
        [PieceCode.crossing s (6 : Fin 9) 7 2 1, .crossing s 3 8 6 0, .crossing (!s) 4 5 7 8]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3)) :=
    C.contract_of_eq ![0, 1, 2, 3, 4, 5, 6, 9, 8] ![0, 1, 2, 3, 4, 5, 6, 1, 8, 7] 7 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (wiringPiece_fst_eq_rename_strandPotential _ _ (by cases s <;> decide))
  -- the reorderings between the steps
  have p2 : [PieceCode.crossing s (11 : Fin 13) 12 10 9, .crossing (!s) 4 5 12 11,
      .crossing (!s) 6 7 1 0, .crossing s 8 10 2 7, .crossing s 3 9 8 6].Perm
      [PieceCode.crossing s (8 : Fin 13) 10 2 7, .crossing s 3 9 8 6, .crossing s 11 12 10 9,
        .crossing (!s) 4 5 12 11, .crossing (!s) 6 7 1 0] := by
    cases s <;> decide
  have p3 : [PieceCode.crossing s (8 : Fin 13) 10 7 6, .crossing s 9 12 2 10,
      .crossing s 3 11 9 8, .crossing (!s) 4 5 12 11, .crossing (!s) 6 7 1 0].Perm
      [PieceCode.crossing (!s) (6 : Fin 13) 7 1 0, .crossing s 8 10 7 6, .crossing s 9 12 2 10,
        .crossing s 3 11 9 8, .crossing (!s) 4 5 12 11] := by
    cases s <;> decide
  exact (((((((h1a.trans h1b).symm.trans h2).trans (C.perm p2 _ _)).trans h3).trans
    (C.perm p3 _ _)).trans h4).trans h5a).trans h5b

/-- **Move III for signs that do not alternate.**  Given the calculus of wirings and locality,
move III for three upward strands with crossings of one sign and move II for two upward strands
give move III for all signs such that the three strands lie in three layers. -/
theorem WiringCalculus.wiringBraidMixed (C : WiringCalculus n) (H : WiringLocality n)
    (hII : WiringBigonParallel n) (hIII : WiringBraid n) : WiringBraidMixed n := by
  intro s₁ s₂ s₃ h
  have key : (s₁ = s₂ ∧ s₂ = s₃) ∨ (s₁ = s₂ ∧ s₃ = !s₂) ∨ (s₁ = !s₂ ∧ s₃ = s₂) := by
    revert h
    cases s₁ <;> cases s₂ <;> cases s₃ <;> decide
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hIII s₁
  · exact C.complexEquiv_wiringComplex_braid_not_last H hII hIII s₁
  · exact C.complexEquiv_wiringComplex_braid_not_first H hII hIII s₃

end KhovanovRozansky
