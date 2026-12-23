/-
From wirings in strand form to wirings with arcs: a count that decides the potential of a wiring,
and the contraction of the arcs between the crossings.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract
import Canon.Lemmas.KhovanovRozansky.Moves.Shift
import Canon.Lemmas.KhovanovRozansky.Moves.StrandForm

/-!
# From wirings in strand form to wirings with arcs

The local moves on wirings are stated in strand form: the strands enter at the variables
`0, …, k - 1` and leave at the variables `k, …, 2 k - 1`, the wiring consists of crossings only,
and its complex is taken over these `2 k` variables, where it is a complex of factorizations of
`KhovanovRozansky.strandPotential n k`.  The wirings that come from diagrams have arcs between
their crossings.  This file provides the passage between the two forms.

* `KhovanovRozansky.wiringWeight l v`: the number of times the variable `v` is an end at which a
  strand leaves a factor of `l`, minus the number of times it is an end at which a strand
  arrives; `KhovanovRozansky.wiringPiece_fst_eq_sum_wiringWeight` expresses the potential of the
  wiring by these numbers, and `KhovanovRozansky.wiringPiece_fst_eq_rename_strandPotential`
  decides whether the potential is that of `k` strands placed by a map `j`.
* `KhovanovRozansky.WiringCalculus.complexEquiv_of_contracted`: a wiring with arcs that join
  variables to be removed to variables that are kept has the complex of any rearrangement of the
  contracted wiring.
* `KhovanovRozansky.WiringCalculus.complexEquiv_of_strandForm`: two wirings with arcs whose
  contracted forms have equivalent complexes have equivalent complexes.
* `KhovanovRozansky.WiringCalculus.complexEquiv_of_braidMixed`: move III for wirings with arcs,
  from its strand form `KhovanovRozansky.WiringBraidMixed n` for the two sides
  `KhovanovRozansky.braidLeft`, `KhovanovRozansky.braidRight` of the braid relation, with
  decidable hypotheses.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

section Weight

variable [DecidableEq ι]

/-- The weight of the variable `v` in a code: the number of ends of the factor at `v` at which a
strand leaves, minus the number of those at which a strand arrives. -/
def PieceCode.weight : PieceCode ι → ι → ℤ
  | .crossing _ i₁ i₂ i₃ i₄, v =>
    (if v = i₁ then 1 else 0) + (if v = i₂ then 1 else 0) - (if v = i₃ then 1 else 0) -
      (if v = i₄ then 1 else 0)
  | .arc j i, v => (if v = i then 1 else 0) - (if v = j then 1 else 0)
  | .circle, _ => 0

/-- The weight of the variable `v` in a wiring: the sum of its weights in the factors. -/
def wiringWeight (l : List (PieceCode ι)) (v : ι) : ℤ :=
  (l.map fun p => p.weight v).sum

/-- The weight of the variable `v` among the ends of `k` strands placed by the map `j`: the
number of strands that leave at `v` minus the number of strands that enter at `v`. -/
def strandWeight {k : ℕ} (j : Fin (k + k) → ι) (v : ι) : ℤ :=
  ((List.finRange k).map fun i =>
    ((if v = j (Fin.natAdd k i) then 1 else 0) -
      (if v = j (Fin.castAdd k i) then 1 else 0) : ℤ)).sum

variable [Fintype ι]

/-- The potential of a code is the sum of the powers `xᵥⁿ⁺¹` with the weights of the code. -/
theorem PieceCode.potential_eq_sum_weight (p : PieceCode ι) :
    p.potential n = ∑ v, (p.weight v : MvPolynomial ι ℚ) * MvPolynomial.X v ^ (n + 1) := by
  cases p with
  | crossing s i₁ i₂ i₃ i₄ =>
    simp only [PieceCode.weight, PieceCode.potential, crossingPotential, Int.cast_add,
      Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  | arc j i =>
    simp only [PieceCode.weight, PieceCode.potential, Int.cast_sub, Int.cast_ite, Int.cast_one,
      Int.cast_zero, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | circle =>
    simp only [PieceCode.weight, PieceCode.potential, Int.cast_zero, zero_mul,
      Finset.sum_const_zero]

/-- The potential of a wiring is the sum of the powers `xᵥⁿ⁺¹` with the weights of the wiring. -/
theorem wiringPiece_fst_eq_sum_wiringWeight (l : List (PieceCode ι)) :
    (wiringPiece n l).1 =
      ∑ v, (wiringWeight l v : MvPolynomial ι ℚ) * MvPolynomial.X v ^ (n + 1) := by
  induction l with
  | nil =>
    rw [wiringPiece_fst]
    simp [wiringWeight]
  | cons p l ih =>
    rw [wiringPiece_cons_fst, ih, p.potential_eq_sum_weight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [wiringWeight, List.map_cons, List.sum_cons, Int.cast_add, add_mul]

/-- The potential of `k` strands placed by a map `j` is the sum of the powers `xᵥⁿ⁺¹` with the
weights of the ends of the strands. -/
theorem rename_strandPotential {k : ℕ} (j : Fin (k + k) → ι) :
    MvPolynomial.rename j (strandPotential n k) =
      ∑ v, (strandWeight j v : MvPolynomial ι ℚ) * MvPolynomial.X v ^ (n + 1) := by
  have h1 : ∀ v, (strandWeight j v : MvPolynomial ι ℚ) * MvPolynomial.X v ^ (n + 1) =
      ∑ i : Fin k, ((if v = j (Fin.natAdd k i) then MvPolynomial.X v ^ (n + 1) else 0) -
        (if v = j (Fin.castAdd k i) then MvPolynomial.X v ^ (n + 1) else 0)) := by
    intro v
    rw [strandWeight, ← Fin.sum_univ_def, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, ite_mul, one_mul,
      zero_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [strandPotential, map_sum, map_sub, map_pow, MvPolynomial.rename_X,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The potential of a wiring is that of `k` strands** placed by the map `j` when every
variable has the same weight in the wiring as among the ends of the strands. -/
theorem wiringPiece_fst_eq_rename_strandPotential {k : ℕ} (l : List (PieceCode ι))
    (j : Fin (k + k) → ι) (h : ∀ v, wiringWeight l v = strandWeight j v) :
    (wiringPiece n l).1 = MvPolynomial.rename j (strandPotential n k) := by
  rw [wiringPiece_fst_eq_sum_wiringWeight, rename_strandPotential]
  exact Finset.sum_congr rfl fun v _ => by rw [h v]

end Weight

/-- **Contraction to a rearranged wiring.**  Let a wiring `L` over the variables `ι` consist, up
to the order of its factors, of arcs joining each variable `x` of a list `xs` to a variable `p x`
outside the list, and of other factors `l`; let `e : ι' → ι` be injective with the variables
outside `xs` as its image, and `σ` a retraction onto `ι'` that sends each `x` of the list where
it sends `p x`.  Then the complex of `L` is equivalent to that of any rearrangement `A` of the
wiring `l` with its variables replaced by `σ`. -/
theorem WiringCalculus.complexEquiv_of_contracted (C : WiringCalculus n) (e : ι' → ι)
    (he : Function.Injective e) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x) (xs : List ι)
    (hxs : xs.Nodup) (hmem : ∀ x, x ∈ xs ↔ ∀ y, e y ≠ x) (p : ι → ι) (dir : ι → Bool)
    (hp : ∀ x ∈ xs, σ (p x) = σ x) (hpk : ∀ x ∈ xs, p x ∉ xs) (f' : κ → ι')
    (hf' : Function.Injective f') (w : MvPolynomial κ ℚ) (l L : List (PieceCode ι))
    (A : List (PieceCode ι')) (hL : L.Perm (xs.map (parentArc p dir) ++ l))
    (hA : (l.map (PieceCode.map σ)).Perm A)
    (hw : (wiringPiece n L).1 = MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv (wiringComplex n L (e ∘ f') w) (wiringComplex n A f' w) := by
  classical
  have hmem' : ∀ x, x ∈ xs ↔ x ∉ Set.range e := fun x =>
    (hmem x).trans ⟨fun h ⟨y, hy⟩ => h y hy, fun h y hy => h ⟨y, hy⟩⟩
  refine (C.multiContract e he σ hσe xs hxs hmem' p dir (fun x => if x ∈ xs then 1 else 0) hp
    (fun x hx => ?_) f' hf' w l L hL hw).trans (C.perm hA f' w)
  rw [if_neg (hpk x hx), if_pos hx]
  exact Nat.zero_lt_one

/-- **From strand form to wirings with arcs.**  If two wirings `L`, `L'` with arcs contract to
rearrangements of wirings `A`, `B` over the variables `ι'`, by contractions that agree on the
boundary, and the complexes of `A` and `B` are equivalent up to `s` shifts of the parity, then
so are the complexes of `L` and `L'`. -/
theorem WiringCalculus.complexEquiv_of_strandForm (C : WiringCalculus n) {ι'' : Type}
    (e : ι' → ι) (e' : ι'' → ι)
    (he : Function.Injective e) (he' : Function.Injective e') (σ : ι → ι') (σ' : ι → ι'')
    (hσe : ∀ x, σ (e x) = x) (hσe' : ∀ x, σ' (e' x) = x) (xs xs' : List ι) (hxs : xs.Nodup)
    (hxs' : xs'.Nodup) (hmem : ∀ x, x ∈ xs ↔ ∀ y, e y ≠ x) (hmem' : ∀ x, x ∈ xs' ↔ ∀ y, e' y ≠ x)
    (p p' : ι → ι) (dir dir' : ι → Bool) (hp : ∀ x ∈ xs, σ (p x) = σ x)
    (hp' : ∀ x ∈ xs', σ' (p' x) = σ' x) (hpk : ∀ x ∈ xs, p x ∉ xs) (hpk' : ∀ x ∈ xs', p' x ∉ xs')
    (f' : κ → ι') (f'' : κ → ι'') (hf' : Function.Injective f') (hf'' : Function.Injective f'')
    (hff : e ∘ f' = e' ∘ f'')
    (w : MvPolynomial κ ℚ) (l l' L L' : List (PieceCode ι)) (A : List (PieceCode ι'))
    (B : List (PieceCode ι'')) (hL : L.Perm (xs.map (parentArc p dir) ++ l))
    (hL' : L'.Perm (xs'.map (parentArc p' dir') ++ l'))
    (hA : (l.map (PieceCode.map σ)).Perm A) (hB : (l'.map (PieceCode.map σ')).Perm B)
    (hw : (wiringPiece n L).1 = MvPolynomial.rename (e ∘ f') w)
    (hw' : (wiringPiece n L').1 = MvPolynomial.rename (e ∘ f') w) (s : ℕ)
    (hAB : ComplexEquiv (wiringComplex n A f' w) (shiftIter s (wiringComplex n B f'' w))) :
    ComplexEquiv (wiringComplex n L (e ∘ f') w) (shiftIter s (wiringComplex n L' (e ∘ f') w)) := by
  have h1 := C.complexEquiv_of_contracted e he σ hσe xs hxs hmem p dir hp hpk f' hf' w l L A hL
    hA hw
  have h2 := C.complexEquiv_of_contracted e' he' σ' hσe' xs' hxs' hmem' p' dir' hp' hpk' f'' hf''
    w l' L' B hL' hB (by rw [← hff]; exact hw')
  rw [← hff] at h2
  exact (h1.trans hAB).trans (h2.symm.shiftIter s)

/-- The left side of the braid relation in strand form: three strands enter at `0, 1, 2` and
leave at `3, 4, 5`; the strands in the positions `(1, 2)`, then `(2, 3)`, then `(1, 2)` cross,
with the signs `s₁`, `s₂`, `s₃`; the inner variables are `6, 7` (after the first crossing) and
`8`. -/
def braidLeft (s₁ s₂ s₃ : Bool) : List (PieceCode (Fin 9)) :=
  [.crossing s₁ 6 7 1 0, .crossing s₂ 8 5 2 7, .crossing s₃ 3 4 8 6]

/-- The right side of the braid relation in strand form: the strands in the positions `(2, 3)`,
then `(1, 2)`, then `(2, 3)` cross, with the signs `s₃`, `s₂`, `s₁`, so that each pair of
strands keeps the sign of its crossing. -/
def braidRight (s₁ s₂ s₃ : Bool) : List (PieceCode (Fin 9)) :=
  [.crossing s₃ 6 7 2 1, .crossing s₂ 3 8 6 0, .crossing s₁ 4 5 7 8]

/-- **From the braid relation to wirings with arcs.**  Let `L` and `L'` be wirings over finitely
many variables that consist, up to the order of their factors, of arcs from variables `p x` to
the variables `x` of a list `xs` and of three crossings each; let the contraction of these arcs
turn them, in suitable names `σ`, `σ'` of the remaining nine variables, into the left and the
right side of the braid relation with signs that do not alternate (in this order if `lr`, in the
other order if not), the six ends being placed by the same map `j`.  Then `L` and `L'` have
equivalent complexes over the six ends.  The conditions are gathered in seven hypotheses, each of
which is decidable for explicit wirings. -/
theorem WiringCalculus.complexEquiv_of_braidMixed (C : WiringCalculus n)
    (hbraid : WiringBraidMixed n) [Fintype ι] [DecidableEq ι] (L L' l l' : List (PieceCode ι))
    (j : Fin (3 + 3) → ι) (lr s₁ s₂ s₃ : Bool) (e e' : Fin 9 → ι) (σ σ' : ι → Fin 9)
    (xs : List ι) (p : ι → ι)
    (h₁ : ¬ (s₁ ≠ s₂ ∧ s₂ ≠ s₃) ∧ Function.Injective e ∧ Function.Injective e' ∧
      (∀ x, σ (e x) = x) ∧ ∀ x, σ' (e' x) = x)
    (h₂ : xs.Nodup ∧ ∀ x ∈ xs, p x ∉ xs)
    (h₂' : (∀ x ∈ xs, σ (p x) = σ x) ∧ ∀ x ∈ xs, σ' (p x) = σ' x)
    (h₂'' : (∀ x, x ∈ xs ↔ ∀ y, e y ≠ x) ∧ ∀ x, x ∈ xs ↔ ∀ y, e' y ≠ x)
    (h₃ : (∀ i, j i = e (Fin.castLE (by norm_num) i)) ∧
      ∀ i, j i = e' (Fin.castLE (by norm_num) i))
    (h₄ : L.Perm (xs.map (fun x => PieceCode.arc (p x) x) ++ l) ∧
      L'.Perm (xs.map (fun x => PieceCode.arc (p x) x) ++ l') ∧
      (l.map (PieceCode.map σ)).Perm (if lr then braidLeft s₁ s₂ s₃ else braidRight s₁ s₂ s₃) ∧
      (l'.map (PieceCode.map σ')).Perm (if lr then braidRight s₁ s₂ s₃ else braidLeft s₁ s₂ s₃))
    (h₅ : (∀ v, wiringWeight L v = strandWeight j v) ∧
      ∀ v, wiringWeight L' v = strandWeight j v) :
    ComplexEquiv (wiringComplex n L j (strandPotential n 3))
      (wiringComplex n L' j (strandPotential n 3)) := by
  obtain ⟨hs, he, he', hσe, hσe'⟩ := h₁
  obtain ⟨hxs, hpk⟩ := h₂
  obtain ⟨hp, hp'⟩ := h₂'
  obtain ⟨hmem, hmem'⟩ := h₂''
  obtain ⟨hj, hj'⟩ := h₃
  obtain ⟨hL, hL', hA, hB⟩ := h₄
  obtain ⟨hw, hw'⟩ := h₅
  obtain rfl : j = e ∘ (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) := funext hj
  have hff : e ∘ (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) =
      e' ∘ (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) := funext hj'
  have harc : (fun x => PieceCode.arc (p x) x) = parentArc p fun _ => true := rfl
  rw [harc] at hL hL'
  have hcast : Function.Injective (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) :=
    Fin.castLE_injective _
  have hAB : ComplexEquiv
      (wiringComplex n (if lr then braidLeft s₁ s₂ s₃ else braidRight s₁ s₂ s₃)
        (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3))
      (shiftIter 0 (wiringComplex n (if lr then braidRight s₁ s₂ s₃ else braidLeft s₁ s₂ s₃)
        (Fin.castLE (by norm_num) : Fin (3 + 3) → Fin 9) (strandPotential n 3))) := by
    rw [shiftIter_zero]
    cases lr
    · exact (hbraid s₁ s₂ s₃ hs).symm
    · exact hbraid s₁ s₂ s₃ hs
  exact C.complexEquiv_of_strandForm e e' he he' σ σ' hσe hσe' xs xs hxs hxs hmem hmem' p p
    (fun _ => true) (fun _ => true) hp hp' hpk hpk _ _ hcast hcast hff (strandPotential n 3) l l'
    L L' _ _ hL hL' hA hB (wiringPiece_fst_eq_rename_strandPotential L _ hw)
    (wiringPiece_fst_eq_rename_strandPotential L' _ hw') 0 hAB

end KhovanovRozansky
