/-
The model of the holonomy of a braid word in hierarchical position, on the edges.
-/
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.KZAssociator.ModelAsymptotic
import Canon.Lemmas.Braid.Geometric

/-!
# The model of the holonomy of a braid word, on the edges

A braid word on `N` strands is performed from the top down.  The strands are labelled by their
bottom places (the edges); a placement `σ`, a permutation of `Fin N`, says which edge `σ q` sits at
the place `q` at a given height.  For the Knizhnik–Zamolodchikov connection in hierarchical
position the holonomy of a letter `(p, b)` below which the placement is `σ` is, up to factors that
are exponentials of the sums `C_p` of chords from the places before `p`,
`Φ(A', B)⁻¹ * exp (± π i B) * Φ(A, B)`, where `B` is the scaled chord of the two edges of the
letter, `A` is `C_p` below the letter and `A'` is `C_p` above it.

## Main definitions

* `Kontsevich.Plat.edgeChordSum σ j`: the sum `C_j` of the chords, scaled by `1 / (2 π i)`, from
  the edges at the places before `j` to the edge at the place `j`.
* `Kontsevich.Plat.edgePairChord σ p`: the scaled chord of the two edges of the letter `p`.
* `Kontsevich.Plat.letterModel σ p b`, `Kontsevich.Plat.wordModel W`: the models; the placement
  below a letter of a word is `Braid.strandPerm` of the rest of the word.
* `Kontsevich.Plat.regGen σ`: the sum of the `(N - 1 - j) • C_j`, whose exponentials are the
  regularising factors.

## Main results

* `Kontsevich.Plat.edgeChordSum_mul_comm`: the sums `C_j` commute with each other.
* `Kontsevich.Plat.regGen_letter`: between the regularising factors of the placements above and
  below it a letter keeps only the exponentials of the two sums `C_p`.
-/

open StrandChord StrandChord.ChordAlgebra StrandChord.CompletedChordAlgebra KZAssociator Braid

noncomputable section

namespace Kontsevich

namespace Plat

section Chords

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (c : ℂ)

/-- A scaled chord between two members of a family of strands commutes with the sum of the
scaled chords from the members of the family to a strand outside it: the four-term relation. -/
theorem commute_chordPart_sum {f : κ → ι} (hf : Function.Injective f) (s : Finset κ) {a b k : κ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hk : k ∉ s) :
    Commute (chordPart ℂ c (f a) (f b) : ChordAlgebra ℂ ι)
      (∑ i ∈ s, (chordPart ℂ c (f i) (f k) : ChordAlgebra ℂ ι)) := by
  have hak : a ≠ k := fun h => hk (h ▸ ha)
  have hbk : b ≠ k := fun h => hk (h ▸ hb)
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  rw [← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase (s.erase a) _ hb', ← add_assoc]
  refine Commute.add_right ?_ (Commute.sum_right _ _ _ fun i hi => ?_)
  · exact chordPart_mul_add c (hf.ne hab) (hf.ne hak) (hf.ne hbk)
  · have hib : i ≠ b := (Finset.mem_erase.1 hi).1
    have hia : i ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
    have his : i ∈ s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2
    have hik : i ≠ k := fun h => hk (h ▸ his)
    exact chordPart_mul_comm c (hf.ne hab) (hf.ne hik) (hf.ne hia.symm) (hf.ne hak)
      (hf.ne hib.symm) (hf.ne hbk)

omit [DecidableEq κ] in
/-- A scaled chord between two strands commutes with a sum of scaled chords none of which has an
end on one of the two strands. -/
theorem commute_chordPart_sum_of_disjoint {f : κ → ι} (hf : Function.Injective f) (s : Finset κ)
    {a b k : κ} (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) (hk : k ∉ s) (hak : a ≠ k) (hbk : b ≠ k) :
    Commute (chordPart ℂ c (f a) (f b) : ChordAlgebra ℂ ι)
      (∑ i ∈ s, (chordPart ℂ c (f i) (f k) : ChordAlgebra ℂ ι)) := by
  refine Commute.sum_right _ _ _ fun i hi => ?_
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  have hib : i ≠ b := fun h => hb (h ▸ hi)
  have hik : i ≠ k := fun h => hk (h ▸ hi)
  exact chordPart_mul_comm c (hf.ne hab) (hf.ne hik) (hf.ne hia.symm) (hf.ne hak)
    (hf.ne hib.symm) (hf.ne hbk)

end Chords

variable {N : ℕ}

/-- The scalar `1 / (2 π i)` of the Knizhnik–Zamolodchikov connection. -/
def kzScalar : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹

/-- The lower of the two places `p`, `p + 1` of the letter `p`. -/
def lowerPlace (p : Fin (N - 1)) : Fin N := ⟨p.val, by omega⟩

/-- The upper of the two places `p`, `p + 1` of the letter `p`. -/
def upperPlace (p : Fin (N - 1)) : Fin N := ⟨p.val + 1, by omega⟩

/-- The two places of a letter are different. -/
theorem lowerPlace_ne_upperPlace (p : Fin (N - 1)) : lowerPlace p ≠ upperPlace p := by
  intro h
  have := congrArg Fin.val h
  simp [lowerPlace, upperPlace] at this

/-- The transposition of the two places of a letter. -/
theorem adjSwap_eq_swap (p : Fin (N - 1)) :
    BraidGroup.adjSwap N p = Equiv.swap (lowerPlace p) (upperPlace p) := rfl

/-- The sum `C_j` on the edges: the sum of the scaled chords from the edges at the places before
`j` to the edge at the place `j`, for the placement `σ` of the edges. -/
def edgeChordSum (σ : Equiv.Perm (Fin N)) (j : Fin N) : degreePart ℂ (Fin N) 1 :=
  ∑ i ∈ Finset.univ.filter (· < j), chordPart ℂ kzScalar (σ i) (σ j)

/-- The scaled chord between the edges at the two places of the letter `p`. -/
def edgePairChord (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) : degreePart ℂ (Fin N) 1 :=
  chordPart ℂ kzScalar (σ (lowerPlace p)) (σ (upperPlace p))

/-- The model of the holonomy of the letter `(p, b)` on the edges, `σ` being the placement below
the letter: `Φ(A', B)⁻¹ * exp (± π i B) * Φ(A, B)` with `B` the scaled chord of the two edges of the
letter, `A` the sum `C_p` below the letter and `A'` the sum `C_p` above it. -/
def letterModel (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) (b : Bool) :
    CompletedChordAlgebra ℂ (Fin N) :=
  kzPhi (edgePairChord σ p) (edgeChordSum (σ * BraidGroup.adjSwap N p) (lowerPlace p)) *
    expS (edgePairChord σ p)
      (if b then (Real.pi : ℂ) * Complex.I else -((Real.pi : ℂ) * Complex.I)) *
    kzPhi (edgeChordSum σ (lowerPlace p)) (edgePairChord σ p)

/-- The model of the holonomy of a word on the edges: the product of the models of its letters,
the first letter on top; the placement below a letter is `Braid.strandPerm` of the rest of the
word, the placement below the word being the identity. -/
def wordModel : List (Fin (N - 1) × Bool) → CompletedChordAlgebra ℂ (Fin N)
  | [] => 1
  | a :: W => letterModel (strandPerm W) a.1 a.2 * wordModel W

/-- The element of degree one whose exponentials are the regularising factors of the
hierarchical position: the sum of the `(N - 1 - j) • C_j`. -/
def regGen (σ : Equiv.Perm (Fin N)) : degreePart ℂ (Fin N) 1 :=
  ∑ j : Fin N, ((N - 1 - j.val : ℕ) : ℂ) • edgeChordSum σ j

/-- The places before a place, as a set of the sum `C_j`. -/
theorem mem_filter_lt {i j : Fin N} : i ∈ Finset.univ.filter (· < j) ↔ i < j := by
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- A place is not before itself. -/
theorem notMem_filter_lt (j : Fin N) : j ∉ Finset.univ.filter (· < j) := fun h =>
  lt_irrefl _ (mem_filter_lt.1 h)

/-- The lower place of a letter is before its upper place. -/
theorem lowerPlace_lt_upperPlace (p : Fin (N - 1)) : lowerPlace p < upperPlace p := by
  rw [Fin.lt_def]
  simp [lowerPlace, upperPlace]

/-- A place before the lower place of a letter is not its upper place. -/
theorem ne_upperPlace_of_lt {p : Fin (N - 1)} {i : Fin N} (h : i < lowerPlace p) :
    i ≠ upperPlace p :=
  (h.trans (lowerPlace_lt_upperPlace p)).ne

/-- The underlying element of the sum `C_j`. -/
theorem coe_edgeChordSum (σ : Equiv.Perm (Fin N)) (j : Fin N) :
    (edgeChordSum σ j : ChordAlgebra ℂ (Fin N)) =
      ∑ i ∈ Finset.univ.filter (· < j),
        (chordPart ℂ kzScalar (σ i) (σ j) : ChordAlgebra ℂ (Fin N)) := by
  unfold edgeChordSum
  rw [Submodule.coe_sum]

/-- The sums `C_j` commute with each other. -/
theorem edgeChordSum_mul_comm (σ : Equiv.Perm (Fin N)) (j k : Fin N) :
    (edgeChordSum σ j : ChordAlgebra ℂ (Fin N)) * edgeChordSum σ k =
      edgeChordSum σ k * edgeChordSum σ j := by
  have key : ∀ j k : Fin N, j < k →
      Commute (edgeChordSum σ j : ChordAlgebra ℂ (Fin N)) (edgeChordSum σ k) := by
    intro j k hjk
    rw [coe_edgeChordSum, coe_edgeChordSum]
    refine Commute.sum_left _ _ _ fun a ha => ?_
    have haj : a < j := mem_filter_lt.1 ha
    exact commute_chordPart_sum kzScalar σ.injective _ (a := a) (b := j) (k := k)
      (mem_filter_lt.2 (haj.trans hjk)) (mem_filter_lt.2 hjk) haj.ne (notMem_filter_lt k)
  rcases lt_trichotomy j k with h | h | h
  · exact (key j k h).eq
  · rw [h]
  · exact (key k j h).eq.symm

/-- The chord of a letter commutes with the sums `C_j` of the places before the letter. -/
theorem edgePairChord_mul_edgeChordSum_of_lt (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1))
    {j : Fin N} (hj : j < lowerPlace p) :
    (edgePairChord σ p : ChordAlgebra ℂ (Fin N)) * edgeChordSum σ j =
      edgeChordSum σ j * edgePairChord σ p := by
  have hju : j < upperPlace p := hj.trans (lowerPlace_lt_upperPlace p)
  rw [coe_edgeChordSum]
  exact (commute_chordPart_sum_of_disjoint kzScalar σ.injective _ (a := lowerPlace p)
    (b := upperPlace p) (k := j) (fun h => lt_asymm hj (mem_filter_lt.1 h))
    (fun h => lt_asymm hju (mem_filter_lt.1 h)) (lowerPlace_ne_upperPlace p)
    (notMem_filter_lt j) hj.ne' hju.ne').eq

/-- The chord of a letter commutes with the sums `C_j` of the places after the letter. -/
theorem edgePairChord_mul_edgeChordSum_of_gt (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1))
    {j : Fin N} (hj : upperPlace p < j) :
    (edgePairChord σ p : ChordAlgebra ℂ (Fin N)) * edgeChordSum σ j =
      edgeChordSum σ j * edgePairChord σ p := by
  have hjl : lowerPlace p < j := (lowerPlace_lt_upperPlace p).trans hj
  rw [coe_edgeChordSum]
  exact (commute_chordPart_sum kzScalar σ.injective _ (a := lowerPlace p) (b := upperPlace p)
    (k := j) (mem_filter_lt.2 hjl) (mem_filter_lt.2 hj) (lowerPlace_ne_upperPlace p)
    (notMem_filter_lt j)).eq

/-- The places before the upper place of a letter are its lower place and the places before
it. -/
theorem filter_lt_upperPlace (p : Fin (N - 1)) :
    Finset.univ.filter (· < upperPlace p) =
      insert (lowerPlace p) (Finset.univ.filter (· < lowerPlace p)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.ext_iff, lowerPlace, upperPlace]
  omega

/-- The sum `C_{p+1}` is the sum `C_p` of the placement above the letter `p` plus the chord of
the letter. -/
theorem edgeChordSum_upperPlace (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) :
    edgeChordSum σ (upperPlace p) =
      edgeChordSum (σ * BraidGroup.adjSwap N p) (lowerPlace p) + edgePairChord σ p := by
  unfold edgeChordSum edgePairChord
  rw [filter_lt_upperPlace, Finset.sum_insert (notMem_filter_lt _), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hil : i < lowerPlace p := mem_filter_lt.1 hi
  have hiu : i ≠ upperPlace p := ne_upperPlace_of_lt hil
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, adjSwap_eq_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hil.ne hiu]

/-- The chord of a letter is the same for the placements below and above the letter. -/
theorem edgePairChord_mul_adjSwap (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) :
    edgePairChord (σ * BraidGroup.adjSwap N p) p = edgePairChord σ p := by
  unfold edgePairChord
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, adjSwap_eq_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  exact chordPart_comm kzScalar (σ.injective.ne (lowerPlace_ne_upperPlace p).symm)

/-- Exchanging the edges at the two places of a letter twice gives the placement back. -/
theorem mul_adjSwap_mul_adjSwap (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) :
    σ * BraidGroup.adjSwap N p * BraidGroup.adjSwap N p = σ := by
  rw [mul_assoc, adjSwap_eq_swap, Equiv.swap_mul_self, mul_one]

/-- The sum `C_{p+1}` of the placement above the letter `p` is the sum `C_p` of the placement
below it plus the chord of the letter. -/
theorem edgeChordSum_mul_adjSwap_upperPlace (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) :
    edgeChordSum (σ * BraidGroup.adjSwap N p) (upperPlace p) =
      edgeChordSum σ (lowerPlace p) + edgePairChord σ p := by
  rw [edgeChordSum_upperPlace, mul_adjSwap_mul_adjSwap, edgePairChord_mul_adjSwap]

/-- The sums `C_j` at the places other than the two places of a letter are the same for the
placements below and above the letter. -/
theorem edgeChordSum_mul_adjSwap_of_ne (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) {j : Fin N}
    (hl : j ≠ lowerPlace p) (hu : j ≠ upperPlace p) :
    edgeChordSum (σ * BraidGroup.adjSwap N p) j = edgeChordSum σ j := by
  unfold edgeChordSum
  have hj : BraidGroup.adjSwap N p j = j := by
    rw [adjSwap_eq_swap, Equiv.swap_apply_of_ne_of_ne hl hu]
  refine Finset.sum_equiv (BraidGroup.adjSwap N p) (fun i => ?_) (fun i _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [adjSwap_eq_swap, Equiv.swap_apply_def]
    have h1 : j.val ≠ p.val := fun h => hl (Fin.ext h)
    have h2 : j.val ≠ p.val + 1 := fun h => hu (Fin.ext h)
    split_ifs with h3 h4
    · rw [h3, Fin.lt_def, Fin.lt_def]
      simp only [lowerPlace, upperPlace]
      omega
    · rw [h4, Fin.lt_def, Fin.lt_def]
      simp only [lowerPlace, upperPlace]
      omega
    · rfl
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hj]

/-- The chord of a letter commutes with the sum of the two sums `C_p` and `C_{p+1}`. -/
theorem edgePairChord_mul_edgeChordSum_add (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) :
    (edgePairChord σ p : ChordAlgebra ℂ (Fin N)) *
        (edgeChordSum σ (lowerPlace p) + edgeChordSum σ (upperPlace p)) =
      (edgeChordSum σ (lowerPlace p) + edgeChordSum σ (upperPlace p)) * edgePairChord σ p := by
  have e : (edgeChordSum σ (lowerPlace p) : ChordAlgebra ℂ (Fin N)) +
        edgeChordSum σ (upperPlace p) =
      ∑ i ∈ Finset.univ.filter (· < lowerPlace p),
        ((chordPart ℂ kzScalar (σ (lowerPlace p)) (σ i) : ChordAlgebra ℂ (Fin N)) +
          chordPart ℂ kzScalar (σ (upperPlace p)) (σ i)) + edgePairChord σ p := by
    rw [edgeChordSum_upperPlace, Submodule.coe_add, ← add_assoc, coe_edgeChordSum,
      coe_edgeChordSum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil : i < lowerPlace p := mem_filter_lt.1 hi
    have hiu : i ≠ upperPlace p := ne_upperPlace_of_lt hil
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, adjSwap_eq_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hil.ne hiu, chordPart_comm kzScalar (σ.injective.ne hil.ne),
      chordPart_comm kzScalar (σ.injective.ne hiu)]
  rw [e]
  refine (Commute.add_right (Commute.sum_right _ _ _ fun i hi => ?_) (Commute.refl _)).eq
  have hil : i < lowerPlace p := mem_filter_lt.1 hi
  have hiu : i ≠ upperPlace p := ne_upperPlace_of_lt hil
  exact chordPart_mul_add kzScalar (σ.injective.ne (lowerPlace_ne_upperPlace p))
    (σ.injective.ne hil.ne') (σ.injective.ne hiu.symm)

/-- The part of `regGen` that the letter `p` does not change: the terms of the places other than
the two places of the letter, and the multiple of `C_p + C_{p+1}`. -/
def regRest (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) : degreePart ℂ (Fin N) 1 :=
  ∑ j ∈ (Finset.univ.erase (lowerPlace p)).erase (upperPlace p),
      ((N - 1 - j.val : ℕ) : ℂ) • edgeChordSum σ j +
    ((N - 1 - (p.val + 1) : ℕ) : ℂ) •
      (edgeChordSum σ (lowerPlace p) + edgeChordSum σ (upperPlace p))

/-- The generator of the regularising factors is the part that the letter `p` does not change
plus the sum `C_p`. -/
theorem regGen_eq_regRest_add (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) :
    regGen σ = regRest σ p + edgeChordSum σ (lowerPlace p) := by
  have hu : upperPlace p ∈ Finset.univ.erase (lowerPlace p) :=
    Finset.mem_erase.2 ⟨(lowerPlace_ne_upperPlace p).symm, Finset.mem_univ _⟩
  have hp : N - 1 - p.val = N - 1 - (p.val + 1) + 1 := by
    have := p.isLt
    omega
  unfold regGen regRest
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lowerPlace p)),
    ← Finset.add_sum_erase _ _ hu]
  have e1 : ((N - 1 - (lowerPlace p).val : ℕ) : ℂ) • edgeChordSum σ (lowerPlace p) =
      ((N - 1 - (p.val + 1) : ℕ) : ℂ) • edgeChordSum σ (lowerPlace p) +
        edgeChordSum σ (lowerPlace p) := by
    show ((N - 1 - p.val : ℕ) : ℂ) • edgeChordSum σ (lowerPlace p) = _
    rw [hp, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  rw [e1, smul_add]
  show _ + (((N - 1 - (p.val + 1) : ℕ) : ℂ) • edgeChordSum σ (upperPlace p) + _) = _
  abel

/-- The part of `regGen` that a letter does not change is the same for the placements below and
above the letter. -/
theorem regRest_mul_adjSwap (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) :
    regRest (σ * BraidGroup.adjSwap N p) p = regRest σ p := by
  unfold regRest
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : j ≠ upperPlace p := (Finset.mem_erase.1 hj).1
    have h2 : j ≠ lowerPlace p := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    rw [edgeChordSum_mul_adjSwap_of_ne σ p h2 h1]
  · congr 1
    rw [edgeChordSum_mul_adjSwap_upperPlace, edgeChordSum_upperPlace σ p]
    abel

/-- The part of `regGen` that a letter does not change commutes with every sum `C_k`. -/
theorem regRest_mul_edgeChordSum (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) (k : Fin N) :
    (regRest σ p : ChordAlgebra ℂ (Fin N)) * edgeChordSum σ k =
      edgeChordSum σ k * regRest σ p := by
  unfold regRest
  rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_add]
  refine (Commute.add_left (Commute.sum_left _ _ _ fun j _ => ?_)
    (Commute.smul_left (Commute.add_left ?_ ?_) _)).eq
  · rw [Submodule.coe_smul]
    exact Commute.smul_left (edgeChordSum_mul_comm σ j k) _
  · exact edgeChordSum_mul_comm σ _ k
  · exact edgeChordSum_mul_comm σ _ k

/-- The part of `regGen` that a letter does not change commutes with the chord of the
letter. -/
theorem regRest_mul_edgePairChord (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) :
    (regRest σ p : ChordAlgebra ℂ (Fin N)) * edgePairChord σ p =
      edgePairChord σ p * regRest σ p := by
  unfold regRest
  rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_add]
  refine (Commute.add_left (Commute.sum_left _ _ _ fun j hj => ?_)
    (Commute.smul_left ?_ _)).eq
  · have h1 : j ≠ upperPlace p := (Finset.mem_erase.1 hj).1
    have h2 : j ≠ lowerPlace p := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    rw [Submodule.coe_smul]
    refine Commute.smul_left ?_ _
    rcases lt_or_gt_of_ne h2 with h | h
    · exact (edgePairChord_mul_edgeChordSum_of_lt σ p h).symm
    · have h3 : upperPlace p < j := by
        have h4 : j.val ≠ p.val + 1 := fun e => h1 (Fin.ext e)
        have h5 : p.val < j.val := h
        rw [Fin.lt_def]
        show p.val + 1 < j.val
        omega
      exact (edgePairChord_mul_edgeChordSum_of_gt σ p h3).symm
  · exact (edgePairChord_mul_edgeChordSum_add σ p).symm

/-- **The regularised letter.**  Between the regularising factors of the placements above and
below it, the model of a letter keeps only the exponentials of the sums `C_p` above and below:
all the other factors commute with the model and cancel. -/
theorem regGen_letter (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) (b : Bool) (s : ℂ) :
    expS (regGen (σ * BraidGroup.adjSwap N p)) s * letterModel σ p b * expS (regGen σ) (-s) =
      expS (edgeChordSum (σ * BraidGroup.adjSwap N p) (lowerPlace p)) s * letterModel σ p b *
        expS (edgeChordSum σ (lowerPlace p)) (-s) := by
  have hRA := regRest_mul_edgeChordSum σ p (lowerPlace p)
  have hRA' := regRest_mul_edgeChordSum (σ * BraidGroup.adjSwap N p) p (lowerPlace p)
  rw [regRest_mul_adjSwap] at hRA'
  have hRB := regRest_mul_edgePairChord σ p
  have h1 : regGen (σ * BraidGroup.adjSwap N p) =
      regRest σ p + edgeChordSum (σ * BraidGroup.adjSwap N p) (lowerPlace p) := by
    rw [regGen_eq_regRest_add _ p, regRest_mul_adjSwap]
  have hc1 := commute_expS_expS (regRest σ p)
    (edgeChordSum (σ * BraidGroup.adjSwap N p) (lowerPlace p)) hRA' s s
  have hcL : Commute (letterModel σ p b) (expS (regRest σ p) (-s)) := by
    unfold letterModel
    refine Commute.mul_left (Commute.mul_left ?_ ?_) ?_
    · exact commute_expS_of_commute _ (commute_kzPhi _ _ _ hRB hRA') _
    · exact commute_expS_expS _ _ hRB.symm _ _
    · exact commute_expS_of_commute _ (commute_kzPhi _ _ _ hRA hRB) _
  rw [h1, regGen_eq_regRest_add σ p, expS_add_of_commute _ _ hRA' s,
    expS_add_of_commute _ _ hRA (-s), hc1.eq]
  have e : ∀ x y l z w : CompletedChordAlgebra ℂ (Fin N),
      x * y * l * (z * w) = x * (y * (l * z)) * w := fun x y l z w => by
    simp only [mul_assoc]
  rw [e, hcL.eq, ← mul_assoc (expS (regRest σ p) s), expS_mul_neg, one_mul]

end Plat

end Kontsevich
