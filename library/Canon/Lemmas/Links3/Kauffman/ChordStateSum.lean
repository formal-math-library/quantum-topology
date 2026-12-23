import Canon.Published2.KauffmanBracket.StackedChords
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Order.Circular.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# A state sum for stacked chords

Let the ends of the chords be points of a circle that is cut open, numbered `0, …, n - 1` along the
line. The *states* of the chord from `a` to `b`, for `a < b`, are the gaps between consecutive
points from `a` to `b`; the gap `j` lies between the points `j` and `j + 1`. The state sum of a list
of chords runs over the choices of a state for each of them, weighted with a power of `A`. The
exponent is a sum over the pairs of an upper and a lower chord. It is found by giving the charge `1`
to the ends of a chord and the charge `-2` to its state: for two charged places on the line, the
product of the charges counts if the upper chord has the left one, and half of it if they are equal.

At `A = 1` this is the description of the hyperbolic length of a chord by the horocycle at the place
where the circle is cut.

## Main results

* `Published2.KauffmanBracket.stateSum_exchange`: chords that do not cross may be exchanged.
* `Published2.KauffmanBracket.stateSum_resolve`: the skein relation of a crossing.
* `Published2.KauffmanBracket.isChordBracket_universalBracket`: the state sum is a bracket.
-/

namespace Published2.KauffmanBracket

open NoncrossingChords

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}

/-! ### Charges and exponents -/

/-- The exponent for a place of an upper chord and a place of a lower one. The points have the
charge `1` and the gaps the charge `-2`. -/
def placeExponent : ℕ ⊕ ℕ → ℕ ⊕ ℕ → ℤ
  | .inl p, .inl q => if p < q then 1 else 0
  | .inl p, .inr j => if p ≤ j then -2 else 0
  | .inr i, .inl q => if i < q then -2 else 0
  | .inr i, .inr j => if i < j then 4 else if i = j then 2 else 0

/-- The exponent for the places of upper chords and those of lower ones. -/
def chargeExponent (x y : Multiset (ℕ ⊕ ℕ)) : ℤ :=
  (x.map fun s => (y.map (placeExponent s)).sum).sum

theorem chargeExponent_add_left (x x' y : Multiset (ℕ ⊕ ℕ)) :
    chargeExponent (x + x') y = chargeExponent x y + chargeExponent x' y := by
  simp [chargeExponent]

theorem chargeExponent_add_right (x y y' : Multiset (ℕ ⊕ ℕ)) :
    chargeExponent x (y + y') = chargeExponent x y + chargeExponent x y' := by
  simp [chargeExponent, Multiset.sum_map_add]

/-- The exponent for the state `i` of an upper chord with the ends `p` and `q` and the state `j` of
a lower chord with the ends `r` and `s`. -/
def stateExponent (p q i r s j : ℕ) : ℤ :=
  chargeExponent ({.inl p, .inl q} + {.inr i}) ({.inl r, .inl s} + {.inr j})

theorem stateExponent_eq (p q i r s j : ℕ) :
    stateExponent p q i r s j = placeExponent (.inl p) (.inl r) + placeExponent (.inl p) (.inl s) +
      placeExponent (.inl p) (.inr j) + (placeExponent (.inl q) (.inl r) +
        placeExponent (.inl q) (.inl s) + placeExponent (.inl q) (.inr j)) +
      (placeExponent (.inr i) (.inl r) + placeExponent (.inr i) (.inl s) +
        placeExponent (.inr i) (.inr j)) := by
  simp [stateExponent, chargeExponent, Multiset.insert_eq_cons]
  ring

/-- The exponent for two gaps that both chords have as states. -/
def gapExponent (i j : ℕ) : ℤ :=
  if i < j then 2 else if i = j then 0 else -2

section Sum

variable {a b c d : ℕ}

/-- For chords side by side the exponent is zero. -/
theorem stateExponent_side {i j : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hi : a ≤ i ∧ i < b) (hj : c ≤ j ∧ j < d) :
    stateExponent a b i c d j = 0 ∧ stateExponent c d j a b i = 0 := by
  rw [stateExponent_eq, stateExponent_eq]
  simp (disch := omega) only [placeExponent, if_pos, if_neg]
  decide

/-- For nested chords the exponent comes from the gaps inside the inner chord. -/
theorem stateExponent_nest {i j : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hi : a ≤ i ∧ i < d) (hj : b ≤ j ∧ j < c) :
    stateExponent a d i b c j = (if b ≤ i ∧ i < c then gapExponent i j else 0) ∧
      stateExponent b c j a d i = if b ≤ i ∧ i < c then gapExponent j i else 0 := by
  rw [stateExponent_eq, stateExponent_eq]
  rcases lt_or_ge i b with h | h
  · simp (disch := omega) only [placeExponent, if_pos, if_neg]
    decide
  · rcases lt_or_ge i c with h' | h'
    · rcases lt_trichotomy i j with h'' | h'' | h'' <;>
      · simp (disch := omega) only [placeExponent, gapExponent, if_pos, if_neg]
        decide
    · simp (disch := omega) only [placeExponent, if_pos, if_neg]
      decide

/-- The exponents for chords that cross. -/
theorem stateExponent_cross {i j : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hi : a ≤ i ∧ i < c) (hj : b ≤ j ∧ j < d) :
    stateExponent a c i b d j = (if i < b ∧ c ≤ j then -1 else
      1 + if b ≤ i ∧ j < c then gapExponent i j else 0) ∧
      stateExponent b d j a c i = if i < b ∧ c ≤ j then 1 else
        -1 + if b ≤ i ∧ j < c then gapExponent j i else 0 := by
  rw [stateExponent_eq, stateExponent_eq]
  rcases lt_or_ge i b with h | h <;> rcases lt_or_ge j c with h' | h'
  · simp (disch := omega) only [placeExponent, if_pos, if_neg]
    decide
  · simp (disch := omega) only [placeExponent, if_pos, if_neg]
    decide
  · rcases lt_trichotomy i j with h'' | h'' | h'' <;>
    · simp (disch := omega) only [placeExponent, gapExponent, if_pos, if_neg]
      decide
  · simp (disch := omega) only [placeExponent, if_pos, if_neg]
    decide

/-! ### Sums over the states of two chords -/

/-- The sum of `H` over the gaps from `a` to `b` and those from `c` to `d`. -/
def sideSum (H : ℕ → ℕ → V) (a b c d : ℕ) : V :=
  ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.Ico c d, H i j

variable (A : Rˣ) {H : ℕ → ℕ → V} (hH : ∀ i j, H i j = H j i)

include hH in
theorem sideSum_comm : sideSum H a b c d = sideSum H c d a b :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hH j i)

theorem sideSum_split_left (hab : a ≤ b) (hbc : b ≤ c) (p q : ℕ) :
    sideSum H a c p q = sideSum H a b p q + sideSum H b c p q :=
  (Finset.sum_Ico_consecutive _ hab hbc).symm

theorem sideSum_split_right (hab : a ≤ b) (hbc : b ≤ c) (p q : ℕ) :
    sideSum H p q a c = sideSum H p q a b + sideSum H p q b c := by
  simp only [sideSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => (Finset.sum_Ico_consecutive _ hab hbc).symm

theorem sideSum_congr {H' : ℕ → ℕ → V}
    (h : ∀ i j, a ≤ i → i < b → c ≤ j → j < d → H i j = H' i j) :
    sideSum H a b c d = sideSum H' a b c d := by
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hi hj
  exact h i j hi.1 hi.2 hj.1 hj.2

theorem sideSum_smul (r : Rˣ) : sideSum (fun i j => r • H i j) a b c d = r • sideSum H a b c d := by
  simp only [sideSum, Finset.smul_sum]

/-- The weighted sum of `H` over the states of an upper chord with the ends `p` and `q` and a lower
one with the ends `r` and `s`. -/
def pairSum (H : ℕ → ℕ → V) (p q r s : ℕ) : V :=
  sideSum (fun i j => A ^ stateExponent p q i r s j • H i j) p q r s

/-- The value of `pairSum` for a chord from `a` to `d` and one from `b` to `c`. -/
def nestSum (H : ℕ → ℕ → V) (a b c d : ℕ) : V :=
  sideSum H a b b c + sideSum (fun i j => A ^ gapExponent i j • H i j) b c b c + sideSum H b c c d

include hH

theorem pairSum_side (hab : a < b) (hbc : b < c) (hcd : c < d) :
    pairSum A H a b c d = sideSum H a b c d ∧ pairSum A H c d a b = sideSum H a b c d := by
  constructor
  · exact sideSum_congr fun i j h1 h2 h3 h4 => by
      rw [(stateExponent_side hab hbc hcd ⟨h1, h2⟩ ⟨h3, h4⟩).1, zpow_zero, one_smul]
  · rw [sideSum_comm hH]
    exact sideSum_congr fun i j h1 h2 h3 h4 => by
      rw [(stateExponent_side hab hbc hcd ⟨h3, h4⟩ ⟨h1, h2⟩).2, zpow_zero, one_smul]

theorem pairSum_nest (hab : a < b) (hbc : b < c) (hcd : c < d) :
    pairSum A H a d b c = nestSum A H a b c d ∧ pairSum A H b c a d = nestSum A H a b c d := by
  constructor
  · rw [pairSum, sideSum_split_left hab.le (hbc.trans hcd).le, sideSum_split_left hbc.le hcd.le,
      nestSum, ← add_assoc, sideSum_comm hH (a := b) (c := c)]
    congr 1
    · congr 1
      · exact sideSum_congr fun i j h1 h2 h3 h4 => by
          rw [(stateExponent_nest hab hbc hcd ⟨h1, by omega⟩ ⟨h3, h4⟩).1, if_neg (by omega),
            zpow_zero, one_smul]
      · exact sideSum_congr fun i j h1 h2 h3 h4 => by
          rw [(stateExponent_nest hab hbc hcd ⟨by omega, by omega⟩ ⟨h3, h4⟩).1, if_pos ⟨h1, h2⟩]
    · exact sideSum_congr fun i j h1 h2 h3 h4 => by
        rw [(stateExponent_nest hab hbc hcd ⟨by omega, h2⟩ ⟨h3, h4⟩).1, if_neg (by omega),
          zpow_zero, one_smul]
  · rw [pairSum, sideSum_split_right hab.le (hbc.trans hcd).le, sideSum_split_right hbc.le hcd.le,
      nestSum, ← add_assoc, sideSum_comm hH (a := a)]
    congr 1
    · congr 1
      · exact sideSum_congr fun i j h1 h2 h3 h4 => by
          rw [(stateExponent_nest hab hbc hcd ⟨h3, by omega⟩ ⟨h1, h2⟩).2, if_neg (by omega),
            zpow_zero, one_smul]
      · exact sideSum_congr fun i j h1 h2 h3 h4 => by
          rw [(stateExponent_nest hab hbc hcd ⟨by omega, by omega⟩ ⟨h1, h2⟩).2, if_pos ⟨h3, h4⟩]
    · exact sideSum_congr fun i j h1 h2 h3 h4 => by
        rw [(stateExponent_nest hab hbc hcd ⟨by omega, h4⟩ ⟨h1, h2⟩).2, if_neg (by omega),
          zpow_zero, one_smul]

theorem pairSum_cross (hab : a < b) (hbc : b < c) (hcd : c < d) :
    pairSum A H a c b d = A⁻¹ • sideSum H a b c d + A • nestSum A H a b c d ∧
      pairSum A H b d a c = A • sideSum H a b c d + A⁻¹ • nestSum A H a b c d := by
  constructor
  · rw [pairSum, sideSum_split_left hab.le hbc.le, sideSum_split_right hbc.le hcd.le a b,
      sideSum_split_right hbc.le hcd.le b c, nestSum, smul_add, smul_add, ← sideSum_smul,
      ← sideSum_smul, ← sideSum_smul, ← sideSum_smul]
    have h₁ : sideSum (fun i j => A ^ stateExponent a c i b d j • H i j) a b b c =
        sideSum (fun i j => A • H i j) a b b c := sideSum_congr fun i j h1 h2 h3 h4 => by
      rw [(stateExponent_cross hab hbc hcd ⟨h1, by omega⟩ ⟨h3, by omega⟩).1, if_neg (by omega),
        if_neg (by omega), add_zero, zpow_one]
    have h₂ : sideSum (fun i j => A ^ stateExponent a c i b d j • H i j) a b c d =
        sideSum (fun i j => A⁻¹ • H i j) a b c d := sideSum_congr fun i j h1 h2 h3 h4 => by
      rw [(stateExponent_cross hab hbc hcd ⟨h1, by omega⟩ ⟨by omega, h4⟩).1, if_pos (by omega),
        zpow_neg_one]
    have h₃ : sideSum (fun i j => A ^ stateExponent a c i b d j • H i j) b c b c =
        sideSum (fun i j => A • A ^ gapExponent i j • H i j) b c b c :=
      sideSum_congr fun i j h1 h2 h3 h4 => by
        rw [(stateExponent_cross hab hbc hcd ⟨by omega, h2⟩ ⟨h3, by omega⟩).1, if_neg (by omega),
          if_pos (by omega), zpow_one_add, smul_smul]
    have h₄ : sideSum (fun i j => A ^ stateExponent a c i b d j • H i j) b c c d =
        sideSum (fun i j => A • H i j) b c c d := sideSum_congr fun i j h1 h2 h3 h4 => by
      rw [(stateExponent_cross hab hbc hcd ⟨by omega, h2⟩ ⟨by omega, h4⟩).1, if_neg (by omega),
        if_neg (by omega), add_zero, zpow_one]
    rw [h₁, h₂, h₃, h₄]
    abel
  · rw [pairSum, sideSum_split_left hbc.le hcd.le, sideSum_split_right hab.le hbc.le b c,
      sideSum_split_right hab.le hbc.le c d, nestSum, sideSum_comm hH (a := a) (c := c),
      sideSum_comm hH (a := a) (c := b), sideSum_comm hH (a := b) (c := c), smul_add, smul_add,
      ← sideSum_smul, ← sideSum_smul, ← sideSum_smul, ← sideSum_smul]
    have h₁ : sideSum (fun i j => A ^ stateExponent b d i a c j • H i j) b c a b =
        sideSum (fun i j => A⁻¹ • H i j) b c a b := sideSum_congr fun i j h1 h2 h3 h4 => by
      rw [(stateExponent_cross hab hbc hcd ⟨h3, by omega⟩ ⟨h1, by omega⟩).2, if_neg (by omega),
        if_neg (by omega), add_zero, zpow_neg_one]
    have h₂ : sideSum (fun i j => A ^ stateExponent b d i a c j • H i j) c d a b =
        sideSum (fun i j => A • H i j) c d a b := sideSum_congr fun i j h1 h2 h3 h4 => by
      rw [(stateExponent_cross hab hbc hcd ⟨h3, by omega⟩ ⟨by omega, h2⟩).2, if_pos (by omega),
        zpow_one]
    have h₃ : sideSum (fun i j => A ^ stateExponent b d i a c j • H i j) b c b c =
        sideSum (fun i j => A⁻¹ • A ^ gapExponent i j • H i j) b c b c :=
      sideSum_congr fun i j h1 h2 h3 h4 => by
        rw [(stateExponent_cross hab hbc hcd ⟨by omega, h4⟩ ⟨h1, by omega⟩).2, if_neg (by omega),
          if_pos (by omega), zpow_add, zpow_neg_one, smul_smul]
    have h₄ : sideSum (fun i j => A ^ stateExponent b d i a c j • H i j) c d b c =
        sideSum (fun i j => A⁻¹ • H i j) c d b c := sideSum_congr fun i j h1 h2 h3 h4 => by
      rw [(stateExponent_cross hab hbc hcd ⟨by omega, h4⟩ ⟨by omega, h2⟩).2, if_neg (by omega),
        if_neg (by omega), add_zero, zpow_neg_one]
    rw [h₁, h₂, h₃, h₄]
    abel

end Sum

/-! ### The state sum of a list of chords -/

/-- The places of the ends of a chord. -/
def endPlaces (c : Sym2 (Fin n)) : Multiset (ℕ ⊕ ℕ) :=
  {.inl (c.inf : ℕ), .inl (c.sup : ℕ)}

/-- The state sum of a list of chords, the highest first, below chords with the places `x`. The
summand of a choice of states is a power of `A` at the multiset of all places. -/
noncomputable def stateSum (A : Rˣ) :
    List (Sym2 (Fin n)) → Multiset (ℕ ⊕ ℕ) → (Multiset (ℕ ⊕ ℕ) →₀ R)
  | [], x => .single x 1
  | c :: l, x => ∑ j ∈ Finset.Ico (c.inf : ℕ) c.sup,
      (A ^ chargeExponent x (endPlaces c + {.inr j})) • stateSum A l (x + (endPlaces c + {.inr j}))

/-- The part of the state sum of two chords with the ends `e` above `l` that depends only on the sum
of their states. -/
noncomputable def stateTail (A : Rˣ) (l : List (Sym2 (Fin n))) (x e : Multiset (ℕ ⊕ ℕ)) (i j : ℕ) :
    Multiset (ℕ ⊕ ℕ) →₀ R :=
  (A ^ chargeExponent x (e + {.inr i} + {.inr j})) • stateSum A l (x + (e + {.inr i} + {.inr j}))

variable (A : Rˣ) (l : List (Sym2 (Fin n))) (x : Multiset (ℕ ⊕ ℕ))

theorem stateTail_comm (e : Multiset (ℕ ⊕ ℕ)) (i j : ℕ) :
    stateTail A l x e i j = stateTail A l x e j i := by
  rw [stateTail, add_right_comm e, stateTail]

theorem stateSum_cons_cons (c d : Sym2 (Fin n)) :
    stateSum A (c :: d :: l) x =
      ∑ i ∈ Finset.Ico (c.inf : ℕ) c.sup, ∑ j ∈ Finset.Ico (d.inf : ℕ) d.sup,
        (A ^ chargeExponent (endPlaces c + {.inr i}) (endPlaces d + {.inr j})) •
          stateTail A l x (endPlaces c + endPlaces d) i j := by
  rw [stateSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stateSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : endPlaces c + endPlaces d + {.inr i} + {.inr j} =
      (endPlaces c + {.inr i}) + (endPlaces d + {.inr j}) := by abel
  rw [stateTail, h, smul_smul, smul_smul, ← zpow_add, ← zpow_add]
  generalize endPlaces c + {.inr i} = u
  generalize endPlaces d + {.inr j} = v
  rw [chargeExponent_add_left, chargeExponent_add_right x, add_assoc x]
  congr 2
  ring

section Relations

variable {a b c d : Fin n}

/-- The places of four ends. -/
def fourPlaces (a b c d : Fin n) : Multiset (ℕ ⊕ ℕ) :=
  {.inl (a : ℕ)} + {.inl (b : ℕ)} + {.inl (c : ℕ)} + {.inl (d : ℕ)}

theorem endPlaces_mk (hab : a < b) : endPlaces s(a, b) = {.inl (a : ℕ), .inl (b : ℕ)} := by
  rw [endPlaces, Sym2.inf_mk, Sym2.sup_mk, inf_eq_left.2 hab.le, sup_eq_right.2 hab.le]

theorem stateSum_eq_pairSum (hab : a < b) (hcd : c < d) (e : Multiset (ℕ ⊕ ℕ))
    (he : e = fourPlaces a b c d) :
    stateSum A (s(a, b) :: s(c, d) :: l) x = pairSum A (stateTail A l x e) a b c d := by
  rw [stateSum_cons_cons, endPlaces_mk hab, endPlaces_mk hcd, Sym2.inf_mk, Sym2.sup_mk, Sym2.inf_mk,
    Sym2.sup_mk, inf_eq_left.2 hab.le, sup_eq_right.2 hab.le, inf_eq_left.2 hcd.le,
    sup_eq_right.2 hcd.le, he]
  rfl

/-- Chords side by side may exchange their heights. -/
theorem stateSum_side (hab : a < b) (hbc : b < c) (hcd : c < d) :
    stateSum A (s(a, b) :: s(c, d) :: l) x = stateSum A (s(c, d) :: s(a, b) :: l) x := by
  obtain ⟨h, h'⟩ := pairSum_side A (stateTail_comm A l x (fourPlaces a b c d)) hab hbc hcd
  rw [stateSum_eq_pairSum A l x hab hcd _ rfl, h,
    stateSum_eq_pairSum A l x hcd hab (fourPlaces a b c d) (by unfold fourPlaces; abel), h']

/-- Nested chords may exchange their heights. -/
theorem stateSum_nest (hab : a < b) (hbc : b < c) (hcd : c < d) :
    stateSum A (s(a, d) :: s(b, c) :: l) x = stateSum A (s(b, c) :: s(a, d) :: l) x := by
  obtain ⟨h, h'⟩ := pairSum_nest A (stateTail_comm A l x (fourPlaces a b c d)) hab hbc hcd
  have had := hab.trans (hbc.trans hcd)
  rw [stateSum_eq_pairSum A l x had hbc (fourPlaces a b c d) (by unfold fourPlaces; abel), h,
    stateSum_eq_pairSum A l x hbc had (fourPlaces a b c d) (by unfold fourPlaces; abel), h']

/-- The two skein relations of a crossing of chords with the ends `a < b < c < d`. -/
theorem stateSum_cross (hab : a < b) (hbc : b < c) (hcd : c < d) :
    stateSum A (s(a, c) :: s(b, d) :: l) x = A • stateSum A (s(b, c) :: s(a, d) :: l) x +
        A⁻¹ • stateSum A (s(a, b) :: s(c, d) :: l) x ∧
      stateSum A (s(b, d) :: s(a, c) :: l) x = A • stateSum A (s(a, b) :: s(c, d) :: l) x +
        A⁻¹ • stateSum A (s(b, c) :: s(a, d) :: l) x := by
  have hc := stateTail_comm A l x (fourPlaces a b c d)
  obtain ⟨h, h'⟩ := pairSum_cross A hc hab hbc hcd
  have had := hab.trans (hbc.trans hcd)
  rw [stateSum_eq_pairSum A l x (hab.trans hbc) (hbc.trans hcd) (fourPlaces a b c d)
      (by unfold fourPlaces; abel), h,
    stateSum_eq_pairSum A l x (hbc.trans hcd) (hab.trans hbc) (fourPlaces a b c d)
      (by unfold fourPlaces; abel), h',
    stateSum_eq_pairSum A l x hbc had (fourPlaces a b c d) (by unfold fourPlaces; abel),
    (pairSum_nest A hc hab hbc hcd).2, stateSum_eq_pairSum A l x hab hcd _ rfl,
    (pairSum_side A hc hab hbc hcd).1]
  exact ⟨add_comm _ _, rfl⟩

/-- The skein relation for the ends of a crossing in cyclic order. -/
theorem stateSum_resolve (h : sbtw a b c) (h' : sbtw c d a) :
    stateSum A (s(a, c) :: s(b, d) :: l) x = A • stateSum A (s(b, c) :: s(d, a) :: l) x +
      A⁻¹ • stateSum A (s(a, b) :: s(c, d) :: l) x := by
  rw [Fin.sbtw_iff] at h h'
  have h4 : a < b ∧ b < c ∧ c < d ∨ b < c ∧ c < d ∧ d < a ∨ c < d ∧ d < a ∧ a < b ∨
      d < a ∧ a < b ∧ b < c := by omega
  rcases h4 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [(stateSum_cross A l x h1 h2 h3).1, Sym2.eq_swap (a := d)]
  · rw [Sym2.eq_swap (a := a) (b := c), (stateSum_cross A l x h1 h2 h3).2,
      Sym2.eq_swap (a := a) (b := b), stateSum_nest A l x h1 h2 h3]
  · rw [Sym2.eq_swap (a := a) (b := c), Sym2.eq_swap (a := b) (b := d),
      (stateSum_cross A l x h1 h2 h3).1, ← stateSum_nest A l x h1 h2 h3,
      stateSum_side A l x h1 h2 h3, Sym2.eq_swap (a := b) (b := c)]
  · rw [Sym2.eq_swap (a := b) (b := d), (stateSum_cross A l x h1 h2 h3).2,
      stateSum_side A l x h1 h2 h3, Sym2.eq_swap (a := c) (b := d)]

end Relations

/-! ### The universal bracket -/

/-- The ends of the chords of a list. -/
def endList (l : List (Sym2 (Fin n))) : List (Fin n) :=
  l.flatMap fun c => [c.inf, c.sup]

/-- A list of chords is a **diagram** if no point is an end twice. -/
def IsDiagram (l : List (Sym2 (Fin n))) : Prop :=
  (endList l).Nodup

theorem isDiagram_congr {l l' : List (Sym2 (Fin n))} (h : (endList l).Perm (endList l')) :
    IsDiagram l ↔ IsDiagram l' :=
  h.nodup_iff

theorem endList_append (l l' : List (Sym2 (Fin n))) : endList (l ++ l') = endList l ++ endList l' :=
  List.flatMap_append

theorem endList_mk_perm (a b : Fin n) (l : List (Sym2 (Fin n))) :
    (endList (s(a, b) :: l)).Perm (a :: b :: endList l) := by
  change List.Perm (s(a, b).inf :: s(a, b).sup :: endList l) _
  rw [Sym2.inf_mk, Sym2.sup_mk]
  rcases le_total a b with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
  · rw [inf_eq_right.2 h, sup_eq_left.2 h]
    exact List.Perm.swap _ _ _

theorem endList_pair_perm (l l' : List (Sym2 (Fin n))) (a b c d : Fin n) :
    (endList (l ++ s(a, b) :: s(c, d) :: l')).Perm
      (endList l ++ a :: b :: c :: d :: endList l') := by
  rw [endList_append]
  exact ((endList_mk_perm a b _).trans (((endList_mk_perm c d l').cons b).cons a)).append_left _

/-- A chord with two ends joins the lower one to the upper one. -/
theorem exists_lt_of_inf_ne_sup {c : Sym2 (Fin n)} (h : c.inf ≠ c.sup) :
    ∃ a b, a < b ∧ c = s(a, b) :=
  ⟨c.inf, c.sup, lt_of_le_of_ne c.inf_le_sup h, (Sym2.sortEquiv.left_inv c).symm⟩

/-- Two chords with four distinct ends that do not cross lie side by side or are nested. -/
theorem side_or_nest {a b p q : Fin n} (hab : a < b) (hpq : p < q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) (h : IsNoncrossing ![s(a, b), s(p, q)]) :
    b < p ∨ q < a ∨ a < p ∧ q < b ∨ p < a ∧ b < q := by
  have h1 := h 0 1 a b p q rfl rfl
  have h2 := h 0 1 a b q p rfl Sym2.eq_swap
  rw [Fin.sbtw_iff, Fin.sbtw_iff] at h1 h2
  omega

/-- Chords of a diagram that do not cross may exchange their heights. -/
theorem stateSum_exchange {c d : Sym2 (Fin n)} (h : IsNoncrossing ![c, d])
    (hcd : IsDiagram [c, d]) : stateSum A (c :: d :: l) x = stateSum A (d :: c :: l) x := by
  have hn : [c.inf, c.sup, d.inf, d.sup].Nodup := hcd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨a, b, hab, rfl⟩ := exists_lt_of_inf_ne_sup hn.1.1
  obtain ⟨p, q, hpq, rfl⟩ := exists_lt_of_inf_ne_sup hn.2.2.1
  simp only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_left.2 hab.le, sup_eq_right.2 hab.le,
    inf_eq_left.2 hpq.le, sup_eq_right.2 hpq.le] at hn
  obtain ⟨⟨-, hap, haq⟩, ⟨hbp, hbq⟩, -⟩ := hn
  obtain h1 | h1 | h1 | h1 := side_or_nest hab hpq hap haq hbp hbq h
  · exact stateSum_side A l x hab h1 hpq
  · exact (stateSum_side A l x hpq h1 hab).symm
  · exact stateSum_nest A l x h1.1 hpq h1.2
  · exact (stateSum_nest A l x h1.1 hab h1.2).symm

/-- An equation of state sums holds below further chords. -/
theorem stateSum_append_congr {L L' : List (Sym2 (Fin n))}
    (h : ∀ x, stateSum A L x = stateSum A L' x) :
    stateSum A (l ++ L) x = stateSum A (l ++ L') x := by
  induction l generalizing x with
  | nil => exact h x
  | cons c l ih => simp only [List.cons_append, stateSum, ih]

/-- A skein relation of state sums holds below further chords. -/
theorem stateSum_append_add {L L' L'' : List (Sym2 (Fin n))}
    (h : ∀ x, stateSum A L x = A • stateSum A L' x + A⁻¹ • stateSum A L'' x) :
    stateSum A (l ++ L) x = A • stateSum A (l ++ L') x + A⁻¹ • stateSum A (l ++ L'') x := by
  induction l generalizing x with
  | nil => exact h x
  | cons c l ih =>
    simp only [List.cons_append, stateSum, ih, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
    simp only [smul_comm A, smul_comm A⁻¹]

open Classical in
/-- The state sum of a diagram, and zero for a list that is no diagram. -/
noncomputable def universalBracket (l : List (Sym2 (Fin n))) : Multiset (ℕ ⊕ ℕ) →₀ R :=
  if IsDiagram l then stateSum A l 0 else 0

/-- **The state sum is a bracket.** -/
theorem isChordBracket_universalBracket :
    IsChordBracket A (universalBracket A : List (Sym2 (Fin n)) → Multiset (ℕ ⊕ ℕ) →₀ R) := by
  refine ⟨fun l l' c d h => ?_, fun l l' a b c d h h' => ?_⟩
  · have hp : (endList (l ++ c :: d :: l')).Perm (endList (l ++ d :: c :: l')) :=
      List.Perm.flatMap_right _ ((List.Perm.swap d c l').append_left l)
    by_cases hl : IsDiagram (l ++ c :: d :: l')
    · rw [universalBracket, universalBracket, if_pos hl, if_pos ((isDiagram_congr hp).1 hl)]
      refine stateSum_append_congr A l 0 fun x => stateSum_exchange A l' x h ?_
      rw [IsDiagram, endList_append] at hl
      exact (List.nodup_append.1 hl).2.1.sublist (by simp [endList])
    · rw [universalBracket, universalBracket, if_neg hl,
        if_neg fun h => hl ((isDiagram_congr hp).2 h)]
  · have h1 : IsDiagram (l ++ s(b, c) :: s(d, a) :: l') ↔
        IsDiagram (l ++ s(a, c) :: s(b, d) :: l') :=
      isDiagram_congr ((endList_pair_perm ..).trans (.trans (List.perm_iff_count.2 fun u => by
        simp only [List.count_append, List.count_cons]; omega) (endList_pair_perm ..).symm))
    have h2 : IsDiagram (l ++ s(a, b) :: s(c, d) :: l') ↔
        IsDiagram (l ++ s(a, c) :: s(b, d) :: l') :=
      isDiagram_congr ((endList_pair_perm ..).trans (.trans (List.perm_iff_count.2 fun u => by
        simp only [List.count_append, List.count_cons]; omega) (endList_pair_perm ..).symm))
    by_cases hl : IsDiagram (l ++ s(a, c) :: s(b, d) :: l')
    · rw [universalBracket, universalBracket, universalBracket, if_pos hl, if_pos (h1.2 hl),
        if_pos (h2.2 hl), stateSum_append_add A l 0 fun x => stateSum_resolve A l' x h h']
    · rw [universalBracket, universalBracket, universalBracket, if_neg hl, if_neg (mt h1.1 hl),
        if_neg (mt h2.1 hl), smul_zero, smul_zero, add_zero]

end Published2.KauffmanBracket
