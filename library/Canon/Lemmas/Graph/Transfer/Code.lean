import Canon.Lemmas.Graph.Transfer.Locality
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The code of a row of teeth and bits

A row of `k` bits is a row of `2 k + 1` sites `t b t b … t`: the teeth at the even sites and the
bit `i` at the site `2 i + 1`. A state of the code is a partition of the sites with one block,
which holds all teeth and the bits that are *in* (`Graph.Transfer.codeState`); a bit that is
*out* is a site alone. A bit carries the two vectors `f₀ = in` and `f₁ = out - in`, and the code
vector of a word of bits is the product of the vectors of its bits
(`Graph.Transfer.codeVec`). An operator on the combinations of partitions acts on the code as a
matrix when it sends every code vector to the combination of code vectors that the column of
the matrix gives (`Graph.Transfer.ActsOnCode`).

A cell of `k` bits at the bit `b` of a row of `B` bits is the row `t b … t` of the sites
`2 b, …, 2 b + 2 k`. The main result, `Graph.Transfer.ActsOnCode.map_cellSite`, is that a word
of letters of the cell that never detaches the first tooth of the cell and acts on the code of
the cell as a matrix acts on the code of the row as that matrix placed on the bits of the cell
(`Graph.Transfer.placeCell`). It follows from the locality of words
(`Graph.Transfer.wordOp_placeOp`), because a code vector of the row is a combination of placed
code vectors of the cell (`Graph.Transfer.codeVec_eq_sum_placeOp`).
-/

namespace Graph.Transfer

open Finsupp

variable {K : Type*} [CommRing K] {ι : Type*} {k B b : ℕ}

/-! ### Code states and code vectors -/

/-- The block of the code state of a word `t` of `k` bits: the teeth (the even sites) and the
sites `2 i + 1` of the bits `i` that are in (`t i = false`). -/
def codeSet (k : ℕ) (t : Fin k → Bool) : Set (Fin (2 * k + 1)) :=
  {s | ∀ i : Fin k, (s : ℕ) = 2 * i + 1 → t i = false}

/-- The code state of a word `t` of `k` bits: the partition of the row of `k` bits whose one
block holds the teeth and the bits that are in (`t i = false`), a bit that is out being
alone. -/
def codeState (k : ℕ) (t : Fin k → Bool) : Setoid (Fin (2 * k + 1)) :=
  blockSetoid (codeSet k t)

/-- The coefficient of the state `x` of a bit (`false` is in, `true` is out) in the vector `y`
of the bit: the vector `false` is the state in, the vector `true` is out minus in. -/
def fBasis (K : Type*) [CommRing K] (x y : Bool) : K :=
  if y then (if x then 1 else -1) else (if x then 0 else 1)

/-- The code vector of a word `s` of `k` bits: the product over the bits of the vector in (for
`false`) or out minus in (for `true`), as a combination of code states. -/
noncomputable def codeVec (k : ℕ) (s : Fin k → Bool) : Setoid (Fin (2 * k + 1)) →₀ K :=
  ∑ t : Fin k → Bool, (∏ i, fBasis K (t i) (s i)) • single (codeState k t) 1

/-- An operator on the combinations of partitions of a row of `B` bits acts on the code as the
matrix `M`: it sends the code vector of `s` to the combination of the code vectors with the
coefficients of the column `s` of `M`. -/
def ActsOnCode {B : ℕ}
    (T : (Setoid (Fin (2 * B + 1)) →₀ K) →ₗ[K] (Setoid (Fin (2 * B + 1)) →₀ K))
    (M : Matrix (Fin B → Bool) (Fin B → Bool) K) : Prop :=
  ∀ s, T (codeVec B s) = ∑ s', M s' s • codeVec B s'

/-- The code vector of the word whose bits are all in is the partition with one block. -/
theorem codeVec_false (B : ℕ) : codeVec (K := K) B (fun _ => false) = single ⊤ 1 := by
  unfold codeVec
  rw [Finset.sum_eq_single (fun _ => false)]
  · have h1 : ∏ i : Fin B, fBasis K false false = 1 :=
      Finset.prod_eq_one fun i _ => by simp [fBasis]
    have h2 : codeState B (fun _ => false) = ⊤ := by
      ext x y
      exact ⟨fun _ => trivial, fun _ => Or.inr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
    rw [h1, h2, one_smul]
  · intro t _ ht
    obtain ⟨i, hi⟩ : ∃ i, t i = true := by
      by_contra hcon
      exact ht (funext fun i => by simpa using fun h => hcon ⟨i, h⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [fBasis, hi]), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### A cell of the row -/

/-- The site of the row of `B` bits that carries the site `l` of the cell of `k` bits at the
bit `b`. -/
def cellSite (hb : b + k ≤ B) (l : Fin (2 * k + 1)) : Fin (2 * B + 1) :=
  ⟨2 * b + l, by omega⟩

/-- Different sites of a cell are different sites of the row. -/
theorem cellSite_injective (hb : b + k ≤ B) : Function.Injective (cellSite hb) := fun l l' h => by
  have := congrArg Fin.val h
  simp only [cellSite] at this
  exact Fin.ext (by omega)

/-- The bits of the cell of `k` bits at the bit `b` in a word of `B` bits. -/
def cellBits (hb : b + k ≤ B) (s : Fin B → Bool) : Fin k → Bool :=
  fun l => s ⟨b + l, by omega⟩

/-- The word of bits `s` with the bits of the cell of `k` bits at the bit `b` replaced by
`x`. -/
def glueBits (b : ℕ) (x : Fin k → Bool) (s : Fin B → Bool) : Fin B → Bool :=
  fun i => if h : b ≤ (i : ℕ) ∧ (i : ℕ) < b + k then x ⟨i - b, by omega⟩ else s i

/-- Replacing the bits of a cell changes no bit outside the cell. -/
theorem glueBits_of_not (x : Fin k → Bool) (s : Fin B → Bool) {i : Fin B}
    (h : ¬(b ≤ (i : ℕ) ∧ (i : ℕ) < b + k)) : glueBits b x s i = s i :=
  dif_neg h

/-- The bit `l` of the cell after the bits of the cell are replaced by `x`. -/
theorem glueBits_add (hb : b + k ≤ B) (x : Fin k → Bool) (s : Fin B → Bool) (l : Fin k) :
    glueBits b x s ⟨b + l, by omega⟩ = x l := by
  unfold glueBits
  rw [dif_pos ⟨by simp, by simp⟩]
  congr 1
  exact Fin.ext (by simp)

/-- The bits of the cell after they are replaced by `x` are `x`. -/
theorem cellBits_glueBits (hb : b + k ≤ B) (x : Fin k → Bool) (s : Fin B → Bool) :
    cellBits hb (glueBits b x s) = x :=
  funext fun l => glueBits_add hb x s l

/-- Replacing the bits of the cell by themselves changes nothing. -/
theorem glueBits_cellBits (hb : b + k ≤ B) (s : Fin B → Bool) :
    glueBits b (cellBits hb s) s = s := by
  funext i
  unfold glueBits
  split_ifs with h
  · unfold cellBits
    congr 1
    exact Fin.ext (by simp; omega)
  · rfl

/-- Replacing the bits of the cell twice is replacing them once. -/
theorem glueBits_glueBits (x x' : Fin k → Bool) (s : Fin B → Bool) :
    glueBits b x (glueBits b x' s) = glueBits b x s := by
  funext i
  unfold glueBits
  split_ifs with h <;> rfl

/-- A matrix on the words of the cell of `k` bits at the bit `b`, placed on the words of `B`
bits: it acts on the bits of the cell and leaves the other bits as they are. -/
def placeCell (hb : b + k ≤ B) (m : Matrix (Fin k → Bool) (Fin k → Bool) K) :
    Matrix (Fin B → Bool) (Fin B → Bool) K :=
  fun s' s => if s' = glueBits b (cellBits hb s') s then m (cellBits hb s') (cellBits hb s) else 0

/-- The sum of the entries of a column of a placed matrix against a family of vectors runs over
the words of the cell. -/
theorem sum_placeCell_smul {M : Type*} [AddCommMonoid M] [Module K M] (hb : b + k ≤ B)
    (m : Matrix (Fin k → Bool) (Fin k → Bool) K) (s : Fin B → Bool)
    (F : (Fin B → Bool) → M) :
    ∑ s', placeCell hb m s' s • F s' =
      ∑ x : Fin k → Bool, m x (cellBits hb s) • F (glueBits b x s) := by
  have h1 : ∀ s' : Fin B → Bool, placeCell hb m s' s • F s' =
      if s' = glueBits b (cellBits hb s') s then m (cellBits hb s') (cellBits hb s) • F s'
      else 0 := by
    intro s'
    unfold placeCell
    split_ifs
    · rfl
    · rw [zero_smul]
  simp only [h1]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun x => glueBits b x s) (fun s' => cellBits hb s') ?_ ?_ ?_ ?_ ?_
  · intro x _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [cellBits_glueBits]
  · intro s' _
    exact Finset.mem_univ _
  · intro x _
    exact cellBits_glueBits hb x s
  · intro s' hs'
    rw [Finset.mem_filter] at hs'
    exact hs'.2.symm
  · intro x _
    rw [cellBits_glueBits]

/-! ### The code states of the row seen from a cell -/

/-- The sites of the cell in the block of a code state of the row are the block of the code
state of the bits of the cell. -/
theorem preimage_codeSet_glueBits (hb : b + k ≤ B) (x : Fin k → Bool) (t : Fin B → Bool) :
    cellSite hb ⁻¹' codeSet B (glueBits b x t) = codeSet k x := by
  ext l
  simp only [Set.mem_preimage, codeSet, Set.mem_ofPred_eq, cellSite]
  constructor
  · intro h l' hl'
    have := h ⟨b + l', by omega⟩ (by simp only; omega)
    rwa [glueBits_add hb] at this
  · intro h i hi
    have hl := l.isLt
    have h1 : b ≤ (i : ℕ) ∧ (i : ℕ) < b + k := by omega
    unfold glueBits
    rw [dif_pos h1]
    exact h ⟨i - b, by omega⟩ (by simp only; omega)

/-- The sites outside the cell in the block of a code state of the row do not depend on the
bits of the cell. -/
theorem codeSet_glueBits_diff (hb : b + k ≤ B) (x : Fin k → Bool) (t : Fin B → Bool) :
    codeSet B (glueBits b x t) \ Set.range (cellSite hb) =
      codeSet B t \ Set.range (cellSite hb) := by
  have key : ∀ s : Fin (2 * B + 1), s ∉ Set.range (cellSite hb) → ∀ i : Fin B,
      (s : ℕ) = 2 * i + 1 → glueBits b x t i = t i := by
    intro s hs i hi
    refine glueBits_of_not x t fun h => hs ⟨⟨2 * (i - b) + 1, by omega⟩, ?_⟩
    exact Fin.ext (by simp only [cellSite]; omega)
  ext s
  simp only [Set.mem_sdiff, codeSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => by rw [← key s h2 i hi]; exact h1 i hi, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => by rw [key s h2 i hi]; exact h1 i hi, h2⟩

/-- The first tooth of a cell lies in the block of every code state of the row. -/
theorem cellSite_zero_mem (hb : b + k ≤ B) (t : Fin B → Bool) :
    cellSite hb 0 ∈ codeSet B t := by
  intro i hi
  simp only [cellSite, Fin.val_zero] at hi
  omega

/-- The partition that the sites outside the cell carry in the code state of `t`, the first
tooth of the cell standing for the block inside the cell. -/
def restSetoid (hb : b + k ≤ B) (t : Fin B → Bool) : Setoid (Fin (2 * B + 1)) :=
  blockSetoid (insert (cellSite hb 0) (codeSet B t \ Set.range (cellSite hb)))

/-- A code state of the row is the code state of the bits of the cell, placed among the other
sites. -/
theorem single_codeState_glueBits (hb : b + k ≤ B) (x : Fin k → Bool) (t : Fin B → Bool) :
    single (codeState B (glueBits b x t)) (1 : K) =
      placeOp (cellSite hb) (restSetoid hb t) (single (codeState k x) 1) := by
  rw [placeOp_single]
  congr 1
  have h := blockSetoid_eq_map_sup (cellSite_injective hb) (G := codeSet B (glueBits b x t))
    (g := 0) (cellSite_zero_mem hb _)
  rw [preimage_codeSet_glueBits, codeSet_glueBits_diff] at h
  exact h

/-! ### The code vectors of the row seen from a cell -/

/-- The bits of the cell of `k` bits at the bit `b` among the `B` bits. -/
def cellEmb (hb : b + k ≤ B) : Fin k ↪ Fin B where
  toFun l := ⟨b + l, by omega⟩
  inj' l l' h := by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)

/-- The bits of the cell are the bits `b, …, b + k - 1`. -/
theorem mem_map_cellEmb (hb : b + k ≤ B) (i : Fin B) :
    i ∈ Finset.univ.map (cellEmb hb) ↔ b ≤ (i : ℕ) ∧ (i : ℕ) < b + k := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, rfl⟩
    change b ≤ b + (l : ℕ) ∧ b + (l : ℕ) < b + k
    omega
  · intro h
    exact ⟨⟨i - b, by omega⟩, Fin.ext (by change b + (i - b) = i; omega)⟩

/-- The coefficient of the state `t` in the code vector of `s`, over the bits outside the
cell. -/
def outerCoef (K : Type*) [CommRing K] (hb : b + k ≤ B) (t s : Fin B → Bool) : K :=
  ∏ i ∈ (Finset.univ.map (cellEmb hb))ᶜ, fBasis K (t i) (s i)

/-- The coefficient of a state in a code vector is the product of the coefficients over the
bits of the cell and over the other bits. -/
theorem prod_fBasis_glueBits (hb : b + k ≤ B) (x : Fin k → Bool) (t s : Fin B → Bool) :
    ∏ i, fBasis K (glueBits b x t i) (s i) =
      (∏ l, fBasis K (x l) (cellBits hb s l)) * outerCoef K hb t s := by
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map (cellEmb hb)), Finset.prod_map]
  congr 1
  · refine Finset.prod_congr rfl fun l _ => ?_
    change fBasis K (glueBits b x t ⟨b + l, _⟩) _ = _
    rw [glueBits_add hb]
    rfl
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_compl, mem_map_cellEmb] at hi
    rw [glueBits_of_not x t hi]

/-- The coefficient over the bits outside the cell does not depend on the bits of the cell. -/
theorem outerCoef_glueBits (hb : b + k ≤ B) (x : Fin k → Bool) (t s : Fin B → Bool) :
    outerCoef K hb t (glueBits b x s) = outerCoef K hb t s := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_compl, mem_map_cellEmb] at hi
  rw [glueBits_of_not x s hi]

/-- A sum over the words of bits, split into the bits of the cell and the other bits: every
word is, in one way, a word whose bits of the cell are in with the bits of the cell
replaced. -/
theorem sum_eq_sum_glueBits {M : Type*} [AddCommMonoid M] (hb : b + k ≤ B)
    (F : (Fin B → Bool) → M) :
    ∑ t, F t = ∑ t ∈ Finset.univ.filter (fun t => cellBits hb t = fun _ => false),
      ∑ x : Fin k → Bool, F (glueBits b x t) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => glueBits b p.2 p.1)
    (fun t => (glueBits b (fun _ : Fin k => false) t, cellBits hb t)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_univ _
  · intro t _
    rw [Finset.mem_product, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, cellBits_glueBits hb (fun _ : Fin k => false) t⟩,
      Finset.mem_univ _⟩
  · rintro ⟨t, x⟩ hp
    rw [Finset.mem_product, Finset.mem_filter] at hp
    change (glueBits b (fun _ : Fin k => false) (glueBits b x t), cellBits hb (glueBits b x t)) =
      (t, x)
    rw [glueBits_glueBits, cellBits_glueBits, ← hp.1.2, glueBits_cellBits]
  · intro t _
    change glueBits b (cellBits hb t) (glueBits b (fun _ : Fin k => false) t) = t
    rw [glueBits_glueBits, glueBits_cellBits]
  · intro p _
    rfl

/-- **A code vector of the row is a combination of placed code vectors of the cell.** The sum
runs over the states of the bits outside the cell, and each term is the code vector of the bits
of the cell, placed among the other sites in that state. -/
theorem codeVec_eq_sum_placeOp (hb : b + k ≤ B) (s : Fin B → Bool) :
    codeVec (K := K) B s =
      ∑ t ∈ Finset.univ.filter (fun t => cellBits hb t = fun _ => false),
        outerCoef K hb t s •
          placeOp (cellSite hb) (restSetoid hb t) (codeVec k (cellBits hb s)) := by
  unfold codeVec
  rw [sum_eq_sum_glueBits hb]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prod_fBasis_glueBits hb, single_codeState_glueBits hb, map_smul, smul_smul,
    mul_comm (outerCoef K hb t s)]

/-! ### A word of a cell acts on the code of the row -/

/-- **A word of a cell acts on the code of the row.** A word in the letters of the cell of `k`
bits at the bit `b` that never detaches the first tooth of the cell and acts on the code of the
cell as the matrix `m` acts on the code of the row of `B` bits as `m` placed on the bits of the
cell. -/
theorem ActsOnCode.map_cellSite (c d : K) (wt : ι → K × K) (hb : b + k ≤ B)
    {w : List (Letter (Fin (2 * k + 1)) ι)} (hw : ∀ a ∈ w, ∀ i ∈ a.cuts, i ≠ 0)
    {m : Matrix (Fin k → Bool) (Fin k → Bool) K} (h : ActsOnCode (wordOp c d wt w) m) :
    ActsOnCode (wordOp c d wt (w.map (Letter.map (cellSite hb)))) (placeCell hb m) := by
  intro s
  have step : ∀ t : Fin B → Bool,
      wordOp c d wt (w.map (Letter.map (cellSite hb)))
        (placeOp (cellSite hb) (restSetoid hb t) (codeVec k (cellBits hb s))) =
      ∑ x : Fin k → Bool, m x (cellBits hb s) •
        placeOp (cellSite hb) (restSetoid hb t) (codeVec k x) := by
    intro t
    have hρ : ∀ l l', restSetoid hb t (cellSite hb l) (cellSite hb l') → l = l' :=
      fun l l' hl => eq_of_blockSetoid_insert (cellSite_injective hb) hl
    have hcut : ∀ a ∈ w, ∀ i ∈ a.cuts, IsAlone (restSetoid hb t) (cellSite hb i) :=
      fun a ha i hi => isAlone_blockSetoid_insert (cellSite_injective hb) (hw a ha i hi)
    rw [wordOp_placeOp c d wt (cellSite_injective hb) hρ hcut, h, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul]
  rw [sum_placeCell_smul hb m s, codeVec_eq_sum_placeOp hb s, map_sum]
  simp only [map_smul, step, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [codeVec_eq_sum_placeOp hb (glueBits b x s), Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [outerCoef_glueBits, cellBits_glueBits, smul_comm]

end Graph.Transfer
