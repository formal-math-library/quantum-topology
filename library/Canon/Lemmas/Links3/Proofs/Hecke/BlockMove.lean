import Canon.Lemmas.Hecke.ShiftOne
import Canon.Lemmas.KazhdanWenzl.ThetaPower
import Canon.Lemmas.Links3.Hecke.BlockWord
import Canon.Published3.Hecke.BlockCrossing

/-!
# Moving a block of strands across another one

The proofs build the element of the Hecke algebra that moves `j` strands across `n` strands from the
element that moves one strand across `n` strands (`HeckeAlgebraB.braidElt`), with the inclusion and
the shift of the tower of Hecke algebras (`KazhdanWenzl.thetaElt`).  It is the official crossing of
the block of the first `j` strands with the block of the other `n` strands.
-/

namespace Published3.Links.BlockMove

open HeckeAlgebraB Hecke

variable {R : Type*} [CommRing R] (a b : R)

/-- The maps of the tower send the generator with a number to the generator with the same
number. -/
theorem incl_gen {m m' : ℕ} (h : m ≤ m') {i : ℕ} (hi : i < m - 1) :
    incl a b h (gen a b m i) = gen a b m' i := by
  rw [gen, gen, dif_pos hi, dif_pos (show i < m' - 1 by omega), incl_T]
  rfl

/-- The shift adds one to the numbers of the generators. -/
theorem shiftOne_gen (m i : ℕ) : shiftOne a b m (gen a b m i) = gen a b (m + 1) (i + 1) := by
  by_cases hi : i < m - 1
  · rw [gen, gen, dif_pos hi, dif_pos (show i + 1 < m + 1 - 1 by omega), shiftOne_T]
    rfl
  · rw [gen, gen, dif_neg hi, dif_neg (show ¬i + 1 < m + 1 - 1 by omega), map_one]

/-- The element that moves one strand across `n` strands, in an algebra with more strands. -/
theorem incl_braidElt (n : ℕ) : ∀ {m : ℕ} (h : n + 1 ≤ m),
    incl a b h (braidElt a b n) = ((List.range n).reverse.map (gen a b m)).prod := by
  induction n with
  | zero => exact fun h => map_one _
  | succ n ih =>
    intro m h
    have h₁ := incl_gen a b h (i := n) (by omega)
    rw [gen, dif_pos (show n < n + 1 + 1 - 1 by omega)] at h₁
    rw [braidElt_succ, map_mul, incl_incl, ih, h₁, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons]

/-- The iterated inclusion of the proofs is the map of the tower. -/
theorem braidPow_eq (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)) : ∀ j : ℕ,
    KazhdanWenzl.braidPow (H := HeckeAlgebraB R a b) (fun m => incl a b (Nat.le_succ m)) n x j =
      incl a b (by omega) x
  | 0 => (incl_refl_apply a b (n + 1) x).symm
  | j + 1 => (congrArg (incl a b (Nat.le_succ (n + j + 1))) (braidPow_eq n x j)).trans
    (incl_incl a b _ _ x)

/-- The element of the proofs is the product along the word of the crossing of two blocks. -/
theorem thetaElt_eq_prod (n : ℕ) : ∀ j : ℕ,
    KazhdanWenzl.thetaElt (H := HeckeAlgebraB R a b) (fun m => incl a b (Nat.le_succ m))
      (fun m => shiftOne a b m) n (braidElt a b n) j =
        ((blockWord n j).map (gen a b (n + j))).prod
  | 0 => rfl
  | j + 1 => by
    rw [KazhdanWenzl.thetaElt, braidPow_eq, incl_braidElt, thetaElt_eq_prod n j, map_list_prod,
      blockWord, List.map_append, List.prod_append, List.map_map, List.map_map]
    exact congrArg (fun f => _ * ((blockWord n j).map f).prod) (funext (shiftOne_gen a b (n + j)))

/-- The element of the proofs that moves `j` strands across `n` strands is the official crossing of
a block of `j` strands with a block of `n` strands. -/
theorem thetaElt_agreement (n j : ℕ) :
    KazhdanWenzl.thetaElt (H := HeckeAlgebraB R a b) (fun m => incl a b (Nat.le_succ m))
      (fun m => shiftOne a b m) n (braidElt a b n) j =
        incl a b (Nat.add_comm j n).le (blockCrossing a b j n) := by
  rw [thetaElt_eq_prod, blockCrossing, standardBasis_eq_blockWord a b (Nat.add_comm j n),
    map_list_prod, List.map_map]
  · refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    have := lt_of_mem_blockWord n j i hi
    exact (incl_gen a b _ (by omega)).symm
  · refine Fin.addCases (fun i => ?_) fun i => ?_
    · simp [add_comm]
    · simp

end Published3.Links.BlockMove
