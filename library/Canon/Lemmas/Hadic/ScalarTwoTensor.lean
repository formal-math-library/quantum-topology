/-
The universal invariant of a bottom tangle for a scalar two-tensor.
-/
import Canon.Lemmas.Hadic.SlotElement
import Canon.Lemmas.Hopf.BeadBaseChange

/-!
# The universal invariant for a scalar two-tensor

Let the two-tensor be a scalar, `R = c (1 ⊗ 1)` for an invertible power series `c`, let `S` be a
linear map with `S(1) = 1` and let `g = 1`.  Then every crossing of a sliced diagram
contributes a scalar to the product of beads `Hadic.beadProduct`, the power series
`c` or its inverse, and the universal invariant is the product of these scalars.  This
separates a diagram from those obtained by changing some of its crossings.

## Main definitions

* `Hadic.isFirstLeg slots inv s`: the slot `s` is the first leg of a crossing whose second leg
  has a slot, and the mark of the crossing for the inverse two-tensor is `inv`.

## Main results

* `Hadic.universalInvariant_smul_one`: the universal invariant for `R = c (1 ⊗ 1)` is `c` to the
  number of first legs not marked for the inverse two-tensor, times the inverse of `c` to the
  number of those marked for it.
-/

open PowerSeries TensorProduct Diagram.Sliced

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- Whether the slot `s` is the first leg of a crossing whose second leg has a slot in the list
`slots`, the crossing being marked `inv` for the inverse two-tensor. -/
def isFirstLeg (slots : List (ℕ × Bead)) (inv : Bool) (s : ℕ × Bead) : Bool :=
  match s.2 with
  | Sum.inl (c, false, inv', _) =>
    inv' == inv && decide (Hopf.secondLegSlot slots c < slots.length)
  | _ => false

/-- For the scalar two-tensors `c (1 ⊗ 1)` and `c' (1 ⊗ 1)` and `g = 1`, the element of a slot
is a scalar: `c` or `c'` at the first leg of a crossing, and `1` elsewhere. -/
theorem slotElement_smul_one (c c' : k⟦X⟧) (slots : List (ℕ × Bead)) (p : Fin slots.length) :
    slotElement k (c • (1 : completedTensor k A A)) (c' • 1) 1 1 slots.length slots p =
      algebraMap k⟦X⟧ _ (if isFirstLeg slots false slots[p] then c
        else if isFirstLeg slots true slots[p] then c' else 1) := by
  have h1 : ∀ q : Fin slots.length, completionLinearMap k (placePair k slots.length p q)
      (1 : completedTensor k A A) = 1 := by
    intro q
    rw [← tmul_one_one, tmul, completionLinearMap_toCompletion]
    simp only [placePair, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, map_one, mul_one]
  have hp : slots[p.val]? = some slots[p] := List.getElem?_eq_getElem p.isLt
  rcases hs : slots[p] with ⟨i, ⟨cr, _ | _, _ | _, anti⟩ | inv⟩
  all_goals simp only [slotElement, hp, hs, isFirstLeg]
  · by_cases h : Hopf.secondLegSlot slots cr < slots.length
    · simp [h, h1, Algebra.algebraMap_eq_smul_one]
    · simp [h]
  · by_cases h : Hopf.secondLegSlot slots cr < slots.length
    · simp [h, h1, Algebra.algebraMap_eq_smul_one]
    · simp [h]
  · simp
  · simp
  · simp only [ite_self, map_one, Bool.false_eq_true, if_false]

/-- The multiplication along the strands sends `1` to `1`, for a map `S` with `S(1) = 1` and
slots whose strands are among the `n` strands. -/
theorem lift_beadMul_one (S : A →ₗ[k⟦X⟧] A) (hS : S 1 = 1) (n : ℕ) (slots : List (ℕ × Bead))
    (hn : ∀ s ∈ slots, s.1 < n) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n slots.length slots) 1 = 1 := by
  rw [PiTensorProduct.one_def, lift_beadMul_tprod_eq_prod]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨p, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  have hlt : slots[p.val].1 < n := hn _ (List.getElem_mem p.isLt)
  rcases hs : slots[p.val] with ⟨i, ⟨cr, leg, inv, _ | _⟩ | inv⟩
  all_goals
    rw [hs] at hlt
    simp [hs, Hopf.slotMap, hlt, hS, ← PiTensorProduct.one_def]

/-- The universal invariant for a scalar two-tensor: for `R = c (1 ⊗ 1)` with `c c' = 1`, a map
`S` with `S(1) = 1` and `g = 1`, the universal invariant of a sliced diagram is the scalar `c`
to the number of the first legs of crossings not marked for the inverse two-tensor, times `c'`
to the number of those marked for it. -/
theorem universalInvariant_smul_one {w : List (List Diagram.Elementary)} {n : ℕ}
    (hn : ∀ s ∈ Hopf.beadSlots (bottomBeads w n), s.1 < n) (S : A →ₗ[k⟦X⟧] A) (hS : S 1 = 1)
    {c c' : k⟦X⟧} (hc : c * c' = 1) :
    beadProduct k S (c • 1) 1 n
      (bottomBeads w n) =
      (c ^ (Hopf.beadSlots (bottomBeads w n)).countP
          (isFirstLeg (Hopf.beadSlots (bottomBeads w n)) false) *
        c' ^ (Hopf.beadSlots (bottomBeads w n)).countP
          (isFirstLeg (Hopf.beadSlots (bottomBeads w n)) true)) • 1 := by
  generalize hslots : Hopf.beadSlots (bottomBeads w n) = slots at hn
  have hinv : Ring.inverse (c • (1 : completedTensor k A A)) = c' • 1 := by
    have h1 : (c • (1 : completedTensor k A A)) * (c' • 1) = 1 := by
      rw [smul_mul_smul_comm, mul_one, hc, one_smul]
    have h2 : (c' • (1 : completedTensor k A A)) * (c • 1) = 1 := by
      rw [smul_mul_smul_comm, mul_one, mul_comm, hc, one_smul]
    exact Ring.inverse_unit ⟨_, _, h1, h2⟩
  have hprod : ∀ l : List (ℕ × Bead),
      (l.map fun s => if isFirstLeg slots false s then c
        else if isFirstLeg slots true s then c' else 1).prod =
      c ^ l.countP (isFirstLeg slots false) * c' ^ l.countP (isFirstLeg slots true) := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.countP_cons, List.countP_cons]
      rcases s with ⟨i, ⟨cr, _ | _, _ | _, anti⟩ | inv⟩
      · by_cases h : Hopf.secondLegSlot slots cr < slots.length
        · simp [isFirstLeg, h, pow_succ]
          ring
        · simp [isFirstLeg, h]
      · by_cases h : Hopf.secondLegSlot slots cr < slots.length
        · simp [isFirstLeg, h, pow_succ]
          ring
        · simp [isFirstLeg, h]
      · simp [isFirstLeg]
      · simp [isFirstLeg]
      · simp [isFirstLeg]
  rw [beadProduct_eq_prod_slotElement k S _ 1 (N := slots.length) hslots rfl, hinv,
    Ring.inverse_one, funext (slotElement_smul_one k c c' slots)]
  have hmap : (slots.map fun s => algebraMap k⟦X⟧ (completedPower k A slots.length)
      (if isFirstLeg slots false s then c else if isFirstLeg slots true s then c' else 1)).prod =
      algebraMap k⟦X⟧ _ (c ^ slots.countP (isFirstLeg slots false) *
        c' ^ slots.countP (isFirstLeg slots true)) := by
    rw [← hprod, map_list_prod, List.map_map]
    rfl
  simp only [Fin.getElem_fin]
  rw [List.ofFn_getElem_eq_map slots fun s => algebraMap k⟦X⟧ (completedPower k A slots.length)
      (if isFirstLeg slots false s then c else if isFirstLeg slots true s then c' else 1),
    hmap, Algebra.algebraMap_eq_smul_one, map_smul,
    ← map_one (toCompletion k _), completionLinearMap_toCompletion,
    lift_beadMul_one k S hS n slots hn, map_one]

end Hadic
