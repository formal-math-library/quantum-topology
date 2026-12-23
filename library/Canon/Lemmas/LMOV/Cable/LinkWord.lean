/-
Words of links read as labelled words on the natural numbers.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Homfly.SymmetricColoured.WritheScaling
import Canon.Lemmas.LMOV.Cable.Moves
import Canon.Lemmas.LMOV.Cable.WritheParity

/-!
# The word of a link as a labelled word

A word of a framed closure, with every position labelled by its component, is a labelled word
whose classes are single cycles.  For the framing zero every class has self-writhe zero, and the
exponent sum of the cable with `g c` strands on the component `c` is twice the sum of the linking
numbers times the sizes.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Cable.exists_labels`: the labelling by components.
* `LMOV.Cable.classWrithe_natWord_eq_zero`: the self-writhes.
* `LMOV.Cable.braidExp_wordBraid`, `LMOV.Cable.weightedExponent_mul_eq_sum`: the exponent sum of
  a cable.
-/

noncomputable section

namespace LMOV.Cable

open Braid ReshetikhinTuraev
open Homfly.SymColour (braidExp braidExp_mul braidExp_inv braidExp_one braidExp_blockProd)
open scoped Manifold

variable {k p : ℕ}

/-- A word on `k` strands as a word of numbered letters. -/
def natWord (w : List (Fin (k - 1) × Bool)) : List (ℕ × Bool) :=
  w.map fun l => (l.1.val, l.2)

/-- The labels of the strands as labels of all numbers. -/
def natLab (lab : Fin k → Fin p) (x : ℕ) : ℕ :=
  if h : x < k then (lab ⟨x, h⟩).val else p

/-- The label of a strand. -/
theorem natLab_val (lab : Fin k → Fin p) (x : Fin k) : natLab lab x = lab x := by
  simp [natLab]

/-- The label of a position below `k`. -/
theorem natLab_of_lt (lab : Fin k → Fin p) {x : ℕ} (h : x < k) :
    natLab lab x = lab ⟨x, h⟩ :=
  dif_pos h

/-- The word stays on the strands. -/
theorem isWordOn_natWord (w : List (Fin (k - 1) × Bool)) : IsWordOn k (natWord w) := fun l hl => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
  have := x.1.isLt
  simp only
  omega

/-- An exchange of two positions is that of two strands. -/
theorem swapPos_val (i : Fin (k - 1)) (x : Fin k) :
    swapPos i.val x.val = (BraidGroup.adjSwap k i x).val := by
  simp only [swapPos_apply, BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all

/-- The permutation of the word undoes the permutation of the strands. -/
theorem wordPerm_natWord_strandPerm : ∀ (w : List (Fin (k - 1) × Bool)) (x : Fin k),
    wordPerm (natWord w) (strandPerm w x).val = x.val
  | [], _ => rfl
  | l :: w, x => by
    rw [natWord, List.map_cons, wordPerm_cons, strandPerm_cons, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, ← natWord, wordPerm_natWord_strandPerm w, swapPos_val]
    simp [BraidGroup.adjSwap]

/-- Strands of one cycle are positions of one cycle. -/
theorem sameCycle_natWord {w : List (Fin (k - 1) × Bool)} {a b : Fin k}
    (h : (strandPerm w).SameCycle a b) : (wordPerm (natWord w)).SameCycle a.val b.val := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact .refl _ _
  | succ i ih =>
    refine ih.trans ?_
    rw [pow_succ', Equiv.Perm.mul_apply]
    conv_lhs => rw [← wordPerm_natWord_strandPerm w ((strandPerm w ^ i) a)]
    exact Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)

/-- A labelling that is constant on the cycles is kept by the word. -/
theorem natLab_wordPerm {w : List (Fin (k - 1) × Bool)} {lab : Fin k → Fin p}
    (hlab : ∀ x, lab (strandPerm w x) = lab x) {x : ℕ} (hx : x < k) :
    natLab lab (wordPerm (natWord w) x) = natLab lab x := by
  obtain ⟨y, hy⟩ := (strandPerm w).surjective ⟨x, hx⟩
  have h := wordPerm_natWord_strandPerm w y
  rw [hy] at h
  rw [h, natLab_val, natLab_of_lt lab hx, ← hy, hlab]

/-- **The labelling of the word of a framed closure by components.** -/
theorem exists_labels {w : List (Fin (k - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p}
    {e : Fin p → Component w} (hfc : IsFramedClosure w L e) :
    ∃ lab : Fin k → Fin p, (∀ x, lab (strandPerm w x) = lab x) ∧
      (∀ x, e (lab x) = Component.mk w x) ∧ (∀ c, ∃ x, lab x = c) ∧
      ∀ x y, lab x = lab y → (strandPerm w).SameCycle x y := by
  have he : ∀ x, e ((Equiv.ofBijective e hfc.bijective).symm (Component.mk w x)) =
      Component.mk w x := fun x => Equiv.apply_symm_apply (Equiv.ofBijective e hfc.bijective) _
  refine ⟨fun x => (Equiv.ofBijective e hfc.bijective).symm (Component.mk w x), fun x => ?_,
    he, fun c => ?_, fun x y h => ?_⟩
  · show (Equiv.ofBijective e hfc.bijective).symm _ = _
    rw [Component.mk_strandPerm]
  · obtain ⟨x, hx⟩ := Component.mk_surjective w (e c)
    exact ⟨x, hfc.bijective.1 ((he x).trans hx)⟩
  · exact (Component.mk_eq_mk_iff w _ _).1 ((Equiv.symm_apply_eq _).1 h |>.trans (he y))

/-- The crossings of a class with itself, counted in the word. -/
theorem classWrithe_natWord (c : Fin p) : ∀ (w : List (Fin (k - 1) × Bool)) (lab : Fin k → Fin p),
    classWrithe c c (natWord w) (natLab lab) =
      weightedExponent (fun x y => if x = c ∧ y = c then 1 else 0) w lab
  | [], _ => rfl
  | l :: w, lab => by
    have hl := l.1.isLt
    have hlab : natLab lab ∘ swapPos l.1.val = natLab (lab ∘ BraidGroup.adjSwap k l.1) := by
      funext x
      by_cases hx : x < k
      · rw [Function.comp_apply, swapPos_val l.1 ⟨x, hx⟩, natLab_val, natLab_of_lt _ hx,
          Function.comp_apply]
      · rw [Function.comp_apply, swapPos_apply_of_ne (by omega) (by omega), natLab, natLab,
          dif_neg hx, dif_neg hx]
    rw [natWord, List.map_cons, classWrithe, hlab, ← natWord, classWrithe_natWord c w,
      weightedExponent_cons]
    simp only [natLab_of_lt lab (show l.1.val < k by omega),
      natLab_of_lt lab (show l.1.val + 1 < k by omega), Fin.val_inj, or_self]
    obtain ⟨i, b⟩ := l
    cases b <;> simp [and_comm] <;> split_ifs <;> rfl

/-- **A component of framing zero has self-writhe zero.** -/
theorem classWrithe_natWord_eq_zero {w : List (Fin (k - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p}
    {e : Fin p → Component w} (hfc : IsFramedClosure w L e) {lab : Fin k → Fin p}
    (he : ∀ x, e (lab x) = Component.mk w x) {c : Fin p} (hc : L.framing c = 0) :
    classWrithe c c (natWord w) (natLab lab) = 0 := by
  set ω : Component w → Fin p := fun j => (Equiv.ofBijective e hfc.bijective).symm j with hω
  have hlab : lab = ω ∘ Component.mk w := funext fun x => by
    rw [hω, Function.comp_apply, Equiv.eq_symm_apply, Equiv.ofBijective_apply, he]
  rw [classWrithe_natWord, hlab, ReshetikhinTuraev.weightedExponent_eq_sum_linkingMatrix]
  have hiff : ∀ j, ω j = c ↔ j = e c := fun j => by
    rw [hω, Equiv.symm_apply_eq, Equiv.ofBijective_apply]
  simp only [hiff, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [← hfc.linkingMatrix_apply c c]
  exact (if_pos rfl).trans hc

/-! ### The exponent sum of a cable -/

/-- The weighted exponent sum for a product weight through the crossings of pairs of strands. -/
theorem two_mul_weightedExponent_mul {W : Type*} (g : W → ℤ) (κ₀ : Fin k → W) :
    ∀ (w : List (Fin (k - 1) × Bool)) (π : Equiv.Perm (Fin k)),
      2 * weightedExponent (fun x y => g x * g y) w (κ₀ ∘ π) =
        ∑ x, ∑ y, g (κ₀ x) * g (κ₀ y) * crossingAux w π x y
  | [], π => by simp [weightedExponent_nil, crossingAux]
  | l :: w, π => by
    rw [sum_crossingAux_cons, ← two_mul_weightedExponent_mul g κ₀ w, weightedExponent_cons,
      show (κ₀ ∘ ⇑π) ∘ ⇑(BraidGroup.adjSwap k l.1) = κ₀ ∘ ⇑(π * BraidGroup.adjSwap k l.1) from
        rfl]
    obtain ⟨i, b⟩ := l
    cases b <;> simp <;> ring

/-- **The exponent sum with product weights through the linking matrix.** -/
theorem weightedExponent_mul_eq_sum {W : Type*} (g : W → ℤ) (w : List (Fin (k - 1) × Bool))
    (ω : Component w → W) :
    weightedExponent (fun x y => g x * g y) w (ω ∘ Component.mk w) =
      ∑ c, ∑ d, g (ω c) * g (ω d) * linkingMatrix w c d := by
  have h := two_mul_weightedExponent_mul g (ω ∘ Component.mk w) w 1
  have h2 : 2 * (∑ c, ∑ d, g (ω c) * g (ω d) * linkingMatrix w c d) =
      ∑ x, ∑ y, g ((ω ∘ Component.mk w) x) * g ((ω ∘ Component.mk w) y) *
        crossingAux w 1 x y := by
    rw [← sum_sum_sum_sum_ite (Component.mk w), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_left_comm, two_mul_linkingMatrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : Component.mk w x = c ∧ Component.mk w y = d
    · rw [if_pos hxy, if_pos hxy, Function.comp_apply, Function.comp_apply, hxy.1, hxy.2]
      rfl
    · rw [if_neg hxy, if_neg hxy, mul_zero]
  rw [show ω ∘ Component.mk w = (ω ∘ Component.mk w) ∘ ⇑(1 : Equiv.Perm (Fin k)) from rfl]
  omega

/-- **The exponent sum of the cable of a word.** -/
theorem braidExp_wordBraid {N : ℕ} : ∀ (w : List (Fin (k - 1) × Bool)) (sz : ℕ → ℕ),
    offset sz k ≤ N → braidExp (wordBraid N (natWord w) sz) =
      weightedExponent (fun x y => (x : ℤ) * y) w fun a : Fin k => sz a
  | [], _, _ => braidExp_one
  | l :: w, sz, hN => by
    have hl := l.1.isLt
    have hw : IsWordOn k [(l.1.val, l.2)] := fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      simp only
      omega
    have hN' : offset (sz ∘ swapPos l.1.val) k ≤ N := (offset_sizesAfter hw sz).le.trans hN
    rw [natWord, List.map_cons, wordBraid, braidExp_mul, ← natWord,
      braidExp_wordBraid w (sz ∘ swapPos l.1.val) hN', weightedExponent_cons]
    have h2 := offset_add_le sz (show l.1.val + 1 < k by omega)
    rw [offset_succ] at h2
    congr 1
    · obtain ⟨i, b⟩ := l
      cases b
      · rw [letterBraid_false, braidExp_inv, braidExp_blockProd _ _ _ (by simp only at h2 ⊢; omega)]
        simp; ring
      · rw [letterBraid_true, braidExp_blockProd _ _ _ (by simp only at h2 ⊢; omega)]
        simp; ring
    · congr 1
      funext a
      rw [Function.comp_apply, Function.comp_apply, swapPos_val]

end LMOV.Cable
