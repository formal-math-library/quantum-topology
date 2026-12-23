/-
The state sum of a spin model and isotopy.
-/
import Canon.Lemmas.FurtherTheory.SpinModel.Operators
import Canon.PlanarAlgebra.Annular

/-!
# The state sum of a spin model

A list of slices with one-boxes acts on the functions of the spins of the shaded regions.  Summing
over the spins of the regions in between, this is the state sum of the spin model.  An isotopy of
the tangle does not change it when the weights of the two kinds of extrema are inverse to each
other.

## Main definitions

* `FurtherTheory.SpinModel.wordOp`: the operator of a list of slices.

## Main results

* `FurtherTheory.SpinModel.wordOp_eq_of_step`: invariance under isotopy moves.
-/

open PlanarAlgebraB

noncomputable section

namespace FurtherTheory.SpinModel

variable (K : Type*) [CommRing K] (I : Type*)

/-- The labels of a spin model: a one-box bears a function on the spins, and there are no others. -/
def Label (k : ℕ) : Type _ :=
  {_x : I → K // k = 1}

/-- The number of shaded regions on the left of the region with `p` strings on its left. -/
def before : Bool → ℕ → ℕ
  | false, p => p / 2
  | true, p => (p + 1) / 2

theorem shade_false (p : ℕ) : shade false p = decide (p % 2 = 1) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change (!shade false p) = _
    rw [ih, ← decide_not]
    exact decide_eq_decide.2 (by omega)

theorem shade_true (p : ℕ) : shade true p = decide (p % 2 = 0) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change (!shade true p) = _
    rw [ih, ← decide_not]
    exact decide_eq_decide.2 (by omega)

theorem before_add (s : Bool) (p q : ℕ) :
    before s (p + q) = before s p + before (shade s p) q := by
  cases s
  · rw [shade_false]
    by_cases h : p % 2 = 1
    · rw [decide_eq_true h]
      change (p + q) / 2 = p / 2 + (q + 1) / 2
      omega
    · rw [decide_eq_false h]
      change (p + q) / 2 = p / 2 + q / 2
      omega
  · rw [shade_true]
    by_cases h : p % 2 = 0
    · rw [decide_eq_true h]
      change (p + q + 1) / 2 = (p + 1) / 2 + (q + 1) / 2
      omega
    · rw [decide_eq_false h]
      change (p + q + 1) / 2 = (p + 1) / 2 + q / 2
      omega

theorem before_add_two (s : Bool) (p : ℕ) : before s (p + 2) = before s p + 1 := by
  rw [before_add]
  cases shade s p <;> rfl

variable {K I} [Fintype I] [DecidableEq I]

/-- The operator of a slice; `t` is the weight of an extremum in an unshaded region and `t'` that of
one in a shaded region. -/
def sliceOp (t t' : K) (s : Bool) : Slice (Label K I) → (((ℕ → I) → K) →ₗ[K] (ℕ → I) → K)
  | (i, Sum.inl false) => if shade s i then joinOp t' (before s i) else endOp t (before s i)
  | (i, Sum.inl true) => if shade s i then cutOp t' (before s i) else startOp t (before s i)
  | (i, Sum.inr x) => boxOp x.2.1 (before s (i + 1))

/-- The operator of a list of slices read from the top: the last slice acts first. -/
def wordOp (t t' : K) (s : Bool) : List (Slice (Label K I)) → (((ℕ → I) → K) →ₗ[K] (ℕ → I) → K)
  | [] => LinearMap.id
  | g :: w => sliceOp t t' s g ∘ₗ wordOp t t' s w

variable (t t' : K) (s : Bool)

theorem wordOp_append (u v : List (Slice (Label K I))) :
    wordOp t t' s (u ++ v) = wordOp t t' s u ∘ₗ wordOp t t' s v := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    exact (congrArg (sliceOp t t' s g ∘ₗ ·) ih).trans (LinearMap.comp_assoc _ _ _).symm

/-- A slice moved to the right acts on the later regions. -/
theorem sliceOp_shift (p : ℕ) (g : Slice (Label K I)) :
    sliceOp t t' s (g.shift p) = tailOp (before s p) (sliceOp t t' (shade s p) g) := by
  obtain ⟨i, (_ | _) | x⟩ := g
  · change (if shade s (p + i) then _ else _) = tailOp _ (if shade (shade s p) i then _ else _)
    rw [shade_add, before_add]
    split_ifs
    · exact (tailOp_joinOp _ _ _).symm
    · exact (tailOp_endOp _ _ _).symm
  · change (if shade s (p + i) then _ else _) = tailOp _ (if shade (shade s p) i then _ else _)
    rw [shade_add, before_add]
    split_ifs
    · exact (tailOp_cutOp _ _ _).symm
    · exact (tailOp_startOp _ _ _).symm
  · change boxOp _ (before s (p + i + 1)) = tailOp _ (boxOp _ _)
    rw [tailOp_boxOp, Nat.add_assoc, before_add]

/-- A list of slices moved to the right acts on the later regions. -/
theorem wordOp_map_shift (p : ℕ) (w : List (Slice (Label K I))) :
    wordOp t t' s (w.map (Slice.shift p)) = tailOp (before s p) (wordOp t t' (shade s p) w) := by
  induction w with
  | nil => exact (tailOp_id _).symm
  | cons g w ih =>
    change sliceOp t t' s (g.shift p) ∘ₗ wordOp t t' s (w.map (Slice.shift p)) = _
    rw [ih, sliceOp_shift, ← tailOp_comp]
    rfl

/-- What happens on the right of a shaded region does not change its spin. -/
theorem isDiagonal_sliceOp (g : Slice (Label K I)) : IsDiagonal (sliceOp t t' true g) := by
  obtain ⟨i, (_ | _) | x⟩ := g
  · change IsDiagonal (if shade true i then _ else _)
    split_ifs with h
    · exact isDiagonal_joinOp _ _
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h' => h (h' ▸ rfl)
      rw [show before true (i + 1) = 1 + i / 2 by change (i + 1 + 1) / 2 = _; omega, ← tailOp_endOp]
      exact isDiagonal_tailOp one_pos _
  · change IsDiagonal (if shade true i then _ else _)
    split_ifs with h
    · exact isDiagonal_cutOp _ _
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h' => h (h' ▸ rfl)
      rw [show before true (i + 1) = 1 + i / 2 by change (i + 1 + 1) / 2 = _; omega,
        ← tailOp_startOp]
      exact isDiagonal_tailOp one_pos _
  · exact isDiagonal_boxOp _ _

/-- Distant slices may exchange their heights. -/
theorem wordOp_exchange {g : Slice (Label K I)} {c : ℕ} (hg : g.Fits s c)
    (κ : Bool ⊕ Sigma (Label K I)) (d : ℕ) :
    wordOp t t' s [g, (g.pos + g.bot + d, κ)] = wordOp t t' s [(g.pos + g.top + d, κ), g] := by
  have hs (p : ℕ) :
      sliceOp t t' s (p + d, κ) = tailOp (before s p) (sliceOp t t' (shade s p) (d, κ)) :=
    sliceOp_shift t t' s p (d, κ)
  change sliceOp t t' s g ∘ₗ sliceOp t t' s (g.pos + g.bot + d, κ) =
    sliceOp t t' s (g.pos + g.top + d, κ) ∘ₗ sliceOp t t' s g
  rw [hs, hs]
  obtain ⟨i, (_ | _) | ⟨k, x, hk⟩⟩ := g
  · change (if shade s i then joinOp t' (before s i) else endOp t (before s i)) ∘ₗ
      tailOp (before s i) (sliceOp t t' (shade s i) (d, κ)) =
        tailOp (before s (i + 2)) (sliceOp t t' (shade s (i + 2)) (d, κ)) ∘ₗ
          (if shade s i then joinOp t' (before s i) else endOp t (before s i))
    rw [before_add_two, shade_add_two]
    cases h : shade s i
    · exact endOp_comp_tailOp _ _ _
    · exact joinOp_comp_tailOp _ _ (isDiagonal_sliceOp t t' (d, κ))
  · change (if shade s i then cutOp t' (before s i) else startOp t (before s i)) ∘ₗ
      tailOp (before s (i + 2)) (sliceOp t t' (shade s (i + 2)) (d, κ)) =
        tailOp (before s i) (sliceOp t t' (shade s i) (d, κ)) ∘ₗ
          (if shade s i then cutOp t' (before s i) else startOp t (before s i))
    rw [before_add_two, shade_add_two]
    cases h : shade s i
    · exact startOp_comp_tailOp _ _ _
    · exact cutOp_comp_tailOp _ _ (isDiagonal_sliceOp t t' (d, κ))
  · obtain rfl : k = 1 := hk
    have h : shade s (i + 1) = true := by
      change (!shade s i) = true
      rw [show shade s i = false from hg.2]
      rfl
    change boxOp x (before s (i + 1)) ∘ₗ
      tailOp (before s (i + 1)) (sliceOp t t' (shade s (i + 1)) (d, κ)) =
        tailOp (before s (i + 1)) (sliceOp t t' (shade s (i + 1)) (d, κ)) ∘ₗ
          boxOp x (before s (i + 1))
    rw [h]
    exact boxOp_comp_tailOp _ _ (isDiagonal_sliceOp t t' (d, κ))

section Snakes

variable {t t' : K} (htt : t * t' = 1) (j : ℕ)
include htt

/-- A region that starts and is joined to the next one at once leaves no trace. -/
theorem startOp_comp_joinOp : startOp t j ∘ₗ joinOp t' j =
    (LinearMap.id : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h₁ : ∀ c, put j c r j = c := fun c => (if_neg (lt_irrefl _)).trans (if_pos rfl)
  have h₂ : ∀ c, put j c r (j + 1) = r j := fun c =>
    (if_neg (by omega)).trans ((if_neg (by omega)).trans (congrArg r (by omega)))
  rw [LinearMap.comp_apply, startOp_apply]
  simp only [joinOp_apply, h₁, h₂, drop_put, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← mul_assoc, htt, one_mul]
  rfl

/-- The same on the other side. -/
theorem startOp_succ_comp_joinOp : startOp t (j + 1) ∘ₗ joinOp t' j =
    (LinearMap.id : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h₁ : ∀ c, put (j + 1) c r j = r j := fun c => if_pos (Nat.lt_succ_self j)
  have h₂ : ∀ c, put (j + 1) c r (j + 1) = c := fun c =>
    (if_neg (lt_irrefl _)).trans (if_pos rfl)
  have h₃ : drop j (put (j + 1) (r j) r) = r := funext fun n => by
    simp only [drop, put]
    split_ifs <;> first | rfl | omega | exact congrArg r (by omega)
  rw [LinearMap.comp_apply, startOp_apply]
  simp only [joinOp_apply, h₁, h₂, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, h₃]
  rw [← mul_assoc, htt, one_mul]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- A region that is cut and whose left part ends at once is unchanged. -/
theorem cutOp_comp_endOp : cutOp t' j ∘ₗ endOp t j =
    (LinearMap.id : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) := by
  refine LinearMap.ext fun f => funext fun r => ?_
  rw [LinearMap.comp_apply, cutOp_apply, endOp_apply, drop_double, ← mul_assoc, mul_comm t', htt,
    one_mul]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- A region that is cut and whose right part ends at once is unchanged. -/
theorem cutOp_comp_endOp_succ : cutOp t' j ∘ₗ endOp t (j + 1) =
    (LinearMap.id : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) := by
  refine LinearMap.ext fun f => funext fun r => ?_
  rw [LinearMap.comp_apply, cutOp_apply, endOp_apply, drop_succ_double, ← mul_assoc, mul_comm t',
    htt, one_mul]
  rfl

end Snakes

section Boxes

omit [Fintype I]

omit [DecidableEq I] in
/-- A box on a string passes a cut of the region on its right. -/
theorem cutOp_comp_boxOp (x : I → K) (j : ℕ) :
    cutOp t j ∘ₗ boxOp x j = boxOp x j ∘ₗ cutOp t j := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h : double j r j = r j := if_pos le_rfl
  simp only [LinearMap.comp_apply, cutOp_apply, boxOp_apply, h]
  ring

omit [DecidableEq I] in
/-- A box on the next string passes a cut of the region on its left. -/
theorem cutOp_comp_boxOp_succ (x : I → K) (j : ℕ) :
    cutOp t j ∘ₗ boxOp x (j + 1) = boxOp x j ∘ₗ cutOp t j := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h : double j r (j + 1) = r j := if_neg (by omega)
  simp only [LinearMap.comp_apply, cutOp_apply, boxOp_apply, h]
  ring

/-- A box on a string passes the union of the region on its right with the next one. -/
theorem boxOp_comp_joinOp (x : I → K) (j : ℕ) :
    boxOp x j ∘ₗ joinOp t j = joinOp t j ∘ₗ boxOp x j := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h : drop j r j = r (j + 1) := if_neg (lt_irrefl _)
  simp only [LinearMap.comp_apply, joinOp_apply, boxOp_apply, h]
  split_ifs with h'
  · rw [h']
    ring
  · ring

/-- A box on the next string passes the union of the region on its left with the one before. -/
theorem boxOp_succ_comp_joinOp (x : I → K) (j : ℕ) :
    boxOp x (j + 1) ∘ₗ joinOp t j = joinOp t j ∘ₗ boxOp x j := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h : drop j r j = r (j + 1) := if_neg (lt_irrefl _)
  simp only [LinearMap.comp_apply, joinOp_apply, boxOp_apply, h]
  ring

end Boxes

section Moves

variable {t t' : K} (htt : t * t' = 1)
include htt

/-- The removal of a zigzag. -/
theorem wordOp_snake {l : List (Slice (Label K I))} (h : Snake l) :
    wordOp t t' s l = LinearMap.id := by
  obtain ⟨i, rfl | rfl⟩ := h
  · change (if shade s i then cutOp t' (before s i) else startOp t (before s i)) ∘ₗ
      (if shade s (i + 1) then joinOp t' (before s (i + 1)) else endOp t (before s (i + 1))) = _
    rw [before_add]
    change (if shade s i then _ else _) ∘ₗ (if !shade s i then _ else _) = _
    cases shade s i
    · exact startOp_comp_joinOp htt _
    · exact cutOp_comp_endOp_succ htt _
  · change
      (if shade s (i + 1) then cutOp t' (before s (i + 1)) else startOp t (before s (i + 1))) ∘ₗ
        (if shade s i then joinOp t' (before s i) else endOp t (before s i)) = _
    rw [before_add]
    change (if !shade s i then _ else _) ∘ₗ (if shade s i then _ else _) = _
    cases shade s i
    · exact cutOp_comp_endOp htt _
    · exact startOp_succ_comp_joinOp htt _

/-- The full turn of a box. -/
theorem wordOp_rotation {p : Sigma (Label K I) → Prop} {l l' : List (Slice (Label K I))}
    (h : Rotation p l l') {c c' : ℕ} (hl : Valid s c l c') :
    wordOp t t' s l = wordOp t t' s l' := by
  obtain ⟨i, k, ⟨x, hk⟩, -, rfl, h⟩ := h
  obtain rfl : k = 1 := hk
  have hi : shade s i = false := hl.1.2
  have hi₁ : shade s (i + 1) = true := congrArg (!·) hi
  have hi₂ : shade s (i + 2) = false := (shade_add_two s i).trans hi
  have h₁ : before s (i + 1) = before s i := by
    rw [before_add, hi]
    rfl
  have h₂ : before s (i + 2) = before s i + 1 := before_add_two s i
  have h₃ : before s (i + 2 + 1) = before s i + 1 := by
    rw [before_add, h₂, hi₂]
    rfl
  have e₀ : wordOp t t' s [Slice.box i (⟨x, rfl⟩ : Label K I 1)] = boxOp x (before s i) :=
    congrArg (boxOp x) h₁
  let S : Slice (Label K I) → (((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) := sliceOp t t' s
  have e₁ : S (Slice.cap i) = startOp t (before s i) := by
    simp [S, sliceOp, Slice.cap, hi]
  have e₂ : S (Slice.cap (i + 1)) = cutOp t' (before s i) := by
    simp [S, sliceOp, Slice.cap, hi₁, h₁]
  have e₃ : S (Slice.cap (i + 2)) = startOp t (before s i + 1) := by
    simp [S, sliceOp, Slice.cap, hi₂, h₂]
  have e₄ : S (Slice.box (i + 2) (⟨x, rfl⟩ : Label K I 1)) = boxOp x (before s i + 1) :=
    congrArg (boxOp x) h₃
  have e₅ : S (Slice.cup i) = endOp t (before s i) := by
    simp [S, sliceOp, Slice.cup, hi]
  have e₆ : S (Slice.cup (i + 1)) = joinOp t' (before s i) := by
    simp [S, sliceOp, Slice.cup, hi₁, h₁]
  have e₇ : S (Slice.cup (i + 2)) = endOp t (before s i + 1) := by
    simp [S, sliceOp, Slice.cup, hi₂, h₂]
  rw [e₀]
  rcases h with rfl | rfl
  · change _ = S (Slice.cap i) ∘ₗ S (Slice.cap (i + 1)) ∘ₗ
      S (Slice.box (i + 2) (⟨x, rfl⟩ : Label K I 1)) ∘ₗ S (Slice.cup (i + 2)) ∘ₗ
        S (Slice.cup (i + 1))
    rw [e₁, e₂, e₄, e₆, e₇, ← LinearMap.comp_assoc _ _ (cutOp t' _), cutOp_comp_boxOp_succ,
      LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (cutOp t' _), cutOp_comp_endOp_succ htt,
      LinearMap.id_comp, boxOp_comp_joinOp, ← LinearMap.comp_assoc, startOp_comp_joinOp htt,
      LinearMap.id_comp]
  · change _ = S (Slice.cap (i + 1)) ∘ₗ S (Slice.cap (i + 2)) ∘ₗ
      S (Slice.box (i + 2) (⟨x, rfl⟩ : Label K I 1)) ∘ₗ S (Slice.cup (i + 1)) ∘ₗ
        S (Slice.cup i)
    rw [e₂, e₃, e₄, e₅, e₆, ← LinearMap.comp_assoc _ _ (boxOp x _), boxOp_succ_comp_joinOp,
      LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (startOp t _), startOp_succ_comp_joinOp htt,
      LinearMap.id_comp, ← LinearMap.comp_assoc, cutOp_comp_boxOp, LinearMap.comp_assoc,
      cutOp_comp_endOp htt, LinearMap.comp_id]

/-- **Isotopy invariance of the state sum.** -/
theorem wordOp_eq_of_step {p : Sigma (Label K I) → Prop} {w w' : List (Slice (Label K I))}
    (h : Step p w w') {a b : ℕ} (hw : Valid s a w b) : wordOp t t' s w = wordOp t t' s w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  obtain ⟨c', huv, -⟩ := hw.of_append
  obtain ⟨c, -, hl⟩ := huv.of_append
  have key : wordOp t t' s l = wordOp t t' s l' := by
    rcases h with ⟨h, rfl⟩ | ⟨g, κ, d, rfl, rfl⟩ | h
    · exact wordOp_snake s htt h
    · exact wordOp_exchange t t' s hl.1 κ d
    · exact wordOp_rotation s htt h hl
  rw [wordOp_append, wordOp_append, wordOp_append, wordOp_append, key]

end Moves

end FurtherTheory.SpinModel

end
