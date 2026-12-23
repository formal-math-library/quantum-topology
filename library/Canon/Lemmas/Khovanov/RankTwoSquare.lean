/-
The cube of resolutions of a rank two Frobenius system over the integers is a complex.
-/
import Canon.Lemmas.Khovanov.CubeBasisChange
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Khovanov.LeeCube

/-!
# Squares in the cube of a rank two Frobenius system

Fix integers `h`, `t` and the rank two algebra `ℤ[X]/(X² - h X - t)` on the labels `false` (for
`1`) and `true` (for `X`), with `Δ 1 = 1 ⊗ X + X ⊗ 1 - h 1 ⊗ 1` and `Δ X = X ⊗ X + t 1 ⊗ 1`.
When `h = 2 a` and `t = l² - a²`, substituting `X = a + l X'` turns this system into Lee's system
with comultiplication multiplied by `l`, and rescaling the states removes the factor.

## Main results

* `KhovanovB.RankTwo.sum_cubeIncidence_mul_eq_zero`: the incidence matrix of this system squares
  to zero for `h = 2 a`, `t = l² - a²` and `l ≠ 0`.
-/

namespace KhovanovB

namespace RankTwo

open Finset CubeCommutes CubeDegree

/-- The change of basis `1 ↦ 1`, `X ↦ a + l X'`. -/
def substitution (a l : ℤ) (u v : Bool) : ℤ :=
  if u then (if v then l else a) else (if v then 0 else 1)

/-- The adjugate of `substitution a l`. -/
def substitutionAdj (a l : ℤ) (u v : Bool) : ℤ :=
  if u then (if v then 1 else -a) else (if v then 0 else l)

/-- The substitution times its adjoint is `l` times the identity. -/
theorem sum_substitution_mul_adj (a l : ℤ) (u v : Bool) :
    ∑ r, substitution a l u r * substitutionAdj a l r v = if u = v then l else 0 := by
  cases u <;> cases v <;> simp [substitution, substitutionAdj]; ring

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- Substituting and then applying the adjugate multiplies a generator by a power of `l`. -/
theorem sum_transfer_substitution_mul (a l : ℤ) (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, transfer (substitution a l) x y * transfer (substitutionAdj a l) y z =
      if x = z then l ^ Fintype.card (Circ x.1) else 0 := by
  classical
  rw [sum_transfer_mul]
  obtain ⟨s, u⟩ := x
  obtain ⟨t, v⟩ := z
  by_cases hst : s = t
  · subst hst
    simp only [transfer_mk, labelWeight, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum
        (fun C r => substitution a l (u C) r * substitutionAdj a l r (v C)),
      Finset.prod_congr rfl fun C _ => sum_substitution_mul_adj a l (u C) (v C),
      Finset.prod_ite_zero]
    by_cases huv : u = v
    · subst huv
      rw [if_pos (fun _ _ => rfl), if_pos rfl, Finset.prod_const, Finset.card_univ]
    · rw [if_neg (fun h => huv (funext fun C => h C (mem_univ C))), if_neg]
      intro h
      exact huv (eq_of_heq (Sigma.mk.inj h).2)
  · rw [if_neg (fun h => hst (congrArg Sigma.fst h))]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [transfer_of_ne (substitutionAdj a l) (x := ⟨s, c⟩) (y := ⟨t, v⟩) hst, mul_zero]

variable (Circ) in
/-- Half the sum of the height and the number of circles of a state, rounded down.  Along an edge
it is constant at a merge and goes up by one at a split. -/
def splitLevel (s : Fin n → Bool) : ℕ :=
  ((univ.filter fun k => s k = true).card + Fintype.card (Circ s)) / 2

omit [Fintype X] in
/-- Changing one resolution from `0` to `1` raises the split level by one exactly at a split. -/
theorem splitLevel_update (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (s : Fin n → Bool) (c : Fin n) (hc : s c = false) :
    splitLevel Circ (Function.update s c true) =
      splitLevel Circ s + if circleOf s (p c) = circleOf s (q c) then 1 else 0 := by
  have hh : (univ.filter fun k => Function.update s c true k = true).card =
      (univ.filter fun k => s k = true).card + 1 := by
    rw [show (univ.filter fun k => Function.update s c true k = true) =
      insert c (univ.filter fun k => s k = true) by
        ext k
        by_cases hk : k = c
        · subst hk; simp
        · simp [hk], card_insert_of_notMem (by simp [hc])]
  have hms := hMS s _ c hc rfl
  unfold splitLevel
  rw [hh]
  split_ifs with he
  · have := Refines.sum_label (hms.split he) (hsurj _) (hsurj _) (fun _ => (1 : ℤ))
      (fun _ => (1 : ℤ)) fun _ _ _ => rfl
    simp only [Finset.sum_const, Finset.card_univ, mul_one, nsmul_eq_mul] at this
    omega
  · have := Refines.sum_label (hms.merge he) (hsurj _) (hsurj _) (fun _ => (1 : ℤ))
      (fun _ => (1 : ℤ)) fun _ _ _ => rfl
    simp only [Finset.sum_const, Finset.card_univ, mul_one, nsmul_eq_mul] at this
    omega

/-- Multiplying the comultiplication by `l` is the same as rescaling the states by powers of
`l`. -/
theorem mul_cubeIncidence_scale (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (m Δ : Bool → Bool → Bool → ℤ) (l : ℤ) (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    l ^ splitLevel Circ x.1 *
        cubeIncidence circleOf p q m (fun a b c => l * Δ a b c) x y =
      cubeIncidence circleOf p q m Δ x y * l ^ splitLevel Circ y.1 := by
  simp only [cubeIncidence, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h he
  · rw [show splitLevel Circ y.1 = splitLevel Circ x.1 + 1 by
      rw [h.2.1, splitLevel_update circleOf p q hsurj hMS x.1 c h.1, if_pos he], pow_succ]
    ring
  · rw [show splitLevel Circ y.1 = splitLevel Circ x.1 by
      rw [h.2.1, splitLevel_update circleOf p q hsurj hMS x.1 c h.1, if_neg he, add_zero]]
    ring
  · simp

/-- **The cube of the rank two system squares to zero** for `h = 2 a` and `t = l² - a²`. -/
theorem sum_cubeIncidence_mul_eq_zero (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {a l : ℤ} (hl : l ≠ 0) (m Δ : Bool → Bool → Bool → ℤ)
    (hm : ∀ u v w, m u v w = if u && v then (if w then 2 * a else l ^ 2 - a ^ 2)
      else if w = (u || v) then 1 else 0)
    (hΔ : ∀ u v w, Δ u v w = if u then (if v && w then 1 else if !v && !w then l ^ 2 - a ^ 2 else 0)
      else if v != w then 1 else if !v && !w then -(2 * a) else 0)
    (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, cubeIncidence circleOf p q m Δ x y * cubeIncidence circleOf p q m Δ y z = 0 := by
  classical
  let Δ' : Bool → Bool → Bool → ℤ := fun u v w => l * LeeCube.leeComul u v w
  let M : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
    Matrix.of fun x y => (cubeIncidence circleOf p q m Δ x y : ℚ)
  let M' : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
    Matrix.of fun x y => (cubeIncidence circleOf p q LeeCube.leeMul Δ' x y : ℚ)
  let T : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
    Matrix.of fun x y => (transfer (substitution a l) x y : ℚ)
  let T' : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
    Matrix.of fun x y => (transfer (substitutionAdj a l) x y : ℚ)
  let W : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
    Matrix.diagonal fun x => (l : ℚ) ^ splitLevel Circ x.1
  let L := LeeCube.leeMatrix circleOf p q
  have hl' : (l : ℚ) ≠ 0 := by exact_mod_cast hl
  have hW : W * M' = L * W := by
    ext x y
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have := mul_cubeIncidence_scale circleOf p q hsurj hMS LeeCube.leeMul LeeCube.leeComul l x y
    show (l : ℚ) ^ splitLevel Circ x.1 * (cubeIncidence circleOf p q LeeCube.leeMul Δ' x y : ℚ) =
      (cubeIncidence circleOf p q LeeCube.leeMul LeeCube.leeComul x y : ℚ) *
        (l : ℚ) ^ splitLevel Circ y.1
    exact_mod_cast this
  have hM' : W * (M' * M') = 0 := by
    rw [← Matrix.mul_assoc, hW, Matrix.mul_assoc, hW, ← Matrix.mul_assoc,
      LeeCube.leeMatrix_mul_self circleOf p q hsurj hMS, Matrix.zero_mul]
  have hM'0 : M' * M' = 0 := by
    ext x y
    have := congrFun (congrFun hM' x) y
    rw [Matrix.diagonal_mul, Matrix.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')
  have hMT : M * T = T * M' := by
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have := cubeIncidence_mul_transfer circleOf p q hsurj hMS (g := substitution a l) (m := m)
      (m' := LeeCube.leeMul) (Δ := Δ) (Δ' := Δ')
      (fun u v w => by
        simp only [hm, Fintype.sum_bool]
        cases u <;> cases v <;> cases w <;> simp [substitution, LeeCube.leeMul] <;> ring)
      (fun u v w => by
        simp only [hΔ, Fintype.sum_bool]
        cases u <;> cases v <;> cases w <;> simp [substitution, Δ', LeeCube.leeComul] <;> ring)
      x y
    show ∑ j, (cubeIncidence circleOf p q m Δ x j : ℚ) * (transfer (substitution a l) j y : ℚ) =
      ∑ j, (transfer (substitution a l) x j : ℚ) *
        (cubeIncidence circleOf p q LeeCube.leeMul Δ' j y : ℚ)
    exact_mod_cast this
  have hT : T * T' = Matrix.diagonal fun x : Σ s : Fin n → Bool, Circ s → Bool =>
      (l : ℚ) ^ Fintype.card (Circ x.1) := by
    ext x y
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have := sum_transfer_substitution_mul a l x y
    show ∑ j, (transfer (substitution a l) x j : ℚ) * (transfer (substitutionAdj a l) j y : ℚ) = _
    split_ifs with h
    · rw [if_pos h] at this
      exact_mod_cast this
    · rw [if_neg h] at this
      exact_mod_cast this
  have hMM : M * M * T = 0 := by
    rw [Matrix.mul_assoc, hMT, ← Matrix.mul_assoc, hMT, Matrix.mul_assoc, hM'0, Matrix.mul_zero]
  have h0 : (M * M) x z * (l : ℚ) ^ Fintype.card (Circ z.1) = 0 := by
    have : M * M * (T * T') = 0 := by rw [← Matrix.mul_assoc, hMM, Matrix.zero_mul]
    have := congrFun (congrFun this x) z
    rwa [hT, Matrix.mul_diagonal, Matrix.zero_apply] at this
  have h1 := (mul_eq_zero.1 h0).resolve_right (pow_ne_zero _ hl')
  rw [Matrix.mul_apply] at h1
  have h2 : ∑ y, (cubeIncidence circleOf p q m Δ x y : ℚ) *
      (cubeIncidence circleOf p q m Δ y z : ℚ) = 0 := h1
  exact_mod_cast h2

end RankTwo

end KhovanovB
