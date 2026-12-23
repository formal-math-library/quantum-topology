/-
The corner form of a link diagram and its signature.
-/
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Goeritz.Signature

/-!
# The corner form of a link diagram

Every dart `d` of a diagram code `D : Diagram.PD` marks a corner of a face at its crossing, and
the two corners `d` and `D.opp d` lie across the crossing from each other.  A real function on the
darts that is constant around every face is a function on the faces; on these functions we
consider the quadratic form
`x ↦ ∑ d, w d * (x d - x (D.opp d)) ^ 2`, where the weight `w d` is `-1` at the corners that lie
between an over dart and the dart before it, and `1` at the others.  For a checkerboard colouring
the form is the sum of the Goeritz forms of the two colours, one of them with the opposite sign.

The file sets up the form, its signature `Goeritz.cornerSig`, and the general tools used to compare
the forms of two diagrams: sums over the darts split along an embedding, functions that the form
does not see, and the restriction of invariant functions to a set on which a permutation induces
its first-return map.
-/

open QuadraticMap Module

namespace Goeritz

section Abstract

variable {H : Type*}

/-- The real functions on `H` that are invariant under a map `F`. -/
def invSpace (F : H → H) : Submodule ℝ (H → ℝ) where
  carrier := {x | ∀ d, x (F d) = x d}
  add_mem' := by
    intro x y hx hy d
    change x (F d) + y (F d) = x d + y d
    rw [hx d, hy d]
  zero_mem' := fun _ => rfl
  smul_mem' := by
    intro c x hx d
    change c • x (F d) = c • x d
    rw [hx d]

/-- An invariant function is invariant under the iterates of the map. -/
theorem apply_iterate_of_mem_invSpace {F : H → H} {x : H → ℝ} (hx : x ∈ invSpace F) (k : ℕ)
    (d : H) : x (F^[k] d) = x d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, hx d]

/-- The difference of the values of a function at `d` and at `o d`, as a linear form. -/
def diffForm (o : H → H) (d : H) : (H → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj d : (H → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (o d)

/-- The value of `diffForm`. -/
theorem diffForm_apply (o : H → H) (d : H) (x : H → ℝ) : diffForm o d x = x d - x (o d) :=
  rfl

variable [Fintype H]

/-- The weighted sum of the squares of the differences `x d - x (o d)`, as a quadratic form on
the real functions on `H`. -/
noncomputable def sqForm (o : H → H) (w : H → ℝ) : QuadraticForm ℝ (H → ℝ) :=
  ∑ d, w d • linMulLin (diffForm o d) (diffForm o d)

/-- The value of `sqForm`. -/
theorem sqForm_apply (o : H → H) (w : H → ℝ) (x : H → ℝ) :
    sqForm o w x = ∑ d, w d * (x d - x (o d)) ^ 2 := by
  unfold sqForm
  rw [sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_apply, linMulLin_apply, diffForm_apply, smul_eq_mul, pow_two]

/-- A sum over a finite type split along an injective map: the sum over the range and the sum
over the complement of the range. -/
theorem sum_eq_sum_range_add {L : Type*} [Fintype L] [DecidableEq H] (τ : L → H)
    (hτ : Function.Injective τ) (f : H → ℝ) :
    ∑ d, f d = ∑ p, f (τ p) + ∑ d, if d ∈ Set.range τ then 0 else f d := by
  classical
  have h1 : ∑ p, f (τ p) = ∑ d, if d ∈ Set.range τ then f d else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_image (s := Finset.univ) (g := τ) (f := f)
      (fun a _ b _ h => hτ h)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp [Set.mem_range]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split <;> simp

end Abstract

section Return

variable {α β : Type*}

/-- Let `ψ` be the first-return map of a permutation `φ` of a finite type to the range of an
injective map `ι`.  If two points of the range lie on one cycle of `φ`, they lie on one cycle of
`ψ`. -/
theorem sameCycle_of_firstReturn [Finite α] {φ : Equiv.Perm α} {ψ : Equiv.Perm β} {ι : β → α}
    (hι : Function.Injective ι)
    (h : ∀ b, ∃ k, ι (ψ b) = (φ ^ (k + 1)) (ι b) ∧
      ∀ j, 1 ≤ j → j ≤ k → (φ ^ j) (ι b) ∉ Set.range ι)
    {b b' : β} (hbb : φ.SameCycle (ι b) (ι b')) : ψ.SameCycle b b' := by
  obtain ⟨m, hm⟩ := hbb.exists_nat_pow_eq
  clear hbb
  induction m using Nat.strong_induction_on generalizing b with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : b = b' := hι (by simpa using hm)
      rw [this]
    · obtain ⟨k, hk, hkT⟩ := h b
      by_cases hkm : k + 1 ≤ m
      · have h1 : (φ ^ (m - (k + 1))) (ι (ψ b)) = ι b' := by
          rw [hk, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkm]
          exact hm
        have h2 : ψ.SameCycle (ψ b) b' := ih (m - (k + 1)) (by omega) h1
        exact Equiv.Perm.sameCycle_apply_left.1 h2
      · exact absurd ⟨b', hm.symm⟩ (hkT m hpos (by omega))

/-- Let `ψ` be the first-return map of a permutation `φ` of a finite type to the range of an
injective map `ι`.  Every function invariant under `φ` restricts to a function invariant under
`ψ`. -/
theorem comp_mem_invSpace_of_firstReturn {φ : Equiv.Perm α} {ψ : Equiv.Perm β} {ι : β → α}
    (h : ∀ b, ∃ k, ι (ψ b) = (φ ^ (k + 1)) (ι b) ∧
      ∀ j, 1 ≤ j → j ≤ k → (φ ^ j) (ι b) ∉ Set.range ι)
    {x : α → ℝ} (hx : x ∈ invSpace φ) : x ∘ ι ∈ invSpace ψ := by
  intro b
  obtain ⟨k, hk, -⟩ := h b
  change x (ι (ψ b)) = x (ι b)
  rw [hk]
  have := apply_iterate_of_mem_invSpace hx (k + 1) (ι b)
  rwa [← Equiv.Perm.coe_pow] at this

/-- Let `ψ` be the first-return map of a permutation `φ` of a finite type to the range of an
injective map `ι`.  Every function invariant under `ψ` is the restriction of a function invariant
under `φ`. -/
theorem exists_mem_invSpace_of_firstReturn [Finite α] {φ : Equiv.Perm α} {ψ : Equiv.Perm β}
    {ι : β → α} (hι : Function.Injective ι)
    (h : ∀ b, ∃ k, ι (ψ b) = (φ ^ (k + 1)) (ι b) ∧
      ∀ j, 1 ≤ j → j ≤ k → (φ ^ j) (ι b) ∉ Set.range ι)
    {y : β → ℝ} (hy : y ∈ invSpace ψ) : ∃ x ∈ invSpace φ, x ∘ ι = y := by
  classical
  have hcyc : ∀ b b', ψ.SameCycle b b' → y b = y b' := by
    intro b b' hbb
    obtain ⟨i, rfl⟩ := hbb
    have key : ∀ n : ℕ, ∀ c, y ((ψ ^ n) c) = y c := by
      intro n c
      have := apply_iterate_of_mem_invSpace hy n c
      rwa [← Equiv.Perm.coe_pow] at this
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, key]
    · have := key n ((ψ ^ (-(n : ℤ))) b)
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        Equiv.Perm.one_apply] at this
      exact this
  let x : α → ℝ := fun a => if hex : ∃ b, φ.SameCycle (ι b) a then y hex.choose else 0
  have hxι : ∀ b, x (ι b) = y b := by
    intro b
    have hex : ∃ b', φ.SameCycle (ι b') (ι b) := ⟨b, Equiv.Perm.SameCycle.refl _ _⟩
    change (if hex : ∃ b', φ.SameCycle (ι b') (ι b) then y hex.choose else 0) = y b
    rw [dif_pos hex]
    exact hcyc _ _ (sameCycle_of_firstReturn hι h hex.choose_spec)
  refine ⟨x, ?_, funext hxι⟩
  intro a
  by_cases hex : ∃ b, φ.SameCycle (ι b) a
  · obtain ⟨b, hb⟩ := hex
    have h1 : x a = y b := by
      have hex' : ∃ b, φ.SameCycle (ι b) a := ⟨b, hb⟩
      change (if hex : ∃ b, φ.SameCycle (ι b) a then y hex.choose else 0) = y b
      rw [dif_pos hex']
      exact hcyc _ _ (sameCycle_of_firstReturn hι h (hex'.choose_spec.trans hb.symm))
    have hb' : φ.SameCycle (ι b) (φ a) := Equiv.Perm.sameCycle_apply_right.2 hb
    have h2 : x (φ a) = y b := by
      have hex' : ∃ b, φ.SameCycle (ι b) (φ a) := ⟨b, hb'⟩
      change (if hex : ∃ b, φ.SameCycle (ι b) (φ a) then y hex.choose else 0) = y b
      rw [dif_pos hex']
      exact hcyc _ _ (sameCycle_of_firstReturn hι h (hex'.choose_spec.trans hb'.symm))
    rw [h1, h2]
  · have hex' : ¬ ∃ b, φ.SameCycle (ι b) (φ a) := by
      rintro ⟨b, hb⟩
      exact hex ⟨b, Equiv.Perm.sameCycle_apply_right.1 hb⟩
    change (if hex : ∃ b, φ.SameCycle (ι b) (φ a) then y hex.choose else 0) =
      if hex : ∃ b, φ.SameCycle (ι b) a then y hex.choose else 0
    rw [dif_neg hex, dif_neg hex']

end Return

open Diagram

/-- The weight of the corner marked by a dart: `-1` if the dart lies on the over strand, `1` if
it lies on the under strand. -/
def wt (D : PD) (d : D.Dart) : ℝ := if D.isOver d then -1 else 1

/-- The real functions on the darts of a diagram that are constant around every face. -/
def faceSpace (D : PD) : Submodule ℝ (D.Dart → ℝ) := invSpace fun d => D.rot (D.edge d)

/-- The corner form of a diagram: the sum over all corners of the weighted squares of the
differences of the values at a corner and at the corner across the crossing. -/
noncomputable def cornerForm (D : PD) : QuadraticForm ℝ (D.Dart → ℝ) := sqForm D.opp (wt D)

/-- The signature of the corner form on the functions that are constant around every face. -/
noncomputable def cornerSig (D : PD) : ℤ := sig ((cornerForm D).restrict (faceSpace D))

/-- Membership in the face space unfolded. -/
theorem mem_faceSpace {D : PD} {x : D.Dart → ℝ} :
    x ∈ faceSpace D ↔ ∀ d, x (D.rot (D.edge d)) = x d :=
  Iff.rfl

/-- The value of the corner form. -/
theorem cornerForm_apply (D : PD) (x : D.Dart → ℝ) :
    cornerForm D x = ∑ d, wt D d * (x d - x (D.opp d)) ^ 2 :=
  sqForm_apply _ _ _

/-- The weights of the two corners next to each other at a crossing are opposite. -/
theorem wt_rot (D : PD) (d : D.Dart) : wt D (D.rot d) = -wt D d := by
  obtain ⟨c, i⟩ := d
  unfold wt
  change (if D.isOver (c, i + 1) then (-1 : ℝ) else 1) = _
  rw [D.isOver_rot c i]
  cases D.isOver (c, i) <;> simp

/-- The weights of the two corners across a crossing are equal. -/
theorem wt_opp (D : PD) (d : D.Dart) : wt D (D.opp d) = wt D d := by
  rw [← D.rot_rot, wt_rot, wt_rot, neg_neg]

end Goeritz
