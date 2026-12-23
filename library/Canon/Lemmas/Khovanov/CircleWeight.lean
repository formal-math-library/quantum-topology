/-
Weights of circles in an abstract cube of resolutions, and the degree that they define.
-/
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Homology.HomogeneousPart
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Weights of circles in a cube of resolutions

Setting of `Canon.Lemmas.Khovanov.CubeDegree`: a cube of circles on a finite set of points `X`.
An integer weight on the points gives every circle the sum of the weights on it.  For a diagram
in the annulus the points are the arcs and the weight of an arc is the number of its meetings
with a cut from one boundary to the other, counted with signs in an orientation that agrees along
every smoothing; a circle then has weight `0` if it is trivial and `1` or `-1` if it is
essential.  Only the last property enters here, as the hypothesis that all weights of circles lie
in `{-1, 0, 1}`.

The degree `annularDeg` of a generator counts the circles of non-zero weight labelled `1` minus
those labelled `x`.  The operators `weightLower`, `weightRaise` change the label of one circle
from `1` to `x`, or back, with the weight of the circle as coefficient: for a diagram in the
annulus these are the operators `f` and `e` of the action of `sl₂`.  Matrices act on rows: the
entry at `x`, `y` is the coefficient of `y` in the image of `x`.

## Main results

* `KhovanovB.CircleWeight.biDeg_of_cubeIncidence_ne_zero`: for structure constants of Lee type
  an edge changes the pair of the degree and the annular degree by `(0, 0)`, `(0, -2)`, `(4, 0)`
  or `(4, 2)`.
* `KhovanovB.CircleWeight.homogeneous_weightLower`,
  `KhovanovB.CircleWeight.homogeneous_weightRaise`: the degrees of the two operators.
* `KhovanovB.CircleWeight.weightLower_add_weightRaise_comm`: their sum commutes with a
  differential of Lee type.
* `KhovanovB.CircleWeight.weightLower_mul_weightRaise_sub`: their commutator is the annular
  degree.
-/

namespace KhovanovB

namespace CircleWeight

open CubeCommutes CubeDegree HomogeneousPart Finset

section Local

variable {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]

/-- The weight of a circle: the sum of the weights of its points. -/
def circleWeight (f : X → A) (w : X → ℤ) (a : A) : ℤ :=
  ∑ x, if f x = a then w x else 0

/-- When two circles merge, the weight of the new circle is the sum of the two weights. -/
theorem circleWeight_merged {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q)
    (w : X → ℤ) :
    circleWeight ψ w (ψ p) = circleWeight φ w (φ p) + circleWeight φ w (φ q) := by
  unfold circleWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : φ x = φ p
  · rw [if_pos ((h.coarse_eq_iff x).2 (Or.inl h1)), if_pos h1,
      if_neg (fun h2 => h.1 (h1.symm.trans h2)), add_zero]
  · by_cases h2 : φ x = φ q
    · rw [if_pos ((h.coarse_eq_iff x).2 (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (fun h3 => ((h.coarse_eq_iff x).1 h3).elim h1 h2), if_neg h1, if_neg h2,
        add_zero]

/-- Away from the two circles that merge the weights of circles do not change. -/
theorem circleWeight_off {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q) (w : X → ℤ)
    {z : X} (hp : φ z ≠ φ p) (hq : φ z ≠ φ q) :
    circleWeight ψ w (ψ z) = circleWeight φ w (φ z) := by
  unfold circleWeight
  refine Finset.sum_congr rfl fun x _ => ?_
  refine if_congr ?_ rfl rfl
  rw [h.2.2 x z]
  constructor
  · rintro (h1 | ⟨-, h1⟩)
    · exact h1
    · exact (h1.elim hp hq).elim
  · exact Or.inl

/-- The value `1` or `-1` of a label. -/
def labelSign (b : Bool) : ℤ := if b then -1 else 1

/-- The three changes of degree along a merge, for a pair of weights of circles. -/
theorem merge_arith {e₁ e₂ : ℤ} (h₁ : |e₁| ≤ 1) (h₂ : |e₂| ≤ 1) (h₃ : |e₁ + e₂| ≤ 1)
    (a b : Bool) :
    (labelSign (xor a b) - labelSign a - labelSign b + 1,
      |e₁ + e₂| * labelSign (xor a b) - |e₁| * labelSign a - |e₂| * labelSign b) ∈
      ({(0, 0), (0, -2), (4, 0), (4, 2)} : Finset (ℤ × ℤ)) := by
  rw [abs_le] at h₁ h₂ h₃
  obtain ⟨h1, h1'⟩ := h₁
  obtain ⟨h2, h2'⟩ := h₂
  obtain ⟨h3, h3'⟩ := h₃
  interval_cases e₁ <;> interval_cases e₂ <;> simp at h3 h3' <;> cases a <;> cases b <;> decide

/-- The changes of degree along a split, for a pair of weights of circles. -/
theorem split_arith {e₁ e₂ : ℤ} (h₁ : |e₁| ≤ 1) (h₂ : |e₂| ≤ 1) (h₃ : |e₁ + e₂| ≤ 1)
    (a b c : Bool) (h : xor a (xor b c) = true) :
    (labelSign b + labelSign c - labelSign a + 1,
      |e₁| * labelSign b + |e₂| * labelSign c - |e₁ + e₂| * labelSign a) ∈
      ({(0, 0), (0, -2), (4, 0), (4, 2)} : Finset (ℤ × ℤ)) := by
  rw [abs_le] at h₁ h₂ h₃
  obtain ⟨h1, h1'⟩ := h₁
  obtain ⟨h2, h2'⟩ := h₂
  obtain ⟨h3, h3'⟩ := h₃
  interval_cases e₁ <;> interval_cases e₂ <;> simp at h3 h3' <;> cases a <;> cases b <;>
    cases c <;> simp at h <;> decide

end Local

section Global

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- The annular degree of a generator: the circles of non-zero weight labelled `1`, minus those
labelled `x`. -/
def annularDeg (circ : ∀ s, X → Circ s) (w : X → ℤ) (x : Σ s : Fin n → Bool, Circ s → Bool) :
    ℤ :=
  ∑ C : Circ x.1, |circleWeight (circ x.1) w C| * labelSign (x.2 C)

/-- The degree and the annular degree of a generator. -/
def biDeg (circ : ∀ s, X → Circ s) (w : X → ℤ) (x : Σ s : Fin n → Bool, Circ s → Bool) :
    ℤ × ℤ :=
  (qDegree x, annularDeg circ w x)

/-- A generator with the label of one circle replaced. -/
def setLabel (x : Σ s : Fin n → Bool, Circ s → Bool) (C : Circ x.1) (v : Bool) :
    Σ s : Fin n → Bool, Circ s → Bool :=
  ⟨x.1, Function.update x.2 C v⟩

/-- The operator that changes one label from `1` to `x`, with the weight of the circle as
coefficient. -/
def weightLower (circ : ∀ s, X → Circ s) (w : X → ℤ) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℤ :=
  Matrix.of fun x y => ∑ C : Circ x.1,
    if x.2 C = false ∧ y = setLabel x C true then circleWeight (circ x.1) w C else 0

/-- The operator that changes one label from `x` to `1`, with the weight of the circle as
coefficient. -/
def weightRaise (circ : ∀ s, X → Circ s) (w : X → ℤ) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℤ :=
  Matrix.of fun x y => ∑ C : Circ x.1,
    if x.2 C = true ∧ y = setLabel x C false then circleWeight (circ x.1) w C else 0

omit [Fintype X] in
/-- Replacing one label changes a sum of weighted labels by the difference at that circle. -/
theorem sum_labelSign_setLabel (x : Σ s : Fin n → Bool, Circ s → Bool) (C : Circ x.1) (v : Bool)
    (g : Circ x.1 → ℤ) :
    ∑ D : Circ x.1, g D * labelSign (Function.update x.2 C v D) =
      (∑ D : Circ x.1, g D * labelSign (x.2 D)) + g C * (labelSign v - labelSign (x.2 C)) := by
  rw [← Finset.add_sum_erase univ _ (mem_univ C),
    ← Finset.add_sum_erase univ (fun D => g D * labelSign (x.2 D)) (mem_univ C),
    Function.update_self,
    Finset.sum_congr rfl fun D hD => by rw [Function.update_of_ne (mem_erase.1 hD).1]]
  ring

/-- The two degrees of a generator with one label replaced. -/
theorem biDeg_setLabel (circ : ∀ s, X → Circ s) (w : X → ℤ)
    (x : Σ s : Fin n → Bool, Circ s → Bool) (C : Circ x.1) (v : Bool) :
    biDeg circ w (setLabel x C v) = biDeg circ w x + (labelSign v - labelSign (x.2 C),
      |circleWeight (circ x.1) w C| * (labelSign v - labelSign (x.2 C))) := by
  ext
  · show (∑ D : Circ x.1, labelSign (Function.update x.2 C v D)) + height x =
      ((∑ D : Circ x.1, labelSign (x.2 D)) + height x) + (labelSign v - labelSign (x.2 C))
    have h := sum_labelSign_setLabel x C v fun _ => 1
    simp only [one_mul] at h
    rw [h]
    ring
  · exact sum_labelSign_setLabel x C v fun D => |circleWeight (circ x.1) w D|

variable {circ : ∀ s, X → Circ s} {w : X → ℤ}

omit [∀ s, Fintype (Circ s)] in
/-- Weights bounded by one in absolute value are `1` or `-1` where they are not zero. -/
theorem abs_circleWeight_eq_one (hw : ∀ s C, |circleWeight (circ s) w C| ≤ 1)
    {s : Fin n → Bool} {C : Circ s} (h : circleWeight (circ s) w C ≠ 0) :
    |circleWeight (circ s) w C| = 1 := by
  have h1 := hw s C
  have h2 := abs_pos.2 h
  omega

/-- The lowering operator lowers both degrees by two. -/
theorem homogeneous_weightLower (hw : ∀ s C, |circleWeight (circ s) w C| ≤ 1) :
    Homogeneous (biDeg circ w) (-2, -2) (weightLower circ w) := by
  intro x y h
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hC
  obtain ⟨⟨h1, rfl⟩, h3⟩ := hC
  rw [biDeg_setLabel, abs_circleWeight_eq_one hw h3, h1]
  norm_num [labelSign]

/-- The raising operator raises both degrees by two. -/
theorem homogeneous_weightRaise (hw : ∀ s C, |circleWeight (circ s) w C| ≤ 1) :
    Homogeneous (biDeg circ w) (2, 2) (weightRaise circ w) := by
  intro x y h
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hC
  obtain ⟨⟨h1, rfl⟩, h3⟩ := hC
  rw [biDeg_setLabel, abs_circleWeight_eq_one hw h3, h1]
  norm_num [labelSign]

/-- **Degrees along an edge.**  For structure constants of Lee type an edge of the cube changes
the degree and the annular degree by `(0, 0)`, `(0, -2)`, `(4, 0)` or `(4, 2)`. -/
theorem biDeg_of_cubeIncidence_ne_zero (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circ s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circ s) (circ s') (p c) (q c))
    (hw : ∀ s C, |circleWeight (circ s) w C| ≤ 1)
    {m Δ : Bool → Bool → Bool → ℤ} (hm : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    {x y : Σ s : Fin n → Bool, Circ s → Bool} (h : cubeIncidence circ p q m Δ x y ≠ 0) :
    biDeg circ w y - biDeg circ w x ∈
      ({(0, 0), (0, -2), (4, 0), (4, 2)} : Finset (ℤ × ℤ)) := by
  obtain ⟨c, hc, hy, hoff, hcoef⟩ := exists_of_cubeIncidence_ne_zero circ p q m Δ h
  have hh := height_of_update hc hy
  have hms := hMS x.1 y.1 c hc hy
  let ε : ∀ s, Circ s → ℤ := fun s C => circleWeight (circ s) w C
  by_cases hPQ : circ x.1 (p c) = circ x.1 (q c)
  · rw [if_pos hPQ] at hcoef
    have hr := hms.split hPQ
    have hz : ∀ z, circ y.1 z ≠ circ y.1 (p c) → circ y.1 z ≠ circ y.1 (q c) →
        x.2 (circ x.1 z) = y.2 (circ y.1 z) := by
      intro z h1 h2
      have h3 : circ x.1 z ≠ circ x.1 (p c) := fun h3 => ((hr.coarse_eq_iff z).1 h3).elim h1 h2
      exact (hoff z h3 (hPQ ▸ h3)).symm
    have hq := Refines.sum_label hr (hsurj y.1) (hsurj x.1) (fun C => labelSign (y.2 C))
      (fun C => labelSign (x.2 C)) fun z h1 h2 => by rw [hz z h1 h2]
    have hk := Refines.sum_label hr (hsurj y.1) (hsurj x.1)
      (fun C => |ε _ C| * labelSign (y.2 C)) (fun C => |ε _ C| * labelSign (x.2 C))
      fun z h1 h2 => by
        show |circleWeight _ w _| * _ = |circleWeight _ w _| * _
        rw [hz z h1 h2, circleWeight_off hr w h1 h2]
    have hsum := circleWeight_merged hr w
    have key := split_arith (hw y.1 (circ y.1 (p c))) (hw y.1 (circ y.1 (q c)))
      (hsum ▸ hw x.1 (circ x.1 (p c))) (x.2 (circ x.1 (p c))) (y.2 (circ y.1 (p c)))
      (y.2 (circ y.1 (q c))) (hΔ _ _ _ hcoef)
    rw [← hsum] at key
    convert key using 1
    ext
    · show (∑ D, labelSign (y.2 D)) + height y - ((∑ D, labelSign (x.2 D)) + height x) = _
      rw [hh]
      dsimp only at hq ⊢
      linear_combination -hq
    · show (∑ D, |ε _ D| * labelSign (y.2 D)) - (∑ D, |ε _ D| * labelSign (x.2 D)) = _
      dsimp only [ε] at hk ⊢
      linear_combination -hk
  · rw [if_neg hPQ] at hcoef
    have hr := hms.merge hPQ
    have hq := Refines.sum_label hr (hsurj x.1) (hsurj y.1) (fun C => labelSign (x.2 C))
      (fun C => labelSign (y.2 C)) fun z h1 h2 => by rw [hoff z h1 h2]
    have hk := Refines.sum_label hr (hsurj x.1) (hsurj y.1)
      (fun C => |ε _ C| * labelSign (x.2 C)) (fun C => |ε _ C| * labelSign (y.2 C))
      fun z h1 h2 => by
        show |circleWeight _ w _| * _ = |circleWeight _ w _| * _
        rw [hoff z h1 h2, circleWeight_off hr w h1 h2]
    have hsum := circleWeight_merged hr w
    have key := merge_arith (hw x.1 (circ x.1 (p c))) (hw x.1 (circ x.1 (q c)))
      (hsum ▸ hw y.1 (circ y.1 (p c))) (x.2 (circ x.1 (p c))) (x.2 (circ x.1 (q c)))
    rw [← hsum, ← hm _ _ _ hcoef] at key
    convert key using 1
    ext
    · show (∑ D, labelSign (y.2 D)) + height y - ((∑ D, labelSign (x.2 D)) + height x) = _
      rw [hh]
      dsimp only at hq ⊢
      linear_combination hq
    · show (∑ D, |ε _ D| * labelSign (y.2 D)) - (∑ D, |ε _ D| * labelSign (x.2 D)) = _
      dsimp only [ε] at hk ⊢
      linear_combination hk

/-- The sum of the lowering and the raising operator changes the label of one circle, with the
weight of the circle as coefficient. -/
theorem weightLower_add_weightRaise_apply (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    (weightLower circ w + weightRaise circ w) x y = ∑ pt : X,
      w pt * if CubeDegree.flip circ pt x = y then 1 else 0 := by
  show (∑ C : Circ x.1, if x.2 C = false ∧ y = setLabel x C true then
      circleWeight (circ x.1) w C else 0) +
    (∑ C : Circ x.1, if x.2 C = true ∧ y = setLabel x C false then
      circleWeight (circ x.1) w C else 0) = _
  rw [← Finset.sum_add_distrib,
    ← Finset.sum_fiberwise univ (circ x.1) fun pt => w pt *
      if CubeDegree.flip circ pt x = y then 1 else 0]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.sum_filter]
  have e : ∀ pt, (if circ x.1 pt = C then w pt * (if CubeDegree.flip circ pt x = y then 1 else 0)
      else 0) = if y = setLabel x C (!x.2 C) then (if circ x.1 pt = C then w pt else 0) else 0 := by
    intro pt
    by_cases hpt : circ x.1 pt = C
    · subst hpt
      simp only [if_true]
      by_cases hy : y = setLabel x (circ x.1 pt) (!x.2 (circ x.1 pt))
      · rw [if_pos hy, if_pos (show CubeDegree.flip circ pt x = y from hy.symm), mul_one]
      · rw [if_neg hy, if_neg (show ¬ CubeDegree.flip circ pt x = y from fun h => hy h.symm),
          mul_zero]
    · simp [hpt]
  rw [Finset.sum_congr rfl fun pt _ => e pt]
  cases hC : x.2 C
  · by_cases hy : y = setLabel x C true
    · simp [hy, circleWeight]
    · simp [hy]
  · by_cases hy : y = setLabel x C false
    · simp [hy, circleWeight]
    · simp [hy]

/-- **Commutation with a differential of Lee type.**  The sum of the lowering and the raising
operator is a weighted sum of label changes at points, so it commutes with the incidence matrix
of structure constants that these changes leave unchanged. -/
theorem weightLower_add_weightRaise_comm (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circ s) (circ s') (p c) (q c))
    {m Δ : Bool → Bool → Bool → ℤ}
    (hm1 : ∀ a b c, m (!a) b (!c) = m a b c) (hm2 : ∀ a b c, m a (!b) (!c) = m a b c)
    (hΔ1 : ∀ a b c, Δ (!a) (!b) c = Δ a b c) (hΔ2 : ∀ a b c, Δ (!a) b (!c) = Δ a b c)
    (L : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℤ)
    (hL : ∀ x y, L x y = cubeIncidence circ p q m Δ x y) :
    (weightLower circ w + weightRaise circ w) * L =
      L * (weightLower circ w + weightRaise circ w) := by
  ext x z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [weightLower_add_weightRaise_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pt _ => ?_
  have e1 : ∀ y, (CubeDegree.flip circ pt y = z) ↔ y = CubeDegree.flip circ pt z := fun y => by
    constructor
    · rintro rfl
      exact (CubeDegree.flip_flip circ pt y).symm
    · rintro rfl
      exact CubeDegree.flip_flip circ pt z
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, e1, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hL, hL, mul_comm (cubeIncidence circ p q m Δ x (CubeDegree.flip circ pt z))]
  congr 1
  rw [← cubeIncidence_flip circ p q hMS m Δ hm1 hm2 hΔ1 hΔ2 pt x (CubeDegree.flip circ pt z),
    CubeDegree.flip_flip]

/-- **The commutator of the two operators.**  Lowering and then raising, minus raising and then
lowering, multiplies a generator by its annular degree. -/
theorem weightLower_mul_weightRaise_sub (hw : ∀ s C, |circleWeight (circ s) w C| ≤ 1) :
    weightLower circ w * weightRaise circ w - weightRaise circ w * weightLower circ w =
      Matrix.diagonal fun x => annularDeg circ w x := by
  have hmul : ∀ (u v : Bool) (x z : Σ s : Fin n → Bool, Circ s → Bool),
      (∑ y, (∑ C : Circ x.1,
          if x.2 C = u ∧ y = setLabel x C (!u) then circleWeight (circ x.1) w C else 0) *
        (∑ C : Circ y.1,
          if y.2 C = v ∧ z = setLabel y C (!v) then circleWeight (circ y.1) w C else 0)) =
      ∑ C : Circ x.1, ∑ C' : Circ x.1,
        if x.2 C = u ∧ Function.update x.2 C (!u) C' = v ∧
            z = ⟨x.1, Function.update (Function.update x.2 C (!u)) C' (!v)⟩ then
          circleWeight (circ x.1) w C * circleWeight (circ x.1) w C' else 0 := by
    intro u v x z
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    simp only [ite_mul, zero_mul]
    by_cases hC : x.2 C = u
    · simp only [hC, true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C' _ => ?_
      rw [mul_ite, mul_zero]
      rfl
    · simp [hC]
  have hL : ∀ x y, weightLower circ w x y = ∑ C : Circ x.1,
      if x.2 C = false ∧ y = setLabel x C (!false) then circleWeight (circ x.1) w C else 0 :=
    fun _ _ => rfl
  have hR : ∀ x y, weightRaise circ w x y = ∑ C : Circ x.1,
      if x.2 C = true ∧ y = setLabel x C (!true) then circleWeight (circ x.1) w C else 0 :=
    fun _ _ => rfl
  ext x z
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [hL, hR]
  rw [hmul, hmul, Finset.sum_comm (γ := Circ x.1) (s := univ) (t := univ)
    (f := fun C C' => if x.2 C = true ∧ Function.update x.2 C (!true) C' = false ∧
      z = ⟨x.1, Function.update (Function.update x.2 C (!true)) C' (!false)⟩ then
      circleWeight (circ x.1) w C * circleWeight (circ x.1) w C' else 0),
    ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  -- only the two changes at one circle are left
  have hterm : ∀ C C' : Circ x.1,
      ((if x.2 C = false ∧ Function.update x.2 C (!false) C' = true ∧
          z = ⟨x.1, Function.update (Function.update x.2 C (!false)) C' (!true)⟩ then
          circleWeight (circ x.1) w C * circleWeight (circ x.1) w C' else 0) -
        if x.2 C' = true ∧ Function.update x.2 C' (!true) C = false ∧
          z = ⟨x.1, Function.update (Function.update x.2 C' (!true)) C (!false)⟩ then
          circleWeight (circ x.1) w C' * circleWeight (circ x.1) w C else 0) =
      if C' = C then (if z = x then |circleWeight (circ x.1) w C| * labelSign (x.2 C) else 0)
      else 0 := by
    intro C C'
    by_cases h : C' = C
    · subst h
      have hsq : circleWeight (circ x.1) w C' * circleWeight (circ x.1) w C' =
          |circleWeight (circ x.1) w C'| := by
        have := hw x.1 C'
        rw [abs_le] at this
        obtain ⟨h1, h2⟩ := this
        interval_cases circleWeight (circ x.1) w C' <;> rfl
      rw [if_pos rfl, hsq]
      cases hC : x.2 C' with
      | false =>
        simp [labelSign, ← hC, Function.update_eq_self]
        simp [hC]
      | true =>
        simp [labelSign, ← hC, Function.update_eq_self]
        simp [hC]
        split_ifs <;> simp
    · rw [if_neg h, Function.update_of_ne h, Function.update_of_ne (Ne.symm h),
        Function.update_comm h, mul_comm (circleWeight (circ x.1) w C')]
      rw [sub_eq_zero]
      exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩ rfl rfl
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hxz : z = x
  · subst hxz
    simp [annularDeg]
  · rw [Matrix.diagonal_apply_ne _ (Ne.symm hxz)]
    exact Finset.sum_eq_zero fun C _ => if_neg hxz

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- The degree along a merge, for labels that agree away from it. -/
theorem qDegree_of_merge {x y : Σ s : Fin n → Bool, Circ s → Bool} {c : Fin n} {p q : X}
    (hsx : Function.Surjective (circ x.1)) (hsy : Function.Surjective (circ y.1))
    (hc : x.1 c = false) (hy : y.1 = Function.update x.1 c true)
    (hr : Refines (circ x.1) (circ y.1) p q)
    (hag : ∀ z, circ x.1 z ≠ circ x.1 p → circ x.1 z ≠ circ x.1 q →
      y.2 (circ y.1 z) = x.2 (circ x.1 z)) :
    qDegree y + labelSign (x.2 (circ x.1 p)) + labelSign (x.2 (circ x.1 q)) =
      qDegree x + labelSign (y.2 (circ y.1 p)) + 1 := by
  have hq := Refines.sum_label hr hsx hsy (fun C => labelSign (x.2 C))
    (fun C => labelSign (y.2 C)) fun z h1 h2 => by rw [hag z h1 h2]
  show (∑ D, labelSign (y.2 D)) + height y + _ + _ = (∑ D, labelSign (x.2 D)) + height x + _ + 1
  rw [height_of_update hc hy]
  linear_combination hq

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- The degree along a split, for labels that agree away from it. -/
theorem qDegree_of_split {x y : Σ s : Fin n → Bool, Circ s → Bool} {c : Fin n} {p q : X}
    (hsx : Function.Surjective (circ x.1)) (hsy : Function.Surjective (circ y.1))
    (hc : x.1 c = false) (hy : y.1 = Function.update x.1 c true)
    (hr : Refines (circ y.1) (circ x.1) p q)
    (hag : ∀ z, circ x.1 z ≠ circ x.1 p → circ x.1 z ≠ circ x.1 q →
      y.2 (circ y.1 z) = x.2 (circ x.1 z)) :
    qDegree y + labelSign (x.2 (circ x.1 p)) =
      qDegree x + labelSign (y.2 (circ y.1 p)) + labelSign (y.2 (circ y.1 q)) + 1 := by
  have hq := Refines.sum_label hr hsy hsx (fun C => labelSign (y.2 C))
    (fun C => labelSign (x.2 C)) fun z h1 h2 => by
      have h3 : circ x.1 z ≠ circ x.1 p := fun h3 => ((hr.coarse_eq_iff z).1 h3).elim h1 h2
      rw [hag z h3 (hr.2.1 ▸ h3)]
  show (∑ D, labelSign (y.2 D)) + height y + _ = (∑ D, labelSign (x.2 D)) + height x + _ + _ + 1
  rw [height_of_update hc hy]
  linear_combination -hq

/-- **Khovanov's differential inside Lee's.**  Khovanov's incidence numbers are the part of the
incidence numbers of Lee's structure constants that preserves the degree. -/
theorem cubeIncidence_mulCoeff_eq (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circ s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circ s) (circ s') (p c) (q c))
    {m Δ : Bool → Bool → Bool → ℤ} (hm : ∀ a b c, m a b c = if c = xor a b then 1 else 0)
    (hΔ : ∀ a b c, Δ a b c = if xor b c = !a then 1 else 0)
    (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    cubeIncidence circ p q mulCoeff comulCoeff x y =
      if qDegree y = qDegree x then cubeIncidence circ p q m Δ x y else 0 := by
  rw [cubeIncidence_eq, cubeIncidence_eq,
    show ∀ (P : Prop) [Decidable P] (f : Fin n → ℤ), (if P then ∑ c, f c else 0) =
      ∑ c, if P then f c else 0 from fun P _ f => by split_ifs <;> simp]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold edgeEntry
  by_cases h1 : x.1 c = false ∧ y.1 = Function.update x.1 c true
  · rw [if_pos h1, if_pos h1]
    unfold edgeCoeff
    by_cases hag : ∀ z, circ x.1 z ≠ circ x.1 (p c) → circ x.1 z ≠ circ x.1 (q c) →
        y.2 (circ y.1 z) = x.2 (circ x.1 z)
    · rw [if_pos hag, if_pos hag]
      by_cases hpq : circ x.1 (p c) = circ x.1 (q c)
      · have e := qDegree_of_split (hsurj _) (hsurj _) h1.1 h1.2
          ((hMS x.1 y.1 c h1.1 h1.2).split hpq) hag
        rw [if_pos hpq, if_pos hpq, hΔ]
        revert e
        generalize qDegree y = u
        generalize qDegree x = v
        cases x.2 (circ x.1 (p c)) <;> cases y.2 (circ y.1 (p c)) <;>
          cases y.2 (circ y.1 (q c)) <;> intro e <;> norm_num [labelSign] at e <;>
          simp [comulCoeff] <;> omega
      · have e := qDegree_of_merge (hsurj _) (hsurj _) h1.1 h1.2
          ((hMS x.1 y.1 c h1.1 h1.2).merge hpq) hag
        rw [if_neg hpq, if_neg hpq, hm]
        revert e
        generalize qDegree y = u
        generalize qDegree x = v
        cases x.2 (circ x.1 (p c)) <;> cases x.2 (circ x.1 (q c)) <;>
          cases y.2 (circ y.1 (p c)) <;> intro e <;> norm_num [labelSign] at e <;>
          simp [mulCoeff] <;> omega
    · rw [if_neg hag, if_neg hag]
      simp
  · rw [if_neg h1, if_neg h1]
    simp

end Global

end CircleWeight

end KhovanovB
