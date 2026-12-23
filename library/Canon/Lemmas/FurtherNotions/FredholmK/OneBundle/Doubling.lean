import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Two complementary isometries in a star ring

Two isometries with complementary ranges make two elements of a star ring into one, their block sum.
A unitary element and its inverse have a block sum that a path of unitary elements joins to one, and
a unitary element that occurs infinitely often can be removed from a block sum along such a path.

## Main definitions

* `FurtherNotions.IsDoubling`: two complementary isometries.
* `FurtherNotions.diag`: the block sum of two elements.
* `FurtherNotions.whitehead`: the path to the block sum of a unitary element and its inverse.
* `FurtherNotions.swindle`: the path to the block sum of a unitary element and one.
-/

noncomputable section

namespace FurtherNotions

section Ring

variable {A : Type*} [Ring A]

/-- A relation multiplied by a further factor. -/
lemma mul_mul_eq {a b c : A} (h : a * b = c) (x : A) : a * (b * x) = c * x := by
  rw [← h, mul_assoc]

variable [StarRing A]

/-- Two isometries whose ranges are complementary. -/
structure IsDoubling (s t : A) : Prop where
  /-- The first is isometric. -/
  star_mul_left : star s * s = 1
  /-- The second is isometric. -/
  star_mul_right : star t * t = 1
  /-- The ranges are complementary. -/
  add_eq : s * star s + t * star t = 1

/-- The block sum of two elements. -/
def diag (s t a b : A) : A := s * a * star s + t * b * star t

variable {s t a b c d x y : A}

lemma diag_add : diag s t a b + t * c * star t = diag s t a (b + c) := by
  rw [diag, diag, mul_add, add_mul, add_assoc]

lemma map_diag {B : Type*} [Ring B] [StarRing B] (f : A →+* B)
    (hf : ∀ a, f (star a) = star (f a)) : f (diag s t a b) = diag (f s) (f t) (f a) (f b) := by
  simp only [diag, map_add, map_mul, hf]

lemma star_diag : star (diag s t a b) = diag s t (star a) (star b) := by
  simp [diag, mul_assoc]

namespace IsDoubling

variable (h : IsDoubling s t)

include h

lemma map {B : Type*} [Ring B] [StarRing B] (f : A →+* B) (hf : ∀ a, f (star a) = star (f a)) :
    IsDoubling (f s) (f t) where
  star_mul_left := by rw [← hf, ← map_mul, h.star_mul_left, map_one]
  star_mul_right := by rw [← hf, ← map_mul, h.star_mul_right, map_one]
  add_eq := by rw [← hf, ← hf, ← map_mul, ← map_mul, ← map_add, h.add_eq, map_one]

lemma star_left_mul_right : star s * t = 0 := by
  have e := congrArg (star s * · * t) h.add_eq
  simpa [mul_add, add_mul, mul_assoc, mul_mul_eq h.star_mul_left, h.star_mul_right] using e

lemma star_right_mul_left : star t * s = 0 := by
  simpa using congrArg star h.star_left_mul_right

/-- Block sums multiply in each summand. -/
lemma diag_mul : diag s t a b * diag s t c d = diag s t (a * c) (b * d) := by
  simp only [diag, mul_add, add_mul, mul_assoc, mul_mul_eq h.star_mul_left,
    mul_mul_eq h.star_mul_right, mul_mul_eq h.star_left_mul_right,
    mul_mul_eq h.star_right_mul_left, one_mul, zero_mul, mul_zero, add_zero, zero_add]

/-- A block sum on the second summand. -/
lemma diag_mul_right : diag s t a b * t = t * b := by
  rw [diag, add_mul, mul_assoc, h.star_left_mul_right, mul_zero, zero_add, mul_assoc,
    h.star_mul_right, mul_one]

/-- A block sum on the first summand. -/
lemma star_left_mul_diag : star s * diag s t a b = a * star s := by
  rw [diag, mul_add, ← mul_assoc, ← mul_assoc, h.star_mul_left, one_mul, ← mul_assoc, ← mul_assoc,
    h.star_left_mul_right, zero_mul, zero_mul, add_zero]

lemma star_right_mul_diag : star t * diag s t a b = b * star t := by
  rw [diag, mul_add, ← mul_assoc, ← mul_assoc, h.star_right_mul_left, zero_mul, zero_mul, zero_add,
    ← mul_assoc, ← mul_assoc, h.star_mul_right, one_mul]

lemma diag_one : diag s t 1 1 = 1 := by rw [diag, mul_one, mul_one, h.add_eq]

/-- The block sum of unitary elements is unitary. -/
lemma diag_mem_unitary (ha : a ∈ unitary A) (hb : b ∈ unitary A) :
    diag s t a b ∈ unitary A := by
  rw [Unitary.mem_iff] at ha hb ⊢
  rw [star_diag, h.diag_mul, h.diag_mul, ha.1, hb.1, ha.2, hb.2, h.diag_one]
  exact ⟨rfl, rfl⟩

/-- The unitary element that takes one pair of isometries to another. -/
lemma change_mem_unitary (h' : IsDoubling x y) : x * star s + y * star t ∈ unitary A := by
  rw [Unitary.mem_iff]
  constructor
  · simp only [star_add, star_mul, star_star, mul_add, add_mul, mul_assoc,
      mul_mul_eq h'.star_mul_left, mul_mul_eq h'.star_mul_right, mul_mul_eq h'.star_left_mul_right,
      mul_mul_eq h'.star_right_mul_left, one_mul, zero_mul, mul_zero, add_zero, zero_add, h.add_eq]
  · simp only [star_add, star_mul, star_star, mul_add, add_mul, mul_assoc,
      mul_mul_eq h.star_mul_left, mul_mul_eq h.star_mul_right, mul_mul_eq h.star_left_mul_right,
      mul_mul_eq h.star_right_mul_left, one_mul, zero_mul, mul_zero, add_zero, zero_add, h'.add_eq]

/-- It takes one block sum to the other. -/
lemma change_conj : (x * star s + y * star t) * diag s t a b * star (x * star s + y * star t) =
    diag x y a b := by
  simp only [diag, star_add, star_mul, star_star, mul_add, add_mul, mul_assoc,
    mul_mul_eq h.star_mul_left, mul_mul_eq h.star_mul_right, mul_mul_eq h.star_left_mul_right,
    mul_mul_eq h.star_right_mul_left, one_mul, zero_mul, mul_zero, add_zero, zero_add]

/-- The range of an isometry makes room for a second summand. -/
lemma absorb {g : A} (hg : star g * g = 1) :
    IsDoubling (1 - g * star g + g * s * star g) (g * t) where
  star_mul_left := by
    simp only [star_add, star_sub, star_mul, star_star, star_one, mul_add, add_mul, mul_sub,
      sub_mul, mul_assoc, mul_mul_eq hg, mul_mul_eq h.star_mul_left, one_mul, mul_one]
    abel
  star_mul_right := by rw [star_mul, mul_assoc, mul_mul_eq hg, one_mul, h.star_mul_right]
  add_eq := by
    have e : g * s * star s * star g + g * t * star t * star g = g * star g := by
      rw [← add_mul, mul_assoc g, mul_assoc g, ← mul_add, h.add_eq, mul_one]
    simp only [star_add, star_sub, star_mul, star_star, star_one, mul_add, add_mul, mul_sub,
      sub_mul, mul_assoc, mul_mul_eq hg, one_mul, mul_one] at e ⊢
    rw [← e]
    abel

/-- An element that restricts to the summands is a block sum. -/
lemma diag_eq (hs : s * a = c * s) (ht : t * b = c * t) : diag s t a b = c := by
  rw [diag, hs, ht, mul_assoc, mul_assoc, ← mul_add, h.add_eq, mul_one]

/-- A self-adjoint element that is an involution on the range of `g` absorbs it. -/
lemma diag_absorb {g F J : A} (hg : star g * g = 1) (hF : star F = F) (hJ : star J = J)
    (hFg : F * g = g * J) (hs : s * J = J * s) (ht : t * J = J * t) :
    diag (1 - g * star g + g * s * star g) (g * t) F J = F := by
  have e : star g * F = J * star g := by simpa [hF, hJ] using congrArg star hFg
  refine (h.absorb hg).diag_eq ?_ ?_
  · have e₁ : g * s * star g * F = F * (g * s * star g) := by
      rw [mul_assoc, e, ← mul_assoc, mul_assoc g, hs, ← mul_assoc g, ← hFg]
      simp only [mul_assoc]
    have e₂ : g * star g * F = F * (g * star g) := by
      rw [mul_assoc, e, ← mul_assoc, ← hFg, mul_assoc]
    rw [add_mul, sub_mul, one_mul, e₁, e₂, mul_add, mul_sub, mul_one]
  · rw [mul_assoc, ht, ← mul_assoc, ← hFg, mul_assoc]

end IsDoubling

/-- Moves a projection `p` that occurs infinitely often, that is a block sum of a projection and
`p`, to the second summand. -/
def room (t p : A) : A := 1 - p + t * p

section Room

variable {p e : A} (h : IsDoubling s t) (hp : star p = p) (hp₂ : p * p = p) (he : diag s t e p = p)

include h hp hp₂ he

/-- The element is isometric. -/
lemma IsDoubling.star_room_mul_room : star (room t p) * room t p = 1 := by
  have h₁ : p * t = t * p := by rw [← he, h.diag_mul_right, he]
  have h₂ : star t * p = p * star t := by simpa [hp] using congrArg star h₁
  have h₃ (x : A) : p * (t * x) = t * (p * x) := by rw [mul_mul_eq h₁, mul_assoc]
  simp only [room, star_add, star_sub, star_one, star_mul, hp, mul_add, add_mul, mul_sub, sub_mul,
    mul_assoc, mul_mul_eq hp₂, hp₂, mul_mul_eq h.star_mul_right, h₂, h₃, one_mul, mul_one]
  abel

omit h in
/-- Its range leaves room for one projection. -/
lemma room_mul_star_room : room t p * star (room t p) + s * e * star s = 1 := by
  have h₁ : t * (p * star t) = p - s * (e * star s) := by
    simpa only [mul_assoc] using eq_sub_of_add_eq' he
  simp only [room, star_add, star_sub, star_one, star_mul, hp, mul_add, add_mul, mul_sub, sub_mul,
    mul_assoc, mul_mul_eq hp₂, hp₂, h₁, one_mul, mul_one]
  abel

omit hp hp₂ in
lemma IsDoubling.star_left_mul_room : star s * room t p = (1 - e) * star s := by
  have h₁ : star s * p = e * star s := by rw [← he, h.star_left_mul_diag]
  rw [room, mul_add, mul_sub, mul_one, h₁, mul_mul_eq h.star_left_mul_right, zero_mul, add_zero,
    sub_mul, one_mul]

end Room

/-- The exchange of the summands, with a sign: a quarter turn. -/
def quarterTurn (s t : A) : A := t * star s - s * star t

lemma star_quarterTurn : star (quarterTurn s t) = -quarterTurn s t := by simp [quarterTurn]

variable (h : IsDoubling s t)

include h

lemma IsDoubling.quarterTurn_mul_self : quarterTurn s t * quarterTurn s t = -1 := by
  simp only [quarterTurn, mul_sub, sub_mul, mul_assoc, mul_mul_eq h.star_mul_left,
    mul_mul_eq h.star_mul_right, mul_mul_eq h.star_left_mul_right,
    mul_mul_eq h.star_right_mul_left, one_mul, zero_mul, mul_zero]
  rw [← h.add_eq]
  abel

lemma IsDoubling.quarterTurn_mul_diag :
    quarterTurn s t * diag s t a b = diag s t b a * quarterTurn s t := by
  simp only [quarterTurn, diag, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    mul_mul_eq h.star_mul_left, mul_mul_eq h.star_mul_right, mul_mul_eq h.star_left_mul_right,
    mul_mul_eq h.star_right_mul_left, one_mul, zero_mul, mul_zero]
  abel

/-- Infinitely many summands, the first two of which are set apart. -/
lemma IsDoubling.refine : IsDoubling (diag s t 1 s) (t * t) where
  star_mul_left := by
    rw [star_diag, h.diag_mul, star_one, mul_one, h.star_mul_left, h.diag_one]
  star_mul_right := by
    rw [star_mul, mul_assoc, mul_mul_eq h.star_mul_right, one_mul, h.star_mul_right]
  add_eq := by
    have e : t * t * star (t * t) = t * (t * star t) * star t := by simp only [star_mul, mul_assoc]
    rw [star_diag, h.diag_mul, star_one, mul_one, e, diag_add, h.add_eq, h.diag_one]

end Ring

section Path

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] {s t u y : A}

/-- A rotation of the two summands. -/
def rotation (s t : A) (θ : ℝ) : A := Real.cos θ • 1 + Real.sin θ • quarterTurn s t

/-- A path of unitary elements from one to the block sum of a unitary element and its inverse. -/
def whitehead (s t u : A) (θ : ℝ) : A :=
  diag s t u 1 * rotation s t θ * star (diag s t u 1) * star (rotation s t θ)

/-- A path from one to the block sum of a unitary element `u` and one, if infinitely many copies of
`u` are an element `y`. -/
def swindle (s t y : A) (θ : ℝ) : A :=
  whitehead (diag s t 1 s) (t * t) y θ * diag s t 1 (whitehead s t (star y) θ)

lemma continuous_whitehead [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
    [ContinuousSMul ℝ A] : Continuous (whitehead s t u) := by
  unfold whitehead rotation
  fun_prop

lemma continuous_swindle [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
    [ContinuousSMul ℝ A] : Continuous (swindle s t y) :=
  continuous_whitehead.mul
    (((continuous_const.mul continuous_whitehead).mul continuous_const).const_add _)

variable (h : IsDoubling s t)

namespace IsDoubling

include h

lemma rotation_mem_unitary [StarModule ℝ A] (θ : ℝ) : rotation s t θ ∈ unitary A := by
  have e : (Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ) • (1 : A) = 1 := by
    rw [← pow_two, ← pow_two, Real.cos_sq_add_sin_sq, one_smul]
  rw [Unitary.mem_iff]
  constructor <;>
  · simp only [rotation, star_add, star_smul, star_one, star_quarterTurn, star_trivial, mul_add,
      add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg,
      h.quarterTurn_mul_self, smul_neg, neg_neg]
    linear_combination (norm := module) e

lemma whitehead_mem_unitary [StarModule ℝ A] (hu : u ∈ unitary A) (θ : ℝ) :
    whitehead s t u θ ∈ unitary A := by
  have h₁ := h.diag_mem_unitary hu (one_mem _)
  have h₂ := h.rotation_mem_unitary θ
  exact mul_mem (mul_mem (mul_mem h₁ h₂) (Unitary.star_mem h₁)) (Unitary.star_mem h₂)

lemma whitehead_zero (hu : u ∈ unitary A) : whitehead s t u 0 = 1 := by
  simpa only [whitehead, rotation, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
    mul_one, star_one] using Unitary.mul_star_self_of_mem (h.diag_mem_unitary hu (one_mem _))

lemma whitehead_pi_div_two : whitehead s t u (Real.pi / 2) = diag s t u (star u) := by
  have e : rotation s t (Real.pi / 2) = quarterTurn s t := by simp [rotation]
  rw [whitehead, e, mul_assoc _ (quarterTurn s t), star_diag, h.quarterTurn_mul_diag, mul_assoc,
    mul_assoc, star_quarterTurn, mul_neg, h.quarterTurn_mul_self, neg_neg, mul_one, h.diag_mul,
    star_one, mul_one, one_mul]

lemma swindle_mem_unitary [StarModule ℝ A] (hy : y ∈ unitary A) (θ : ℝ) :
    swindle s t y θ ∈ unitary A :=
  mul_mem (h.refine.whitehead_mem_unitary hy θ)
    (h.diag_mem_unitary (one_mem _) (h.whitehead_mem_unitary (Unitary.star_mem hy) θ))

lemma swindle_zero (hy : y ∈ unitary A) : swindle s t y 0 = 1 := by
  rw [swindle, h.refine.whitehead_zero hy, h.whitehead_zero (Unitary.star_mem hy), one_mul,
    h.diag_one]

lemma swindle_pi_div_two (hy : y ∈ unitary A) (hu : diag s t u y = y) :
    swindle s t y (Real.pi / 2) = diag s t u 1 := by
  have e₁ : diag s t 1 s * y * star (diag s t 1 s) = diag s t u (s * y * star s) := by
    conv_lhs => rw [← hu]
    rw [star_diag, h.diag_mul, h.diag_mul, star_one, one_mul, mul_one]
  have e₂ : t * t * star y * star (t * t) = t * (t * star y * star t) * star t := by
    simp only [star_mul, mul_assoc]
  have e₃ : diag (diag s t 1 s) (t * t) y (star y) = diag s t u (diag s t y (star y)) := by
    rw [diag, e₁, e₂, diag_add, ← diag]
  rw [swindle, h.refine.whitehead_pi_div_two, h.whitehead_pi_div_two, star_star, e₃, h.diag_mul,
    h.diag_mul, Unitary.mul_star_self_of_mem hy, Unitary.star_mul_self_of_mem hy, h.diag_one,
    mul_one]

end IsDoubling

variable [StarModule ℝ A] {E : StarSubalgebra ℝ A}

lemma diag_mem {a b : A} (hs : s ∈ E) (ht : t ∈ E) (ha : a ∈ E) (hb : b ∈ E) :
    diag s t a b ∈ E :=
  add_mem (mul_mem (mul_mem hs ha) (star_mem hs)) (mul_mem (mul_mem ht hb) (star_mem ht))

lemma whitehead_mem (hs : s ∈ E) (ht : t ∈ E) (hu : u ∈ E) (θ : ℝ) : whitehead s t u θ ∈ E := by
  have h₁ := diag_mem hs ht hu (one_mem E)
  have h₂ : rotation s t θ ∈ E := add_mem (SMulMemClass.smul_mem _ (one_mem _))
    (SMulMemClass.smul_mem _ (sub_mem (mul_mem ht (star_mem hs)) (mul_mem hs (star_mem ht))))
  exact mul_mem (mul_mem (mul_mem h₁ h₂) (star_mem h₁)) (star_mem h₂)

lemma swindle_mem (hs : s ∈ E) (ht : t ∈ E) (hy : y ∈ E) (θ : ℝ) : swindle s t y θ ∈ E :=
  mul_mem (whitehead_mem (diag_mem hs ht (one_mem E) hs) (mul_mem ht ht) hy θ)
    (diag_mem hs ht (one_mem E) (whitehead_mem hs ht (star_mem hy) θ))

end Path

end FurtherNotions
