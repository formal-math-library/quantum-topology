/-
Lemmas only: coordinates of space adapted to the squares of a square complex.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Complex
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.SquareModel
import Canon.Lemmas.Grid.CubicalKnot.Fold
import Canon.Lemmas.FloerLinks.Detection.Tongue.SquareMove

/-!
# Coordinates at a square

The lattice is refined three times.  A point of space has at a square of a complex its four
distances from the sides and its height along the oriented normal.  The square across an inner
side is bent up or down or straight, and its coordinates come from these by a turn.  Two squares
have points near both only at a common vertex or along a common inner side.

## Main definitions

* `FloerLinks.GrigsbyNi.SquareComplex.sideDist`, `SquareComplex.squareHeight`
* `FloerLinks.GrigsbyNi.SquareComplex.bend`
* `FloerLinks.GrigsbyNi.SquareComplex.height`, `SquareComplex.level`, `SquareComplex.box`
-/

noncomputable section

open Set Grid.Cubical
open scoped RealInnerProductSpace

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

/-- The unit normal of a signed square in the vertex coordinates. -/
def signedNormal (s : Square) (τ : ℤˣ) : Vertex :=
  match s.plane with
  | .xy => ⟨0, 0, -τ⟩
  | .xz => ⟨0, τ, 0⟩
  | .yz => ⟨-τ, 0, 0⟩

/-- The inner product of two vectors of space in coordinates. -/
theorem inner_three (a b : PolyLink.R3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The two sides at a corner and the normal are an oriented orthonormal frame. -/
theorem signed_frame (s : Square) (τ : ℤˣ) (k : Fin 4) :
    let i := latticePoint (signedCorner s τ (k + 1)) - latticePoint (signedCorner s τ k)
    let j := latticePoint (signedCorner s τ (k + 3)) - latticePoint (signedCorner s τ k)
    let n := latticePoint (signedNormal s τ)
    ⟪i, i⟫ = 1 ∧ ⟪j, j⟫ = 1 ∧ ⟪n, n⟫ = 1 ∧ ⟪i, j⟫ = 0 ∧ ⟪i, n⟫ = 0 ∧ ⟪j, n⟫ = 0 ∧
      (n 0 = i 1 * j 2 - i 2 * j 1 ∧ n 1 = i 2 * j 0 - i 0 * j 2 ∧
        n 2 = i 0 * j 1 - i 1 * j 0) ∧
      ∀ v : PolyLink.R3, v = ⟪v, i⟫ • i + ⟪v, j⟫ • j + ⟪v, n⟫ • n := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  simp only [inner_three]
  rcases Int.units_eq_one_or τ with rfl | rfl <;> fin_cases k <;> cases p <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun v => ?_⟩
  all_goals try (ext a; fin_cases a)
  all_goals
    simp [signedCorner, signedNormal, latticePoint, Square.middle₁, Square.middle₂, Square.top]

namespace SquareComplex

variable {κ : Type*} (C : SquareComplex κ)

/-- The direction of the side `k`. -/
def along (t : κ) (k : Fin 4) : PolyLink.R3 :=
  latticePoint (C.corner t (k + 1)) - latticePoint (C.corner t k)

/-- The direction into the square at the side `k`. -/
def inward (t : κ) (k : Fin 4) : PolyLink.R3 :=
  latticePoint (C.corner t (k + 3)) - latticePoint (C.corner t k)

/-- The oriented normal. -/
def normal (t : κ) : PolyLink.R3 := latticePoint (signedNormal (C.sq t) (C.sgn t))

/-- The distance from the side `k` in the lattice refined three times. -/
def sideDist (t : κ) (k : Fin 4) (x : PolyLink.R3) : ℝ :=
  ⟪x - (3 : ℝ) • latticePoint (C.corner t k), C.inward t k⟫

/-- The height over the square. -/
def squareHeight (t : κ) (x : PolyLink.R3) : ℝ :=
  ⟪x - (3 : ℝ) • latticePoint (C.corner t 0), C.normal t⟫

/-- The bend at a side: the normal component of the inward direction of the square across. -/
def bend (t : κ) (k : Fin 4) : ℝ :=
  ⟪C.inward (C.partner t k).1 (C.partner t k).2, C.normal t⟫

/-- The height function of the rounded surface at a square. -/
def height (δ : ℝ) (t : κ) (x : PolyLink.R3) : ℝ :=
  sheetHeight δ (fun k => decide (C.IsInner t k)) (C.bend t) (fun k => C.sideDist t k x)
    (C.squareHeight t x)

/-- The level function of the rounded surface at a square. -/
def level (δ : ℝ) (t : κ) (x : PolyLink.R3) : ℝ :=
  sheetLevel δ (fun k => decide (C.IsInner t k)) fun k => C.sideDist t k x

/-- The points near a square. -/
def box (t : κ) : Set PolyLink.R3 :=
  {x | (∀ k, -(1 / 3) < C.sideDist t k x) ∧ |C.squareHeight t x| < 1 / 3}

/-- The frame at a corner. -/
theorem frame (t : κ) (k : Fin 4) :
    ⟪C.along t k, C.along t k⟫ = 1 ∧ ⟪C.inward t k, C.inward t k⟫ = 1 ∧
      ⟪C.normal t, C.normal t⟫ = 1 ∧ ⟪C.along t k, C.inward t k⟫ = 0 ∧
      ⟪C.along t k, C.normal t⟫ = 0 ∧ ⟪C.inward t k, C.normal t⟫ = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := signed_frame (C.sq t) (C.sgn t) k
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- The normal is the product of the two sides at any corner. -/
theorem normal_apply (t : κ) (k : Fin 4) :
    C.normal t 0 = C.along t k 1 * C.inward t k 2 - C.along t k 2 * C.inward t k 1 ∧
      C.normal t 1 = C.along t k 2 * C.inward t k 0 - C.along t k 0 * C.inward t k 2 ∧
      C.normal t 2 = C.along t k 0 * C.inward t k 1 - C.along t k 1 * C.inward t k 0 :=
  (signed_frame (C.sq t) (C.sgn t) k).2.2.2.2.2.2.1

/-- A vector in the frame at a corner. -/
theorem eq_sum_frame (t : κ) (k : Fin 4) (v : PolyLink.R3) :
    v = ⟪v, C.along t k⟫ • C.along t k + ⟪v, C.inward t k⟫ • C.inward t k +
      ⟪v, C.normal t⟫ • C.normal t :=
  (signed_frame (C.sq t) (C.sgn t) k).2.2.2.2.2.2.2 v

/-- The frames at the four corners are turns of one another. -/
theorem frame_turn (t : κ) (k : Fin 4) : C.inward t (k + 1) = -C.along t k ∧
    C.inward t (k + 2) = -C.inward t k ∧ C.inward t (k + 3) = C.along t k ∧
    C.along t (k + 1) = C.inward t k ∧
    latticePoint (C.corner t (k + 2)) =
      latticePoint (C.corner t k) + C.along t k + C.inward t k := by
  obtain ⟨hx, hy, hz⟩ := signedCorner_add_two (C.sq t) (C.sgn t) k
  have hsum : latticePoint (C.corner t (k + 2)) + latticePoint (C.corner t k) =
      latticePoint (C.corner t (k + 1)) + latticePoint (C.corner t (k + 3)) := by
    ext a
    simp only [corner, PiLp.add_apply]
    fin_cases a <;> simp [latticePoint] <;> norm_cast
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := fin_four_add k
  simp only [inward, along, e₁, e₂, e₃, e₅]
  refine ⟨(neg_sub _ _).symm, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := module) -hsum
  all_goals linear_combination (norm := module) hsum

/-- Opposite distances add up to three. -/
theorem isSideDistances (t : κ) (x : PolyLink.R3) :
    IsSideDistances fun k => C.sideDist t k x := fun k => by
  obtain ⟨-, h₂, -, h₄, -, -⟩ := C.frame t k
  obtain ⟨-, e₂, -, -, e₅⟩ := C.frame_turn t k
  simp only [sideDist]
  rw [e₂, e₅, smul_add, smul_add, inner_neg_right, sub_add_eq_sub_sub, sub_add_eq_sub_sub,
    inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, h₂, h₄]
  ring

/-- The height does not depend on the corner it is measured from. -/
theorem squareHeight_eq (t : κ) (k : Fin 4) (x : PolyLink.R3) :
    C.squareHeight t x = ⟪x - (3 : ℝ) • latticePoint (C.corner t k), C.normal t⟫ := by
  have step : ∀ k, ⟪x - (3 : ℝ) • latticePoint (C.corner t (k + 1)), C.normal t⟫ =
      ⟪x - (3 : ℝ) • latticePoint (C.corner t k), C.normal t⟫ := fun k => by
    obtain ⟨-, -, -, -, h₅, -⟩ := C.frame t k
    rw [show latticePoint (C.corner t (k + 1)) = latticePoint (C.corner t k) + C.along t k by
      simp [along], smul_add, sub_add_eq_sub_sub, inner_sub_left, real_inner_smul_left, h₅]
    ring
  have s₀ := step 0
  have s₁ := step 1
  have s₂ := step 2
  rw [show (0 : Fin 4) + 1 = 1 from rfl] at s₀
  rw [show (1 : Fin 4) + 1 = 2 from rfl] at s₁
  rw [show (2 : Fin 4) + 1 = 3 from rfl] at s₂
  fin_cases k <;> simp only [squareHeight]
  exacts [rfl, s₀.symm, (s₁.trans s₀).symm, (s₂.trans (s₁.trans s₀)).symm]

/-- The distance from the side before is the coordinate along a side. -/
theorem sideDist_before (t : κ) (k : Fin 4) (x : PolyLink.R3) :
    C.sideDist t (k + 3) x = ⟪x - (3 : ℝ) • latticePoint (C.corner t k), C.along t k⟫ := by
  obtain ⟨-, -, e₃, -, -⟩ := C.frame_turn t k
  obtain ⟨-, -, -, h₄, -, -⟩ := C.frame t k
  rw [sideDist, e₃, show latticePoint (C.corner t (k + 3)) =
      latticePoint (C.corner t k) + C.inward t k by simp [inward],
    smul_add, sub_add_eq_sub_sub, inner_sub_left, real_inner_smul_left,
    (real_inner_comm _ _).trans h₄]
  ring

/-- A point from its coordinates at a square. -/
theorem eq_coordinates (t : κ) (k : Fin 4) (x : PolyLink.R3) :
    x = (3 : ℝ) • latticePoint (C.corner t k) + C.sideDist t (k + 3) x • C.along t k +
      C.sideDist t k x • C.inward t k + C.squareHeight t x • C.normal t := by
  rw [C.sideDist_before, C.squareHeight_eq t k, sideDist, add_assoc, add_assoc,
    ← add_assoc (⟪_, C.along t k⟫ • C.along t k), ← C.eq_sum_frame t k]
  abel

/-- The coordinates at a square of a point given by them. -/
theorem coordinates_eq (t : κ) (k : Fin 4) {x : PolyLink.R3} {a b c : ℝ}
    (h : x = (3 : ℝ) • latticePoint (C.corner t k) + a • C.along t k + b • C.inward t k +
      c • C.normal t) :
    C.sideDist t (k + 3) x = a ∧ C.sideDist t k x = b ∧ C.squareHeight t x = c := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := C.frame t k
  rw [C.sideDist_before, C.squareHeight_eq t k, sideDist, h,
    show (3 : ℝ) • latticePoint (C.corner t k) + a • C.along t k + b • C.inward t k +
      c • C.normal t - (3 : ℝ) • latticePoint (C.corner t k) =
      a • C.along t k + b • C.inward t k + c • C.normal t by abel]
  simp only [inner_add_left, real_inner_smul_left, h₁, h₂, h₃, h₄, h₅, h₆,
    (real_inner_comm _ _).trans h₄, (real_inner_comm _ _).trans h₅,
    (real_inner_comm _ _).trans h₆]
  norm_num

/-- The number of steps between two lattice points along one axis. -/
theorem inward_apply_cases (t : κ) (k : Fin 4) (a : Fin 3) :
    C.inward t k a = -1 ∨ C.inward t k a = 0 ∨ C.inward t k a = 1 := by
  have h := adjacent_signedCorner (C.sq t) (C.sgn t) (k + 3)
  rw [(fin_four_add k).2.2.2.1] at h
  unfold Adjacent at h
  obtain ⟨ha, hb, hc⟩ := latticePoint_apply (C.corner t k)
  obtain ⟨ha', hb', hc'⟩ := latticePoint_apply (C.corner t (k + 3))
  have key : ∀ m n : ℤ, (n - m).natAbs ≤ 1 →
      (n : ℝ) - m = -1 ∨ (n : ℝ) - m = 0 ∨ (n : ℝ) - m = 1 := fun m n hmn => by
    have : n - m = -1 ∨ n - m = 0 ∨ n - m = 1 := by omega
    exact_mod_cast this
  fin_cases a <;> simp only [inward, PiLp.sub_apply]
  · simp only [ha, ha', Fin.zero_eta, Fin.isValue]
    exact key _ _ (by simp only [corner]; omega)
  · simp only [hb, hb', Fin.mk_one, Fin.isValue]
    exact key _ _ (by simp only [corner]; omega)
  · simp only [hc, hc', Fin.reduceFinMk, Fin.isValue]
    exact key _ _ (by simp only [corner]; omega)

/-- Across an inner side the sides run oppositely. -/
theorem along_partner {t : κ} {k : Fin 4} (h : C.IsInner t k) :
    C.along (C.partner t k).1 (C.partner t k).2 = -C.along t k := by
  obtain ⟨-, h₁, h₂⟩ := C.partner_spec h
  rw [along, h₁, h₂, along, neg_sub]

/-- Across an inner side the square continues straight or bends at a right angle. -/
theorem bend_spec {t : κ} {k : Fin 4} (h : C.IsInner t k) :
    (C.bend t k = -1 ∨ C.bend t k = 0 ∨ C.bend t k = 1) ∧
      C.inward (C.partner t k).1 (C.partner t k).2 =
        C.bend t k • C.normal t - (1 - C.bend t k ^ 2) • C.inward t k ∧
      C.normal (C.partner t k).1 =
        C.bend t k • C.inward t k + (1 - C.bend t k ^ 2) • C.normal t := by
  set r := (C.partner t k).1
  set l := (C.partner t k).2
  set e := C.bend t k
  obtain ⟨hrt, hc₁, hc₂⟩ := C.partner_spec h
  obtain ⟨hii, hjj, hnn, hij, hin, hjn⟩ := C.frame t k
  obtain ⟨-, hjj', -, hij', -, -⟩ := C.frame r l
  have hi := C.along_partner h
  rw [show C.along r l = -C.along t k from hi, inner_neg_left, neg_eq_zero] at hij'
  have hdec := C.eq_sum_frame t k (C.inward r l)
  rw [real_inner_comm (C.along t k), hij', zero_smul, zero_add,
    show ⟪C.inward r l, C.normal t⟫ = e from rfl] at hdec
  set b := ⟪C.inward r l, C.inward t k⟫ with hb
  have hone : b * b + e * e = 1 := by
    rw [hdec] at hjj'
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hjj,
      hnn, hjn, real_inner_comm (C.inward t k) (C.normal t)] at hjj'
    linarith
  have hint : ∃ m : ℤ, (m : ℝ) = b := by
    have hprod : ∀ a, ∃ m : ℤ, (m : ℝ) = C.inward r l a * C.inward t k a := fun a => by
      rcases C.inward_apply_cases r l a with h | h | h <;>
        rcases C.inward_apply_cases t k a with h' | h' | h' <;> rw [h, h'] <;>
        first
          | (refine ⟨-1, ?_⟩; norm_num; done)
          | (refine ⟨0, ?_⟩; norm_num; done)
          | (refine ⟨1, ?_⟩; norm_num; done)
    obtain ⟨m₀, e₀⟩ := hprod 0
    obtain ⟨m₁, e₁⟩ := hprod 1
    obtain ⟨m₂, e₂⟩ := hprod 2
    exact ⟨m₀ + m₁ + m₂, by rw [hb, inner_three]; push_cast; rw [e₀, e₁, e₂]⟩
  have hcases : b = -1 ∨ b = 0 ∨ b = 1 := by
    obtain ⟨m, hm⟩ := hint
    have : |(m : ℝ)| ≤ 1 := by rw [hm, abs_le]; constructor <;> nlinarith [mul_self_nonneg e]
    have : |m| ≤ 1 := by exact_mod_cast this
    rcases (show m = -1 ∨ m = 0 ∨ m = 1 by rw [abs_le] at this; omega) with rfl | rfl | rfl <;>
      simp [← hm]
  have hnot : b ≠ 1 := fun hb1 => by
    have he : e = 0 := by nlinarith
    rw [hb1, he, zero_smul, add_zero, one_smul] at hdec
    have hcorner : C.corner r (l + 2) = C.corner t (k + 3) := by
      refine latticePoint_injective ?_
      obtain ⟨-, -, -, -, e₅⟩ := C.frame_turn r l
      rw [e₅, show C.along r l = -C.along t k from hi, hdec,
        show C.corner r l = C.corner t (k + 1) from hc₁]
      simp [along, inward]
    refine hrt (C.injective ?_)
    have hpt : innerPoint (C.sq r) (C.sgn r) (l + 1) = innerPoint (C.sq t) (C.sgn t) k := by
      obtain ⟨e₁, -, -, -, e₅, -⟩ := fin_four_add l
      show (⟨_, _, _⟩ : Vertex) = ⟨_, _, _⟩
      simp only [e₁, e₅,
        show ∀ i, signedCorner (C.sq r) (C.sgn r) i = C.corner r i from fun _ => rfl,
        show ∀ i, signedCorner (C.sq t) (C.sgn t) i = C.corner t i from fun _ => rfl]
      rw [show C.corner r (l + 1) = C.corner t k from hc₂, hcorner,
        show C.corner r l = C.corner t (k + 1) from hc₁]
      simp only [Vertex.mk.injEq]
      omega
    rw [← cellSquare_innerPoint (C.sq r) (C.sgn r) (l + 1), hpt, cellSquare_innerPoint]
  have hbv : b = -(1 - e ^ 2) := by
    rcases hcases with hv | hv | hv
    · rw [hv] at hone ⊢; nlinarith
    · rw [hv] at hone ⊢; nlinarith
    · exact absurd hv hnot
  have hj : C.inward r l = e • C.normal t - (1 - e ^ 2) • C.inward t k := by
    rw [hdec, hbv]
    module
  refine ⟨?_, hj, ?_⟩
  · rcases hcases with hv | hv | hv
    · right; left; nlinarith
    · rcases mul_self_eq_one_iff.1 (show e * e = 1 by nlinarith) with h | h
      exacts [.inr (.inr h), .inl h]
    · exact absurd hv hnot
  · obtain ⟨n₀, n₁, n₂⟩ := C.normal_apply r l
    obtain ⟨m₀, m₁, m₂⟩ := C.normal_apply t k
    obtain ⟨p₀, p₁, p₂⟩ : C.inward t k 0 = C.normal t 1 * C.along t k 2 -
          C.normal t 2 * C.along t k 1 ∧
        C.inward t k 1 = C.normal t 2 * C.along t k 0 - C.normal t 0 * C.along t k 2 ∧
        C.inward t k 2 = C.normal t 0 * C.along t k 1 - C.normal t 1 * C.along t k 0 := by
      rw [inner_three] at hii hij
      rw [m₀, m₁, m₂]
      refine ⟨?_, ?_, ?_⟩
      · linear_combination -(C.inward t k 0) * hii + (C.along t k 0) * hij
      · linear_combination -(C.inward t k 1) * hii + (C.along t k 1) * hij
      · linear_combination -(C.inward t k 2) * hii + (C.along t k 2) * hij
    rw [show C.along r l = -C.along t k from hi, hj] at n₀ n₁ n₂
    ext a
    fin_cases a <;> simp [n₀, n₁, n₂]
    · linear_combination -e * p₀ - (1 - e ^ 2) * m₀
    · linear_combination -e * p₁ - (1 - e ^ 2) * m₁
    · linear_combination -e * p₂ - (1 - e ^ 2) * m₂

/-- Bends are the same from both sides. -/
theorem bend_partner {t : κ} {k : Fin 4} (h : C.IsInner t k) :
    C.bend (C.partner t k).1 (C.partner t k).2 = C.bend t k := by
  obtain ⟨hcase, -, hn⟩ := C.bend_spec h
  obtain ⟨-, h₂, -, -, -, h₆⟩ := C.frame t k
  rw [bend, C.partner_partner h, hn, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, h₂, h₆]
  ring

/-- **The coordinates seen from across an inner side.** -/
theorem coordinates_partner {t : κ} {k : Fin 4} (h : C.IsInner t k) (x : PolyLink.R3) :
    C.sideDist (C.partner t k).1 (C.partner t k).2 x =
        C.bend t k * C.squareHeight t x - (1 - C.bend t k ^ 2) * C.sideDist t k x ∧
      C.squareHeight (C.partner t k).1 x =
        C.bend t k * C.sideDist t k x + (1 - C.bend t k ^ 2) * C.squareHeight t x ∧
      C.sideDist (C.partner t k).1 ((C.partner t k).2 + 3) x = 3 - C.sideDist t (k + 3) x := by
  obtain ⟨-, hc₁, -⟩ := C.partner_spec h
  obtain ⟨-, hj, hn⟩ := C.bend_spec h
  obtain ⟨hii, -, -, hij, hin, -⟩ := C.frame t k
  have he : latticePoint (C.corner t (k + 1)) = latticePoint (C.corner t k) + C.along t k := by
    simp [along]
  refine ⟨?_, ?_, ?_⟩
  · rw [sideDist, hc₁, hj, C.squareHeight_eq t k, sideDist, he, smul_add, sub_add_eq_sub_sub,
      inner_sub_left]
    simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left, hij, hin]
    ring
  · rw [C.squareHeight_eq _ (C.partner t k).2, hc₁, hn, C.squareHeight_eq t k, sideDist, he,
      smul_add, sub_add_eq_sub_sub, inner_sub_left]
    simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left, hij, hin]
    ring
  · rw [C.sideDist_before, C.along_partner h, hc₁, C.sideDist_before, he, smul_add,
      sub_add_eq_sub_sub, inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_left,
      hii]
    ring

/-- The closed neighbourhood of a square. -/
def closedBox (t : κ) : Set PolyLink.R3 :=
  {x | (∀ k, -(1 / 3) ≤ C.sideDist t k x) ∧ |C.squareHeight t x| ≤ 1 / 3}

/-- The neighbourhood lies in the closed one. -/
theorem box_subset_closedBox (t : κ) : C.box t ⊆ C.closedBox t :=
  fun _ h => ⟨fun k => (h.1 k).le, h.2.le⟩

/-- A point near a square is near it along every axis. -/
theorem axes_of_mem_closedBox {t : κ} {x : PolyLink.R3} (hx : x ∈ C.closedBox t) :
    (3 * ((C.sq t).base.x : ℝ) - 1 / 3 ≤ x 1 ∧ x 1 ≤ 3 * ((C.sq t).top.x : ℝ) + 1 / 3) ∧
      (3 * ((C.sq t).base.y : ℝ) - 1 / 3 ≤ x 0 ∧ x 0 ≤ 3 * ((C.sq t).top.y : ℝ) + 1 / 3) ∧
      (3 * ((C.sq t).base.z : ℝ) - 1 / 3 ≤ x 2 ∧ x 2 ≤ 3 * ((C.sq t).top.z : ℝ) + 1 / 3) := by
  obtain ⟨hy, hz⟩ := hx
  have h₀ := hy 0
  have h₁ := hy 1
  have h₂ := hy 2
  have h₃ := hy 3
  obtain ⟨hz₁, hz₂⟩ := abs_le.1 hz
  clear hy hz
  simp only [sideDist, squareHeight, inward, normal, corner, inner_three] at h₀ h₁ h₂ h₃ hz₁ hz₂
  generalize C.sq t = s at *
  obtain ⟨⟨a, b, c⟩, p⟩ := s
  rcases Int.units_eq_one_or (C.sgn t) with e | e <;> rw [e] at h₀ h₁ h₂ h₃ hz₁ hz₂ <;>
    cases p <;>
    simp [signedCorner, signedNormal, latticePoint, Square.middle₁, Square.middle₂, Square.top]
      at h₀ h₁ h₂ h₃ hz₁ hz₂ ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A lattice point in the range of a square along every axis is a vertex of it. -/
theorem mem_squareVertices_of_between {s : Square} {v : Vertex}
    (hx : s.base.x ≤ v.x ∧ v.x ≤ s.top.x) (hy : s.base.y ≤ v.y ∧ v.y ≤ s.top.y)
    (hz : s.base.z ≤ v.z ∧ v.z ≤ s.top.z) : v ∈ squareVertices s := by
  obtain ⟨⟨a, b, c⟩, p⟩ := s
  obtain ⟨u, w, r⟩ := v
  cases p <;>
    simp [mem_squareVertices, Square.middle₁, Square.middle₂, Square.top, Vertex.ext_iff]
      at hx hy hz ⊢ <;> omega

/-- Two neighbouring vertices of a square span a side of it, once. -/
theorem boundary_of_adjacent {s : Square} {u v : Vertex} (hu : u ∈ squareVertices s)
    (hv : v ∈ squareVertices s) (h : Adjacent u v) : s.boundary u v = 1 ∨ s.boundary u v = -1 := by
  obtain ⟨⟨a, b, c⟩, p⟩ := s
  cases p <;> rcases mem_squareVertices.1 hu with rfl | rfl | rfl | rfl <;>
    rcases mem_squareVertices.1 hv with rfl | rfl | rfl | rfl <;>
    simp [Square.boundary, edgeChain, Square.middle₁, Square.middle₂, Square.top, Adjacent,
      Vertex.ext_iff] at h ⊢

/-- Two squares that meet have in common a vertex or an edge between the extreme common points. -/
theorem meet_cases (s r : Square) (hne : s ≠ r) (h₁ : s.base.x ≤ r.top.x) (h₂ : s.base.y ≤ r.top.y)
    (h₃ : s.base.z ≤ r.top.z) (h₄ : r.base.x ≤ s.top.x) (h₅ : r.base.y ≤ s.top.y)
    (h₆ : r.base.z ≤ s.top.z) :
    let a : Vertex := ⟨max s.base.x r.base.x, max s.base.y r.base.y, max s.base.z r.base.z⟩
    let b : Vertex := ⟨min s.top.x r.top.x, min s.top.y r.top.y, min s.top.z r.top.z⟩
    a ∈ squareVertices s ∧ a ∈ squareVertices r ∧ b ∈ squareVertices s ∧ b ∈ squareVertices r ∧
      (Adjacent a b ∨ a = b) := by
  have hle : ∀ q : Square, q.base.x ≤ q.top.x ∧ q.base.y ≤ q.top.y ∧ q.base.z ≤ q.top.z := by
    rintro ⟨⟨x, y, z⟩, p⟩
    cases p <;> simp [Square.top]
  obtain ⟨u₁, u₂, u₃⟩ := hle s
  obtain ⟨v₁, v₂, v₃⟩ := hle r
  refine ⟨mem_squareVertices_of_between ?_ ?_ ?_, mem_squareVertices_of_between ?_ ?_ ?_,
    mem_squareVertices_of_between ?_ ?_ ?_, mem_squareVertices_of_between ?_ ?_ ?_, ?_⟩
  iterate 12 (constructor <;> dsimp only <;> omega)
  obtain ⟨⟨a₁, a₂, a₃⟩, p⟩ := s
  obtain ⟨⟨b₁, b₂, b₃⟩, q⟩ := r
  cases p <;> cases q <;>
    simp [Square.top, Square.ext_iff, Vertex.ext_iff] at hne h₁ h₂ h₃ h₄ h₅ h₆ <;>
    simp only [Square.top, Adjacent, Vertex.mk.injEq] <;> omega

/-- Two squares with points near both share a vertex near them or a side. -/
theorem common_vertex_or_side {s r : Square} (hne : s ≠ r) {x₀ x₁ x₂ : ℝ}
    (hs : (3 * (s.base.x : ℝ) - 1 / 3 ≤ x₁ ∧ x₁ ≤ 3 * (s.top.x : ℝ) + 1 / 3) ∧
      (3 * (s.base.y : ℝ) - 1 / 3 ≤ x₀ ∧ x₀ ≤ 3 * (s.top.y : ℝ) + 1 / 3) ∧
      (3 * (s.base.z : ℝ) - 1 / 3 ≤ x₂ ∧ x₂ ≤ 3 * (s.top.z : ℝ) + 1 / 3))
    (hr : (3 * (r.base.x : ℝ) - 1 / 3 ≤ x₁ ∧ x₁ ≤ 3 * (r.top.x : ℝ) + 1 / 3) ∧
      (3 * (r.base.y : ℝ) - 1 / 3 ≤ x₀ ∧ x₀ ≤ 3 * (r.top.y : ℝ) + 1 / 3) ∧
      (3 * (r.base.z : ℝ) - 1 / 3 ≤ x₂ ∧ x₂ ≤ 3 * (r.top.z : ℝ) + 1 / 3)) :
    ∃ a b, a ∈ squareVertices s ∧ a ∈ squareVertices r ∧ b ∈ squareVertices s ∧
      b ∈ squareVertices r ∧ (Adjacent a b ∨ (|x₁ - 3 * (a.x : ℝ)| ≤ 1 / 3 ∧
        |x₀ - 3 * (a.y : ℝ)| ≤ 1 / 3 ∧ |x₂ - 3 * (a.z : ℝ)| ≤ 1 / 3)) := by
  obtain ⟨⟨hs₁, hs₁'⟩, ⟨hs₂, hs₂'⟩, hs₃, hs₃'⟩ := hs
  obtain ⟨⟨hr₁, hr₁'⟩, ⟨hr₂, hr₂'⟩, hr₃, hr₃'⟩ := hr
  have key : ∀ {x : ℝ} {p q : ℤ}, 3 * (p : ℝ) - 1 / 3 ≤ x → x ≤ 3 * (q : ℝ) + 1 / 3 → p ≤ q :=
    fun {x p q} h h' => by
      by_contra hlt
      have : ((q : ℤ) : ℝ) + 1 ≤ p := by exact_mod_cast not_le.1 hlt
      linarith
  have k₁ := key hs₁ hr₁'
  have k₂ := key hs₂ hr₂'
  have k₃ := key hs₃ hr₃'
  have k₄ := key hr₁ hs₁'
  have k₅ := key hr₂ hs₂'
  have k₆ := key hr₃ hs₃'
  obtain ⟨m₁, m₂, m₃, m₄, hadj | heq⟩ := meet_cases s r hne k₁ k₂ k₃ k₄ k₅ k₆
  · exact ⟨_, _, m₁, m₂, m₃, m₄, .inl hadj⟩
  · refine ⟨_, _, m₁, m₂, m₃, m₄, .inr ?_⟩
    have close : ∀ {x : ℝ} {l m u v : ℤ}, 3 * (l : ℝ) - 1 / 3 ≤ x → 3 * (m : ℝ) - 1 / 3 ≤ x →
        x ≤ 3 * (u : ℝ) + 1 / 3 → x ≤ 3 * (v : ℝ) + 1 / 3 → max l m = min u v →
        |x - 3 * ((max l m : ℤ) : ℝ)| ≤ 1 / 3 := fun {x l m u v} h h' g g' e => by
      rw [abs_le]
      constructor
      · rcases max_choice l m with c | c <;> rw [c] <;> linarith
      · rw [e]; rcases min_choice u v with c | c <;> rw [c] <;> linarith
    simp only [Vertex.mk.injEq] at heq
    exact ⟨close hs₁ hr₁ hs₁' hr₁' heq.1, close hs₂ hr₂ hs₂' hr₂' heq.2.1,
      close hs₃ hr₃ hs₃' hr₃' heq.2.2⟩

/-- **Two squares have points near both only along a common inner side or at a vertex**, where
both levels are low. -/
theorem adjacent_or_low {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t r : κ} (hne : t ≠ r)
    {x : PolyLink.R3} (ht : x ∈ C.closedBox t) (hr : x ∈ C.closedBox r) :
    (∃ k, C.IsInner t k ∧ (C.partner t k).1 = r) ∨
      (C.level δ t x < -(1 / 8) ∧ C.level δ r x < -(1 / 8)) := by
  obtain ⟨a, b, hat, har, hbt, hbr, hab | hclose⟩ := common_vertex_or_side
    (fun e => hne (C.injective e)) (C.axes_of_mem_closedBox ht) (C.axes_of_mem_closedBox hr)
  · refine .inl ?_
    have hone := boundary_of_adjacent hat hbt hab
    have hbd : (C.sq t).boundary a b ≠ 0 := by omega
    have hes : edgeSign C.sq C.sgn t a b ≠ 0 := (edgeSign_ne_zero_iff _ _ _ _).2 hbd
    have hers : edgeSign C.sq C.sgn r a b ≠ 0 :=
      (edgeSign_ne_zero_iff _ _ _ _).2 (by have := boundary_of_adjacent har hbr hab; omega)
    by_cases hc : curveChain C.S C.next a b = 0
    · obtain ⟨e, -, -, huniq⟩ := C.two a b t hc hes
      have hre : e = r := ((huniq r hers).resolve_left hne.symm).symm
      have hval : edgeSign C.sq C.sgn t a b = 1 ∨ edgeSign C.sq C.sgn t a b = -1 := by
        rcases hone with h | h
        all_goals
          rcases Int.units_eq_one_or (C.sgn t) with e | e <;> simp [edgeSign, e, h]
      obtain ⟨k, hk⟩ : ∃ k, ({a, b} : Set Vertex) = {C.corner t k, C.corner t (k + 1)} := by
        rcases hval with h | h
        · obtain ⟨k, e₁, e₂⟩ := C.exists_side h
          exact ⟨k, by rw [e₁, e₂]⟩
        · obtain ⟨k, e₁, e₂⟩ := C.exists_side (t := t) (u := b) (v := a)
            (by rw [edgeSign_swap, h]; norm_num)
          exact ⟨k, by rw [e₁, e₂, Set.pair_comm]⟩
      have hinner : C.IsInner t k := by
        rcases pair_eq_pair_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc
        · rw [IsInner, curveChain_swap C.S C.next (C.corner t (k + 1)), hc, neg_zero]
      refine ⟨k, hinner, ?_⟩
      obtain ⟨hpt, hp₁, hp₂⟩ := C.partner_spec hinner
      have hside := C.edgeSign_side (C.partner t k).1 (C.partner t k).2
      rw [hp₁, hp₂] at hside
      have : edgeSign C.sq C.sgn (C.partner t k).1 a b ≠ 0 := by
        rcases pair_eq_pair_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [edgeSign_swap, hside]; norm_num
        · rw [hside]; norm_num
      exact ((huniq _ this).resolve_left hpt).trans hre
    · obtain ⟨e, -, huniq⟩ := C.one a b hc
      exact absurd ((huniq t hes).trans (huniq r hers).symm) hne
  · obtain ⟨c₁, c₀, c₂⟩ := hclose
    refine .inr ?_
    have low : ∀ u, a ∈ squareVertices (C.sq u) → C.level δ u x < -(1 / 8) := fun u hu => by
      obtain ⟨k, hk⟩ := exists_signedCorner_eq (τ := C.sgn u) hu
      have hcorner : C.corner u k = a := hk
      have hnear : ∀ w : PolyLink.R3, ⟪w, w⟫ = 1 →
          (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) →
          ⟪x - (3 : ℝ) • latticePoint a, w⟫ ≤ 1 / 3 := fun w hw hval => by
        rw [inner_three] at hw ⊢
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          (latticePoint_apply a).1, (latticePoint_apply a).2.1, (latticePoint_apply a).2.2]
        obtain ⟨d₀, d₀'⟩ := abs_le.1 c₀
        obtain ⟨d₁, d₁'⟩ := abs_le.1 c₁
        obtain ⟨d₂, d₂'⟩ := abs_le.1 c₂
        rcases hval 0 with e | e | e <;> rcases hval 1 with e' | e' | e' <;>
          rcases hval 2 with e'' | e'' | e'' <;> rw [e, e', e''] at hw ⊢ <;>
          first | (norm_num at hw; done) | (norm_num; linarith)
      obtain ⟨-, hjj, -⟩ := C.frame u k
      obtain ⟨-, hjj', -⟩ := C.frame u (k + 3)
      obtain ⟨-, -, e₃, -, -⟩ := C.frame_turn u k
      have hb := hnear _ hjj (C.inward_apply_cases u k)
      have ha := hnear (C.along u k) (by rw [← e₃]; exact hjj')
        (fun i => by rw [← e₃]; exact C.inward_apply_cases u (k + 3) i)
      rw [← hcorner] at ha hb
      refine sheetLevel_lt hδ hδ' (C.isSideDistances u x) (k := k) ?_ (.inr (.inl ?_))
      · show C.sideDist u k x ≤ _
        rw [sideDist]; linarith
      · show C.sideDist u (k + 3) x ≤ _
        rw [C.sideDist_before]; linarith
    exact ⟨low t hat, low r har⟩

end SquareComplex

end FloerLinks.GrigsbyNi

end
