/-
The contraction at an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstAlgebra

/-!
# The contraction at an antiparallel bigon

Over one choice at the other crossings the four resolutions at an antiparallel bigon form the
complex `α → o ⊕ τ → γ`: in `o` both crossings are smoothed, so a circle lies between two
turnbacks, in `τ` both are thick and in `α` and `γ` one is.  Seen from the circle each of `α` and
`γ` is a thick curl, which gives a retraction of the first differential and a section of the
second through circles with dots.  With the steps between the square and the straight strands `δ`
they contract the complex to `δ`.  All maps are sums of products of the given ones.

* `GlFoam.corrected_product`: the correction in a square.
* `GlFoam.BigonEntries`: the given maps and what is asked of them.
* `GlFoam.BigonEntries.cross_eq_zero`: the correction between `δ` and itself vanishes.
* `GlFoam.BigonEntries.inSmooth`, `GlFoam.BigonEntries.outSmooth`, `GlFoam.BigonEntries.outThick`,
  `GlFoam.BigonEntries.retSmooth`, `GlFoam.BigonEntries.retThick`,
  `GlFoam.BigonEntries.secSmooth`, `GlFoam.BigonEntries.secThick`: the maps of the contraction.
* `GlFoam.BigonEntries.contraction`: what they satisfy, as maps of the middle.
* `GlFoam.BigonEntries.sum_relations`: the identity of the middle, component by component.
-/

namespace GlFoam

open Matrix LinkPoly.FoamEvaluation

section Square

variable {R : Type*} [CommRing R] {α σ τ γ δ : Type*} [Fintype σ] [Fintype τ]
  [Fintype α] [Fintype γ] [DecidableEq σ] [DecidableEq τ]

/-- **The correction.**  In the square `α → σ ⊕ τ → γ`, with a retraction `t` and a section `s`
at the corner `σ`, the maps of `δ` into and out of `τ` compose after the correction to their
product plus the term through `σ`. -/
theorem corrected_product (a : Matrix α σ R) (a' : Matrix α τ R) (c : Matrix σ γ R)
    (c' : Matrix τ γ R) (t : Matrix σ α R) (s : Matrix γ σ R) (i : Matrix δ τ R)
    (p : Matrix τ δ R) :
    let d₁ := Matrix.fromCols a a'
    let d₂ := Matrix.fromRows c c'
    let t₁ := Matrix.fromRows t (0 : Matrix τ α R)
    let s₂ := Matrix.fromCols s (0 : Matrix γ τ R)
    (Matrix.fromCols (0 : Matrix δ σ R) i * ((1 : Matrix (σ ⊕ τ) (σ ⊕ τ) R) - d₂ * s₂)) *
        (((1 : Matrix (σ ⊕ τ) (σ ⊕ τ) R) - t₁ * d₁) * Matrix.fromRows (0 : Matrix σ δ R) p) =
      i * p + (i * c' * s) * (t * a' * p) := by
  intro d₁ d₂ t₁ s₂
  have e₁ : Matrix.fromCols (0 : Matrix δ σ R) i * ((1 : Matrix (σ ⊕ τ) (σ ⊕ τ) R) - d₂ * s₂) =
      Matrix.fromCols (-(i * c' * s)) i := by
    simp only [d₂, s₂, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add, Matrix.mul_fromCols, Matrix.mul_zero]
    ext j (k | k) <;> simp
  have e₂ : ((1 : Matrix (σ ⊕ τ) (σ ⊕ τ) R) - t₁ * d₁) * Matrix.fromRows (0 : Matrix σ δ R) p =
      Matrix.fromRows (-(t * a' * p)) p := by
    simp only [t₁, d₁, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.fromCols_mul_fromRows, Matrix.mul_zero, zero_add, Matrix.fromRows_mul, Matrix.zero_mul]
    ext (k | k) j <;> simp
  rw [e₁, e₂, Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm]

end Square

/-- The maps over one choice at the other crossings of an antiparallel bigon: `ω` are the
colourings of the turnbacks without the circle, `o`, `α`, `γ` and `τ` those of the four
resolutions and `δ` those of the straight strands. -/
structure BigonEntries (N : ℕ) (ω o α γ τ δ : Type*) [Fintype ω] [Fintype o] [Fintype α]
    [Fintype γ] [Fintype τ] [Fintype δ] [DecidableEq ω] [DecidableEq o] [DecidableEq α]
    [DecidableEq γ] [DecidableEq τ] [DecidableEq δ] where
  /-- The circle and the step at the crossing that the complex starts with thick. -/
  left : CurlEntries N ω o α
  /-- The circle and the step at the other crossing. -/
  right : CurlEntries N ω o γ
  /-- The circle is the same seen from both crossings, where it is put in. -/
  cup_eq : ∀ j, right.cup j = left.cup j
  /-- The step from `α` to the square, with its sign. -/
  rise : Matrix α τ (RatFun (Fin N) ℤ)
  /-- The step from the square to `γ`. -/
  fall : Matrix τ γ (RatFun (Fin N) ℤ)
  /-- The step from the straight strands to the square. -/
  straightIn : Matrix δ τ (RatFun (Fin N) ℤ)
  /-- The step from the square to the straight strands. -/
  straightOut : Matrix τ δ (RatFun (Fin N) ℤ)
  /-- There are at least two pigments. -/
  two_le : 2 ≤ N
  /-- The differential squares to zero. -/
  square_zero : left.down * right.up + rise * fall = 0
  /-- There and back at the straight strands is an involution. -/
  round_sq : straightIn * straightOut * (straightIn * straightOut) = 1
  /-- From the straight strands to the turnbacks nothing is left below the top. -/
  straightIn_fall_cap : ∀ k, k + 2 < N → straightIn * fall * (right.down * right.cap k) = 0
  /-- The middle is as big as the two ends and the straight strands. -/
  card_eq : Fintype.card α + Fintype.card δ + Fintype.card γ = Fintype.card o + Fintype.card τ

namespace BigonEntries

variable {N : ℕ} {ω o α γ τ δ : Type*} [Fintype ω] [Fintype o] [Fintype α] [Fintype γ]
  [Fintype τ] [Fintype δ] [DecidableEq ω] [DecidableEq o] [DecidableEq α] [DecidableEq γ]
  [DecidableEq τ] [DecidableEq δ] (T : BigonEntries N ω o α γ τ δ)

/-- The retraction of the step from `α` to the smoothed resolution. -/
noncomputable def retraction : Matrix o α (RatFun (Fin N) ℤ) :=
  ∑ i ∈ Finset.range (N - 1), T.left.cap i * (T.left.thickOp * T.left.quadCupComb i)

/-- The section of the step from the smoothed resolution to `γ`. -/
noncomputable def sectionMatrix : Matrix γ o (RatFun (Fin N) ℤ) :=
  ∑ i ∈ Finset.range (N - 1), T.right.quadComb i * T.right.thickOp * T.right.cup i

/-- The retraction is a left inverse of the first differential. -/
theorem down_mul_retraction : T.left.down * T.retraction = 1 := by
  rw [retraction, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc T.left.down]
  exact T.left.sum_down_cap_mul_quadCupComb T.two_le

/-- The section is a right inverse of the second differential. -/
theorem sectionMatrix_mul_up : T.sectionMatrix * T.right.up = 1 := by
  rw [sectionMatrix, Matrix.sum_mul]
  simp only [Matrix.mul_assoc _ (T.right.cup _) T.right.up]
  exact T.right.sum_quadComb_mul_cup_up T.two_le

/-- Only the first dual combination meets the straight strands. -/
theorem straightIn_fall_quadComb {i : ℕ} (hi : 1 ≤ i) :
    T.straightIn * T.fall * T.right.quadComb i = 0 := by
  rw [CurlEntries.quadComb, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hk : p - (i + 1) + 2 < N := by
    have := Finset.mem_Icc.1 hp
    omega
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, T.straightIn_fall_cap _ hk, Matrix.zero_mul, smul_zero]

/-- **The cross term vanishes.** -/
theorem cross_eq_zero :
    T.straightIn * T.fall * T.sectionMatrix * (T.retraction * T.rise * T.straightOut) = 0 := by
  have key : T.straightIn * T.fall * T.sectionMatrix * T.retraction = 0 := by
    rw [sectionMatrix, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [retraction, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h : T.right.cup 0 * T.left.cap j = 0 := by
        rw [T.cup_eq]
        exact T.left.cup_mul_cap_of_lt (by have := Finset.mem_range.1 hj; omega)
      simp only [Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc (T.right.cup 0) (T.left.cap j), h, Matrix.zero_mul,
        Matrix.mul_zero]
    · simp only [← Matrix.mul_assoc]
      simp only [T.straightIn_fall_quadComb hi, Matrix.zero_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, key, Matrix.zero_mul, Matrix.zero_mul]

/-- There and back at the straight strands. -/
noncomputable def round : Matrix δ δ (RatFun (Fin N) ℤ) :=
  T.straightIn * T.straightOut

/-- The component of the inclusion of the straight strands at the smoothed resolution; the one at
the square is `straightIn`. -/
noncomputable def inSmooth : Matrix δ o (RatFun (Fin N) ℤ) :=
  -(T.straightIn * T.fall * T.sectionMatrix)

/-- The projection to the straight strands at the smoothed resolution. -/
noncomputable def outSmooth : Matrix o δ (RatFun (Fin N) ℤ) :=
  -(T.retraction * T.rise * (T.straightOut * T.round))

/-- The projection to the straight strands at the square. -/
noncomputable def outThick : Matrix τ δ (RatFun (Fin N) ℤ) :=
  T.straightOut * T.round

/-- The homotopy to `α` at the smoothed resolution. -/
noncomputable def retSmooth : Matrix o α (RatFun (Fin N) ℤ) :=
  T.retraction - T.outSmooth * (T.inSmooth * T.retraction)

/-- The homotopy to `α` at the square. -/
noncomputable def retThick : Matrix τ α (RatFun (Fin N) ℤ) :=
  -(T.outThick * (T.inSmooth * T.retraction))

/-- The homotopy from `γ` at the smoothed resolution. -/
noncomputable def secSmooth : Matrix γ o (RatFun (Fin N) ℤ) :=
  T.sectionMatrix - T.sectionMatrix * T.outSmooth * T.inSmooth -
    T.sectionMatrix * T.retSmooth * T.left.down

/-- The homotopy from `γ` at the square. -/
noncomputable def secThick : Matrix γ τ (RatFun (Fin N) ℤ) :=
  -(T.sectionMatrix * T.outSmooth * T.straightIn) - T.sectionMatrix * T.retSmooth * T.rise

/-- **The contraction of the local complex to the straight strands.** -/
theorem contraction :
    let d₁ := fromCols T.left.down T.rise
    let d₂ := fromRows T.right.up T.fall
    let i := fromCols T.inSmooth T.straightIn
    let p := fromRows T.outSmooth T.outThick
    let u₁ := fromRows T.retSmooth T.retThick
    let u₂ := fromCols T.secSmooth T.secThick
    i * d₂ = 0 ∧ d₁ * p = 0 ∧ i * p = 1 ∧ d₁ * u₁ = 1 ∧ u₂ * d₂ = 1 ∧ i * u₁ = 0 ∧ u₂ * u₁ = 0 ∧
      u₂ * p = 0 ∧ u₁ * d₁ + p * i + d₂ * u₂ = 1 := by
  intro d₁ d₂ i p u₁ u₂
  set s₁ := fromRows T.retraction (0 : Matrix τ α (RatFun (Fin N) ℤ)) with hs₁def
  set t₂ := fromCols T.sectionMatrix (0 : Matrix γ τ (RatFun (Fin N) ℤ)) with ht₂def
  set i₀ := fromCols (0 : Matrix δ o (RatFun (Fin N) ℤ)) T.straightIn with hi₀
  set p₀ := fromRows (0 : Matrix o δ (RatFun (Fin N) ℤ)) T.straightOut with hp₀
  have hd : d₁ * d₂ = 0 := (fromCols_mul_fromRows _ _ _ _).trans T.square_zero
  have hs : d₁ * s₁ = 1 := by
    simp only [d₁, s₁, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, T.down_mul_retraction]
  have ht : t₂ * d₂ = 1 := by
    simp only [d₂, t₂, fromCols_mul_fromRows, Matrix.zero_mul, add_zero, T.sectionMatrix_mul_up]
  have hX : i₀ * ((1 : Matrix (o ⊕ τ) (o ⊕ τ) (RatFun (Fin N) ℤ)) - d₂ * t₂) *
      (((1 : Matrix (o ⊕ τ) (o ⊕ τ) (RatFun (Fin N) ℤ)) - s₁ * d₁) * p₀) * T.round = 1 := by
    have h := corrected_product T.left.down T.rise T.right.up T.fall T.retraction T.sectionMatrix
      T.straightIn T.straightOut
    rw [T.cross_eq_zero, add_zero] at h
    rw [h]
    exact T.round_sq
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ := exists_contraction d₁ d₂ s₁ t₂ i₀ p₀ T.round hd
    hs ht hX (by simpa [Fintype.card_sum] using T.card_eq)
  have hi : i₀ * ((1 : Matrix (o ⊕ τ) (o ⊕ τ) (RatFun (Fin N) ℤ)) - d₂ * t₂) = i := by
    simp only [i₀, d₂, t₂, i, inSmooth, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      fromCols_mul_fromRows, Matrix.zero_mul, zero_add, mul_fromCols, Matrix.mul_zero]
    ext a (b | b) <;> simp
  have hp : ((1 : Matrix (o ⊕ τ) (o ⊕ τ) (RatFun (Fin N) ℤ)) - s₁ * d₁) * p₀ * T.round = p := by
    simp only [s₁, d₁, p₀, p, outSmooth, outThick, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      fromRows_mul]
    ext (a | a) b <;> simp
  rw [hi] at e₁ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  rw [hp] at e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  have hu₁ : ((1 : Matrix (o ⊕ τ) (o ⊕ τ) (RatFun (Fin N) ℤ)) - p * i) * s₁ = u₁ := by
    simp only [p, i, s₁, u₁, retSmooth, retThick, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, fromRows_mul]
    ext (a | a) b <;> simp
  rw [hu₁] at e₄ e₅ e₆ e₇ e₈ e₉
  have hu₂ : t₂ * ((1 : Matrix (o ⊕ τ) (o ⊕ τ) (RatFun (Fin N) ℤ)) - p * i) *
      ((1 : Matrix (o ⊕ τ) (o ⊕ τ) (RatFun (Fin N) ℤ)) - u₁ * d₁) = u₂ := by
    rw [Matrix.mul_assoc t₂, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc _ u₁ d₁,
      Matrix.sub_mul (1 : Matrix (o ⊕ τ) (o ⊕ τ) (RatFun (Fin N) ℤ)) (p * i) u₁, Matrix.one_mul,
      Matrix.mul_assoc p i u₁, e₆, Matrix.mul_zero, sub_zero]
    simp only [t₂, p, i, u₁, d₁, u₂, secSmooth, secThick, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.zero_mul, add_zero, mul_fromCols]
    ext a (b | b) <;> simp
  rw [hu₂] at e₅ e₇ e₈ e₉
  exact ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩

/-- The middle is the sum of the three images, component by component. -/
theorem sum_relations :
    T.retSmooth * T.left.down + T.outSmooth * T.inSmooth + T.right.up * T.secSmooth = 1 ∧
      T.retSmooth * T.rise + T.outSmooth * T.straightIn + T.right.up * T.secThick = 0 ∧
      T.retThick * T.left.down + T.outThick * T.inSmooth + T.fall * T.secSmooth = 0 ∧
      T.retThick * T.rise + T.outThick * T.straightIn + T.fall * T.secThick = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := T.contraction
  rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul_fromCols, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_inj] at h
  exact h

end BigonEntries

end GlFoam
