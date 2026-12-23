/-
The Kontsevich integral of descending strands in the plane `y = 0`: the chords, their forms, the
coefficients of degree one, and the coefficients of degree two of two chords that live at
separate heights, with the values for three strands that move one after the other.
-/
import Canon.Kontsevich.StringLink
import Canon.Lemmas.Kontsevich.PlanarStrandsChords

/-!
# The Kontsevich integral of descending strands in the plane `y = 0`

The strands of `TangleB.planarStrands` descend at constant speed in the plane `y = 0`, the
`i`-th one with the real position `x i`.  At each level there is one chord for every pair of
strands, all signs are `-1`, and the form of the chord between the strands `i` and `i'` is
`d log (x i - x i')`.  So the coefficients of the Kontsevich integral are iterated integrals of
these forms over the decreasing sequences of levels, and in degree one they are differences of
logarithms of distances.

The strands of `TangleB.shearStrands` are a product `A · B` of two tangles: in the upper half
`A` only the strand `0` moves, in the lower half `B` only the strand `2`.  The chord between the
strands `0` and `1` has a form only in `A`, the chord between the strands `1` and `2` only in
`B`, and these two chords do not commute in the algebra of diagrams on three strands.  In degree
two the diagram with the first chord above the second has the product of the two coefficients
of degree one, and the diagram with the chords in the other order has the coefficient zero: the
cross term of `Z(A · B) = Z(A) Z(B)`, not that of `Z(B) Z(A)`.

## Main results

* `Kontsevich.stringLinkIntegral.isChord_planarStrands_iff`,
  `Kontsevich.stringLinkIntegral.chordForm_planarStrands`: the chords and their forms.
* `Kontsevich.stringLinkIntegral.coefficient_planarStrands_one`: the coefficient of a chord in
  degree one.
* `Kontsevich.stringLinkIntegral.coefficient_planarStrands_two_of_separated`: two chords on three
  strands whose forms live in the upper and in the lower half of the box.
* `Kontsevich.stringLinkIntegral.coefficient_shearUpper_one`,
  `Kontsevich.stringLinkIntegral.coefficient_shearLower_one`,
  `Kontsevich.stringLinkIntegral.coefficient_shearStrands_one`,
  `Kontsevich.stringLinkIntegral.coefficient_shearStrands_two`,
  `Kontsevich.stringLinkIntegral.coefficient_shearStrands_two_ne_zero`: the values for the
  three strands that move one after the other.
-/

open Set MeasureTheory

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open TangleB

variable {n : ℕ} (h : ℝ) (hh : 0 < h) {x : Fin n → ℝ → ℝ} (hx : IsStrandPositions x)

/-- The derivative of the height along a strand of `TangleB.planarStrands`. -/
theorem deriv_arcHeight_planarStrands (i : Fin n) (s : ℝ) :
    deriv ((planarStrands h hh x hx).arcHeight i) s = -h :=
  (hasDerivAt_planarStrands_height h hh hx i s).deriv

/-- The derivative of the complex coordinate along a strand of `TangleB.planarStrands`. -/
theorem deriv_planar_planarStrands (i : Fin n) (s : ℝ) :
    deriv (planar (planarStrands h hh x hx) i) s = ((deriv (x i) s : ℝ) : ℂ) :=
  (hasDerivAt_planarStrands_planar h hh hx i s).deriv

/-- The strands of `TangleB.planarStrands` run downwards: every point has the sign `-1`. -/
theorem sign_planarStrands (q : Fin n × ℝ) : sign (planarStrands h hh x hx) q = -1 := by
  unfold sign
  rw [deriv_arcHeight_planarStrands, if_pos (neg_lt_zero.mpr hh)]

/-- The regular levels of `TangleB.planarStrands` are the levels strictly between the bottom and
the top of its box. -/
theorem isRegularLevel_planarStrands (τ : ℝ) :
    IsRegularLevel (planarStrands h hh x hx) τ ↔ 0 < τ ∧ τ < h := by
  unfold IsRegularLevel
  refine ⟨fun hτ => ⟨hτ.1, hτ.2.1⟩, fun hτ => ⟨hτ.1, hτ.2, fun i s _ _ => ?_⟩⟩
  rw [deriv_arcHeight_planarStrands]
  exact neg_ne_zero.mpr hh.ne'

/-- The horizontal chords of `TangleB.planarStrands` at the height `τ` join the points of
parameter `1 - τ / h` of two strands, the strand with the smaller number being listed first. -/
theorem isChord_planarStrands_iff (τ : ℝ) (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    IsChord (planarStrands h hh x hx) τ q ↔
      τ ∈ Icc (0 : ℝ) h ∧ q.1.2 = 1 - τ / h ∧ q.2.2 = 1 - τ / h ∧ q.1.1 < q.2.1 :=
  planarStrands_chord_iff h hh hx τ q

/-- The form of the chord that joins two strands of `TangleB.planarStrands` at the height
`τ`. -/
theorem chordForm_planarStrands (i i' : Fin n) (τ : ℝ) :
    chordForm (planarStrands h hh x hx) ((i, 1 - τ / h), (i', 1 - τ / h)) =
      (levelForm h x i i' τ : ℂ) := by
  unfold chordForm slope
  rw [deriv_planar_planarStrands, deriv_planar_planarStrands, deriv_arcHeight_planarStrands,
    deriv_arcHeight_planarStrands]
  exact planarStrands_chordForm h hh hx i i' τ

/-- One chord between two points of two strands has the diagram of the chord between these
strands, and no other diagram with one chord between two strands. -/
theorem isFeetOf_chordWord_iff {i i' : Fin n} (hii' : i ≠ i') (a b : Fin n) (s s' : ℝ) :
    IsFeetOf (fun _ : Fin 1 => ((a, s), (b, s'))) (chordWord i i') ↔ a = i ∧ b = i' := by
  constructor
  · intro hW
    constructor
    · have h1 := ((hW i).2 (0, false)).1 (by simp [chordWord])
      exact h1
    · have h1 := ((hW i').2 (0, true)).1 (by simp [chordWord, hii'.symm])
      exact h1
  · rintro ⟨rfl, rfl⟩ k
    refine ⟨?_, fun f => ?_⟩
    · unfold chordWord
      split_ifs <;> simp
    · rcases f with ⟨j, bb⟩
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      cases bb
      · by_cases h1 : k = a
        · simp [chordWord, foot, h1]
        · by_cases h2 : k = b
          · subst h2
            simp [chordWord, foot, h1, Ne.symm h1]
          · simp [chordWord, foot, h1, h2, Ne.symm h1]
      · by_cases h1 : k = a
        · simp [chordWord, foot, h1, hii'.symm]
        · by_cases h2 : k = b
          · subst h2
            simp [chordWord, foot, h1]
          · simp [chordWord, foot, h1, h2, Ne.symm h2]

/-- The single regular levels of `TangleB.planarStrands`, as families of one level. -/
theorem mem_setOf_strictAnti_isRegularLevel_one (τ : Fin 1 → ℝ) :
    τ ∈ {τ : Fin 1 → ℝ | StrictAnti τ ∧
        ∀ j, IsRegularLevel (planarStrands h hh x hx) (τ j)} ↔ 0 < τ 0 ∧ τ 0 < h := by
  simp only [Set.mem_ofPred_eq, isRegularLevel_planarStrands]
  refine ⟨fun hτ => hτ.2 0, fun hτ => ⟨Subsingleton.strictAnti τ, fun j => ?_⟩⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  exact hτ

/-- **The coefficient of one chord between two descending strands, as an integral.**  In degree
one the chord from the strand `i` to the strand `i'` of `TangleB.planarStrands` has the
coefficient `(2πi)⁻¹ ∫ d log (x i - x i')`, the integral being over the levels. -/
theorem coefficient_planarStrands_one_eq_integral {i i' : Fin n} (hii' : i < i') :
    coefficient (planarStrands h hh x hx) 1 (chordWord i i') =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ τ in Ioo (0 : ℝ) h, (levelForm h x i i' τ : ℂ) := by
  unfold coefficient
  rw [pow_one]
  congr 1
  refine setIntegral_level_comp h (mem_setOf_strictAnti_isRegularLevel_one h hh hx)
    (g := fun t => (levelForm h x i i' t : ℂ)) fun τ hτ => ?_
  have hτ0 := (mem_setOf_strictAnti_isRegularLevel_one h hh hx τ).1 hτ
  have hset : {P : Fin 1 → (Fin n × ℝ) × (Fin n × ℝ) |
      (∀ j, IsChord (planarStrands h hh x hx) (τ j) (P j)) ∧ IsFeetOf P (chordWord i i')} =
      {fun _ => ((i, 1 - τ 0 / h), (i', 1 - τ 0 / h))} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hf⟩
      obtain ⟨-, e1, e2, -⟩ := (isChord_planarStrands_iff h hh hx _ _).1 (hc 0)
      have hP : P = fun _ => (((P 0).1.1, (P 0).1.2), ((P 0).2.1, (P 0).2.2)) := by
        funext j
        rw [Subsingleton.elim j 0]
      rw [hP] at hf
      obtain ⟨e3, e4⟩ := (isFeetOf_chordWord_iff hii'.ne _ _ _ _).1 hf
      rw [hP]
      funext j
      rw [e1, e2, e3, e4]
    · rintro rfl
      refine ⟨fun j => ?_, (isFeetOf_chordWord_iff hii'.ne _ _ _ _).2 ⟨rfl, rfl⟩⟩
      rw [Subsingleton.elim j 0]
      exact (isChord_planarStrands_iff h hh hx _ _).2 ⟨⟨hτ0.1.le, hτ0.2.le⟩, rfl, rfl, hii'⟩
  rw [hset, finsum_mem_singleton, Fin.prod_univ_one, sign_planarStrands, sign_planarStrands,
    chordForm_planarStrands]
  simp only [neg_mul_neg, one_mul]

/-- **The coefficient of one chord between two descending strands.**  In degree one the chord
from the strand `i` to the strand `i'` of `TangleB.planarStrands` has the coefficient
`(2πi)⁻¹ (log d₀ - log d₁)`, where `d₀` and `d₁` are the distances of the two strands at the top
and at the bottom of the box. -/
theorem coefficient_planarStrands_one {i i' : Fin n} (hii' : i < i') :
    coefficient (planarStrands h hh x hx) 1 (chordWord i i') =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((Real.log (x i' 0 - x i 0) - Real.log (x i' 1 - x i 1) : ℝ) : ℂ) := by
  rw [coefficient_planarStrands_one_eq_integral h hh hx hii', integral_levelForm h hh hx hii']

/-- The pairs of decreasing regular levels of `TangleB.planarStrands`. -/
theorem mem_setOf_strictAnti_isRegularLevel_two (τ : Fin 2 → ℝ) :
    τ ∈ {τ : Fin 2 → ℝ | StrictAnti τ ∧
        ∀ j, IsRegularLevel (planarStrands h hh x hx) (τ j)} ↔
      τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h := by
  simp only [Set.mem_ofPred_eq, isRegularLevel_planarStrands]
  constructor
  · rintro ⟨hanti, hreg⟩
    exact ⟨hanti (by decide : (0 : Fin 2) < 1), (hreg 1).1, (hreg 0).2⟩
  · rintro ⟨h10, h1, h0⟩
    refine ⟨Fin.strictAnti_iff_succ_lt.2 fun i => ?_, fun j => ?_⟩
    · fin_cases i
      exact h10
    · fin_cases j
      · exact ⟨h1.trans h10, h0⟩
      · exact ⟨h1, h10.trans h0⟩

/-! ### Two chords on three strands -/

section Three

variable {x : Fin 3 → ℝ → ℝ} (hx : IsStrandPositions x)

/-- Two chords between three strands, the chord `0` above the chord `1`, have the diagram in
which the chord from the strand `0` to the strand `1` stands above the chord from the strand `1`
to the strand `2` exactly when these are the strands that they join. -/
theorem isFeetOf_chord01_chord12_iff {s₀ s₁ : ℝ} (hs : s₀ < s₁) (a₀ b₀ a₁ b₁ : Fin 3) :
    IsFeetOf (![((a₀, s₀), (b₀, s₀)), ((a₁, s₁), (b₁, s₁))] :
        Fin 2 → (Fin 3 × ℝ) × (Fin 3 × ℝ))
        ![[(0, false)], [(0, true), (1, false)], [(1, true)]] ↔
      a₀ = 0 ∧ b₀ = 1 ∧ a₁ = 1 ∧ b₁ = 2 := by
  constructor
  · intro hW
    exact ⟨((hW 0).2 (0, false)).1 (by simp), ((hW 1).2 (0, true)).1 (by simp),
      ((hW 1).2 (1, false)).1 (by simp), ((hW 2).2 (1, true)).1 (by simp)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ i
    fin_cases i
    · refine ⟨by simp, fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]
    · refine ⟨by simp [foot, hs], fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]
    · refine ⟨by simp, fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]

/-- Two chords between three strands, the chord `0` above the chord `1`, have the diagram in
which the chord from the strand `1` to the strand `2` stands above the chord from the strand `0`
to the strand `1` exactly when these are the strands that they join. -/
theorem isFeetOf_chord12_chord01_iff {s₀ s₁ : ℝ} (hs : s₀ < s₁) (a₀ b₀ a₁ b₁ : Fin 3) :
    IsFeetOf (![((a₀, s₀), (b₀, s₀)), ((a₁, s₁), (b₁, s₁))] :
        Fin 2 → (Fin 3 × ℝ) × (Fin 3 × ℝ))
        ![[(1, false)], [(0, false), (1, true)], [(0, true)]] ↔
      a₀ = 1 ∧ b₀ = 2 ∧ a₁ = 0 ∧ b₁ = 1 := by
  constructor
  · intro hW
    exact ⟨((hW 1).2 (0, false)).1 (by simp), ((hW 2).2 (0, true)).1 (by simp),
      ((hW 0).2 (1, false)).1 (by simp), ((hW 1).2 (1, true)).1 (by simp)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ i
    fin_cases i
    · refine ⟨by simp, fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]
    · refine ⟨by simp [foot, hs], fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]
    · refine ⟨by simp, fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]

/-- The sum over the pairings of `TangleB.planarStrands` on three strands, at two decreasing
regular levels, with the diagram of two chords that join given strands: the product of the forms
of the two chords, as soon as these two chords are the only pairing with that diagram. -/
theorem finsum_pairings_two {τ : Fin 2 → ℝ} (hτ : τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h)
    {W : Fin 3 → List (Fin 2 × Bool)} {a₀ b₀ a₁ b₁ : Fin 3} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁)
    (hW : ∀ {s₀ s₁ : ℝ}, s₀ < s₁ → ∀ a b a' b' : Fin 3,
      IsFeetOf (![((a, s₀), (b, s₀)), ((a', s₁), (b', s₁))] :
        Fin 2 → (Fin 3 × ℝ) × (Fin 3 × ℝ)) W ↔ a = a₀ ∧ b = b₀ ∧ a' = a₁ ∧ b' = b₁) :
    (∑ᶠ P ∈ {P : Fin 2 → (Fin 3 × ℝ) × (Fin 3 × ℝ) |
        (∀ j, IsChord (planarStrands h hh x hx) (τ j) (P j)) ∧ IsFeetOf P W},
      ∏ j, (sign (planarStrands h hh x hx) (P j).1 * sign (planarStrands h hh x hx) (P j).2 *
        chordForm (planarStrands h hh x hx) (P j))) =
      (levelForm h x a₀ b₀ (τ 0) : ℂ) * (levelForm h x a₁ b₁ (τ 1) : ℂ) := by
  have hlt : 1 - τ 0 / h < 1 - τ 1 / h := by
    have := div_lt_div_of_pos_right hτ.1 hh
    linarith
  have hset : {P : Fin 2 → (Fin 3 × ℝ) × (Fin 3 × ℝ) |
      (∀ j, IsChord (planarStrands h hh x hx) (τ j) (P j)) ∧ IsFeetOf P W} =
      {![((a₀, 1 - τ 0 / h), (b₀, 1 - τ 0 / h)), ((a₁, 1 - τ 1 / h), (b₁, 1 - τ 1 / h))]} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hf⟩
      obtain ⟨-, e1, e2, -⟩ := (isChord_planarStrands_iff h hh hx _ _).1 (hc 0)
      obtain ⟨-, e3, e4, -⟩ := (isChord_planarStrands_iff h hh hx _ _).1 (hc 1)
      have hP : P = ![(((P 0).1.1, 1 - τ 0 / h), ((P 0).2.1, 1 - τ 0 / h)),
          (((P 1).1.1, 1 - τ 1 / h), ((P 1).2.1, 1 - τ 1 / h))] := by
        funext j
        fin_cases j
        · exact Prod.ext (Prod.ext rfl e1) (Prod.ext rfl e2)
        · exact Prod.ext (Prod.ext rfl e3) (Prod.ext rfl e4)
      rw [hP] at hf
      obtain ⟨e5, e6, e7, e8⟩ := (hW hlt _ _ _ _).1 hf
      rw [hP, e5, e6, e7, e8]
    · rintro rfl
      refine ⟨fun j => ?_, (hW hlt _ _ _ _).2 ⟨rfl, rfl, rfl, rfl⟩⟩
      fin_cases j
      · exact (isChord_planarStrands_iff h hh hx _ _).2
          ⟨⟨(hτ.2.1.trans hτ.1).le, hτ.2.2.le⟩, rfl, rfl, h₀⟩
      · exact (isChord_planarStrands_iff h hh hx _ _).2
          ⟨⟨hτ.2.1.le, (hτ.1.trans hτ.2.2).le⟩, rfl, rfl, h₁⟩
  rw [hset, finsum_mem_singleton, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sign_planarStrands, sign_planarStrands, chordForm_planarStrands, sign_planarStrands,
    sign_planarStrands, chordForm_planarStrands]
  simp only [neg_mul_neg, one_mul]

/-- **Two chords that live at separate heights.**  Let three strands descend in the plane
`y = 0` in such a way that the strands `0` and `1` keep their distance in the lower half of the
box and the strands `1` and `2` keep theirs in the upper half.  Then, in degree two, the diagram
in which the chord from `0` to `1` stands above the chord from `1` to `2` has as its coefficient
the product of the coefficients of the two chords in degree one, and the diagram with the two
chords in the other order has the coefficient zero. -/
theorem coefficient_planarStrands_two_of_separated
    (hup : ∀ τ, τ ≤ h / 2 → levelForm h x 0 1 τ = 0)
    (hlow : ∀ τ, h / 2 ≤ τ → levelForm h x 1 2 τ = 0) :
    coefficient (planarStrands h hh x hx) 2
        ![[(0, false)], [(0, true), (1, false)], [(1, true)]] =
        coefficient (planarStrands h hh x hx) 1 (chordWord 0 1) *
          coefficient (planarStrands h hh x hx) 1 (chordWord 1 2) ∧
      coefficient (planarStrands h hh x hx) 2
        ![[(1, false)], [(0, false), (1, true)], [(0, true)]] = 0 := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have hf : ∀ t, t ≤ h / 2 → (levelForm h x 0 1 t : ℂ) = 0 := fun t ht => by
    rw [hup t ht, Complex.ofReal_zero]
  have hg : ∀ t, h / 2 ≤ t → (levelForm h x 1 2 t : ℂ) = 0 := fun t ht => by
    rw [hlow t ht, Complex.ofReal_zero]
  constructor
  · rw [coefficient_planarStrands_one_eq_integral h hh hx h01,
      coefficient_planarStrands_one_eq_integral h hh hx h12]
    unfold coefficient
    rw [setIntegral_two_levels_mul_of_separated h
      (mem_setOf_strictAnti_isRegularLevel_two h hh hx)
      (fun τ hτ => finsum_pairings_two h hh hx
        ((mem_setOf_strictAnti_isRegularLevel_two h hh hx τ).1 hτ) h01 h12
        fun {s₀ s₁} hs a b a' b' => isFeetOf_chord01_chord12_iff hs a b a' b') hf hg]
    ring
  · unfold coefficient
    rw [setIntegral_two_levels_eq_zero_of_separated h
      (mem_setOf_strictAnti_isRegularLevel_two h hh hx)
      (fun τ hτ => finsum_pairings_two h hh hx
        ((mem_setOf_strictAnti_isRegularLevel_two h hh hx τ).1 hτ) h12 h01
        fun {s₀ s₁} hs a b a' b' => isFeetOf_chord12_chord01_iff hs a b a' b') hf hg, mul_zero]

end Three

/-! ### Three strands that move one after the other -/

variable (h : ℝ) (hh : 0 < h)

/-- **Degree one of the upper half.**  In the upper half of `TangleB.shearStrands` the chord
between the strands `0` and `1`, whose distance falls from `3/8` to `1/4`, has the coefficient
`(2πi)⁻¹ log (3/2)`, and the chord between the strands `1` and `2`, which keep their distance,
has the coefficient zero. -/
theorem coefficient_shearUpper_one :
    coefficient (shearUpper h hh) 1 ![[(0, false)], [(0, true)], []] =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log (3 / 2) : ℝ) ∧
      coefficient (shearUpper h hh) 1 ![[], [(0, false)], [(0, true)]] = 0 := by
  constructor
  · rw [← chordWord_zero_one, shearUpper,
      coefficient_planarStrands_one_eq_integral h hh _ (by decide),
      (integral_levelForm_shearUpper h hh).1]
  · rw [← chordWord_one_two, shearUpper,
      coefficient_planarStrands_one_eq_integral h hh _ (by decide),
      (integral_levelForm_shearUpper h hh).2, mul_zero]

/-- **Degree one of the lower half.**  In the lower half of `TangleB.shearStrands` the chord
between the strands `0` and `1`, which keep their distance, has the coefficient zero, and the
chord between the strands `1` and `2`, whose distance grows from `1/8` to `1/4`, has the
coefficient `-(2πi)⁻¹ log 2`. -/
theorem coefficient_shearLower_one :
    coefficient (shearLower h hh) 1 ![[(0, false)], [(0, true)], []] = 0 ∧
      coefficient (shearLower h hh) 1 ![[], [(0, false)], [(0, true)]] =
        -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log 2 : ℝ)) := by
  constructor
  · rw [← chordWord_zero_one, shearLower,
      coefficient_planarStrands_one_eq_integral h hh _ (by decide),
      (integral_levelForm_shearLower h hh).1, mul_zero]
  · rw [← chordWord_one_two, shearLower,
      coefficient_planarStrands_one_eq_integral h hh _ (by decide),
      (integral_levelForm_shearLower h hh).2, mul_neg]

/-- **Degree one of the product.**  In `TangleB.shearStrands` the chords between the strands
`0` and `1` and between the strands `1` and `2` have the coefficients of the upper half and of
the lower half: `(2πi)⁻¹ log (3/2)` and `-(2πi)⁻¹ log 2`. -/
theorem coefficient_shearStrands_one :
    coefficient (shearStrands h hh) 1 ![[(0, false)], [(0, true)], []] =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log (3 / 2) : ℝ) ∧
      coefficient (shearStrands h hh) 1 ![[], [(0, false)], [(0, true)]] =
        -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log 2 : ℝ)) := by
  constructor
  · rw [← chordWord_zero_one, shearStrands,
      coefficient_planarStrands_one_eq_integral _ _ _ (by decide),
      (integral_levelForm_shearStrands h hh).1]
  · rw [← chordWord_one_two, shearStrands,
      coefficient_planarStrands_one_eq_integral _ _ _ (by decide),
      (integral_levelForm_shearStrands h hh).2, mul_neg]

/-- **Degree two of a product with chords that do not commute.**  `TangleB.shearStrands` is the
product of its upper half, in which only the strand `0` moves, and its lower half, in which only
the strand `2` moves.  In degree two the coefficient of the diagram in which the chord between
the strands `0` and `1` stands above the chord between the strands `1` and `2` is the product of
the coefficient of the first chord in the upper half and the coefficient of the second chord in
the lower half, and the diagram with the two chords in the other order has the coefficient
zero. -/
theorem coefficient_shearStrands_two :
    coefficient (shearStrands h hh) 2 ![[(0, false)], [(0, true), (1, false)], [(1, true)]] =
        coefficient (shearUpper h hh) 1 ![[(0, false)], [(0, true)], []] *
          coefficient (shearLower h hh) 1 ![[], [(0, false)], [(0, true)]] ∧
      coefficient (shearStrands h hh) 2 ![[(1, false)], [(0, false), (1, true)], [(0, true)]] =
        0 := by
  have h2 := coefficient_planarStrands_two_of_separated (2 * h) (mul_pos two_pos hh)
    isStrandPositions_shearPosition
    (fun τ hτ => levelForm_shearPosition_zero_one h hh (by linarith))
    (fun τ hτ => levelForm_shearPosition_one_two h hh (by linarith))
  rw [chordWord_zero_one, chordWord_one_two] at h2
  refine ⟨?_, h2.2⟩
  rw [(coefficient_shearUpper_one h hh).1, (coefficient_shearLower_one h hh).2,
    ← (coefficient_shearStrands_one h hh).1, ← (coefficient_shearStrands_one h hh).2]
  exact h2.1

/-- The coefficient of the diagram of `TangleB.shearStrands` in which the chord between the
strands `0` and `1` stands above the chord between the strands `1` and `2` is not zero. -/
theorem coefficient_shearStrands_two_ne_zero :
    coefficient (shearStrands h hh) 2 ![[(0, false)], [(0, true), (1, false)], [(1, true)]] ≠
      0 := by
  rw [(coefficient_shearStrands_two h hh).1, (coefficient_shearUpper_one h hh).1,
    (coefficient_shearLower_one h hh).2]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have h1 : ((Real.log (3 / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have h2 : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  exact mul_ne_zero (mul_ne_zero hpi h1) (neg_ne_zero.mpr (mul_ne_zero hpi h2))

end stringLinkIntegral

end Kontsevich

end
