import Canon.Lemmas.KhovanovRozansky.Rasmussen.Differentials
import Canon.Lemmas.KhovanovRozansky.Degree

/-!
# The gradings of Rasmussen's cube of resolutions

The pieces `cubePiece n w i j p` of the cube of resolutions of a braid word over the polynomial
ring on its marks: homological degree `i`, quantum degree `j`, filtration degree at least `p`.

## Main results

* `KhovanovRozansky.Rasmussen.mem_cubePiece_iff`: membership in a piece, by coefficients.
* `KhovanovRozansky.Rasmussen.cubePiece_antitone`, `cubePiece_eq_of_le`,
  `cubePiece_eq_bot_of_lt`: the pieces of a bidegree decrease and form a filtration of finite
  length.
* `KhovanovRozansky.Rasmussen.dPlusPoly_mem_cubePiece`: `d₊` is homogeneous of the triple degree
  `(-1, 2 n + 2, -2)`.
* `KhovanovRozansky.Rasmussen.dTotalPoly_mem_cubePiece`: `d₋ + d_v` raises the homological degree
  by one and preserves the quantum degree and the filtration.
-/

namespace KhovanovRozansky
namespace Rasmussen

section Gradings

open MatrixFactorization

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- Membership in a piece of the cube of resolutions, coefficient by coefficient: a coefficient
at a resolution and a set of the right homological and filtration degrees is homogeneous of the
degree that the quantum degree prescribes, and every other coefficient vanishes. -/
theorem mem_cubePiece_iff (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    z ∈ cubePiece n w i j p ↔ ∀ (ε : Fin w.length → Bool) (I : Finset (Mark w)),
      (cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m →
        HasDegree (z ε I) (j - n * (writhe w + m - 2 * (I.card : ℤ)) - qShift w ε I)) ∧
      (¬(cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m) →
        z ε I = 0) := by
  simp only [cubePiece, Submodule.mem_iInf, Submodule.mem_comap]
  refine forall_congr' fun ε => forall_congr' fun I => ?_
  split_ifs with h
  · simp [h, MvPolynomial.mem_weightedHomogeneousSubmodule, HasDegree, coeff]
  · simp [h, coeff]

/-- The pieces of a fixed bidegree decrease as the filtration degree grows. -/
theorem cubePiece_antitone (i j : ℤ) : Antitone (cubePiece n w i j) := by
  intro p p' hpp' z hz
  rw [mem_cubePiece_iff] at hz ⊢
  intro ε I
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases h' : cubeDegree w ε + I.card - m = i ∧ p' ≤ 2 * (I.card : ℤ) - writhe w - m
    · exact (hz ε I).1 h'
    · rw [(hz ε I).2 h']
      exact HasDegree.zero _
  · exact (hz ε I).2 fun h' => h ⟨h'.1, hpp'.trans h'.2⟩

/-- The filtration of a bidegree stops: past the filtration degree of the full set of marks the
piece is zero. -/
theorem cubePiece_eq_bot_of_lt (i j p : ℤ)
    (hp : 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m < p) :
    cubePiece n w i j p = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [mem_cubePiece_iff] at hz
  rw [Submodule.mem_bot]
  funext ε I
  refine (hz ε I).2 fun h => ?_
  have hcard : I.card ≤ (w.length + 1) * m := by
    have := Finset.card_le_univ I
    simpa [Mark] using this
  have : ((I.card : ℕ) : ℤ) ≤ (((w.length + 1) * m : ℕ) : ℤ) := by exact_mod_cast hcard
  omega

/-- The filtration of a bidegree is exhausted at the filtration degree of the empty set of
marks: below it the piece does not change. -/
theorem cubePiece_eq_of_le (i j p : ℤ) (hp : p ≤ -writhe w - m) :
    cubePiece n w i j p = cubePiece n w i j (-writhe w - m) := by
  ext z
  rw [mem_cubePiece_iff, mem_cubePiece_iff]
  refine forall_congr' fun ε => forall_congr' fun I => ?_
  have h1 : p ≤ 2 * (I.card : ℤ) - writhe w - m := by
    have : (0 : ℤ) ≤ (I.card : ℤ) := Int.natCast_nonneg _
    omega
  have h2 : -writhe w - (m : ℤ) ≤ 2 * (I.card : ℤ) - writhe w - m := by
    have : (0 : ℤ) ≤ (I.card : ℤ) := Int.natCast_nonneg _
    omega
  simp only [h1, h2, and_true]

/-- The second mark of a crossing is the mark `toLex (l, s)` exactly when `l` is the level below
the crossing and `s` is its right position. -/
theorem secondMark_eq_toLex_iff (j : Fin w.length) (l : Fin (w.length + 1)) (s : Fin m) :
    secondMark w j = toLex (l, s) ↔ l = j.succ ∧ s = rightPos (w.get j).1 := by
  simp only [secondMark, below, toLex_inj, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- Distinct crossings have distinct second marks. -/
theorem secondMark_injective : Function.Injective (secondMark w) := by
  intro j j' h
  have h' := (secondMark_eq_toLex_iff w j j'.succ (rightPos (w.get j').1)).mp h
  exact (Fin.succ_injective _ h'.1).symm

/-- The number `2` if the mark `r` is the second mark of a wide edge of the resolution `ε`, and
`0` otherwise: the amount by which the mark `r` shifts the `q`-exponent `qShift` of the sets
that contain it. -/
def wideShift (ε : Fin w.length → Bool) (r : Mark w) : ℤ :=
  if ∃ j, ε j = true ∧ secondMark w j = r then 2 else 0

/-- At the second mark of the `j`-th crossing the shift is `2` for a wide edge and `0` for the
oriented resolution. -/
theorem wideShift_secondMark (ε : Fin w.length → Bool) (j : Fin w.length) :
    wideShift w ε (secondMark w j) = if ε j = true then 2 else 0 := by
  unfold wideShift
  refine if_congr ⟨?_, fun h => ⟨j, h, rfl⟩⟩ rfl rfl
  rintro ⟨j', h, e⟩
  rwa [← secondMark_injective w e]

/-- At a mark that is not the second mark of a crossing the shift is `0`. -/
theorem wideShift_of_forall_ne (ε : Fin w.length → Bool) (r : Mark w)
    (h : ∀ j, secondMark w j ≠ r) : wideShift w ε r = 0 := by
  unfold wideShift
  exact if_neg fun ⟨j, _, e⟩ => h j e

/-- Adding a mark `r` to a set shifts the `q`-exponent by `wideShift w ε r`. -/
theorem qShift_insert (ε : Fin w.length → Bool) (I : Finset (Mark w)) (r : Mark w)
    (hr : r ∉ I) : qShift w ε (insert r I) = qShift w ε I + wideShift w ε r := by
  have key : ((Finset.univ.filter fun j : Fin w.length =>
      ε j = true ∧ secondMark w j ∈ insert r I).card : ℤ)
      = (Finset.univ.filter fun j : Fin w.length => ε j = true ∧ secondMark w j ∈ I).card
        + (if ∃ j, ε j = true ∧ secondMark w j = r then 1 else 0) := by
    by_cases h : ∃ j, ε j = true ∧ secondMark w j = r
    · obtain ⟨j₀, hε, rfl⟩ := h
      have hset : (Finset.univ.filter fun j : Fin w.length =>
          ε j = true ∧ secondMark w j ∈ insert (secondMark w j₀) I)
          = insert j₀ (Finset.univ.filter fun j : Fin w.length =>
            ε j = true ∧ secondMark w j ∈ I) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl (secondMark_injective w h2)
          · exact Or.inr ⟨h1, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hε, Or.inl rfl⟩
          · exact ⟨h1, Or.inr h2⟩
      rw [hset, Finset.card_insert_of_notMem (by simp [hr]), if_pos ⟨j₀, hε, rfl⟩]
      push_cast
      rfl
    · have hset : (Finset.univ.filter fun j : Fin w.length =>
          ε j = true ∧ secondMark w j ∈ insert r I)
          = Finset.univ.filter fun j : Fin w.length => ε j = true ∧ secondMark w j ∈ I := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact absurd ⟨j, h1, h2⟩ h
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, Or.inr h2⟩
      rw [hset, if_neg h, add_zero]
  unfold qShift wideShift
  rw [key]
  split_ifs <;> ring

/-- Removing a mark `r` from a set shifts the `q`-exponent by `-wideShift w ε r`. -/
theorem qShift_erase (ε : Fin w.length → Bool) (I : Finset (Mark w)) (r : Mark w)
    (hr : r ∈ I) : qShift w ε (I.erase r) = qShift w ε I - wideShift w ε r := by
  have h := qShift_insert w ε (I.erase r) r (Finset.notMem_erase r I)
  rw [Finset.insert_erase hr] at h
  rw [h]
  exact eq_sub_iff_add_eq.2 rfl

/-- The sign of the position of a mark in a set is a constant: homogeneous of degree `0`. -/
theorem hasDegree_koszulSign (r : Mark w) (I : Finset (Mark w)) :
    HasDegree (koszulSign r I : MvPolynomial (Mark w) ℚ) 0 := by
  unfold koszulSign
  exact (HasDegree.one.neg.pow _).congr (mul_zero _)

/-- A mark at a level below a crossing, at a position other than the right position of the
crossing, is not the second mark of a crossing. -/
theorem secondMark_ne_of_ne_rightPos (j : Fin w.length) (s : Fin m)
    (hs : s ≠ rightPos (w.get j).1) (j' : Fin w.length) :
    secondMark w j' ≠ toLex (j.succ, s) := by
  intro h
  obtain ⟨e1, e2⟩ := (secondMark_eq_toLex_iff w j' j.succ s).mp h
  have := Fin.succ_injective _ e1
  subst this
  exact hs e2

/-- A mark at the level `0` is not the second mark of a crossing. -/
theorem secondMark_ne_zero (s : Fin m) (j' : Fin w.length) :
    secondMark w j' ≠ toLex (0, s) := fun h =>
  Fin.succ_ne_zero j' ((secondMark_eq_toLex_iff w j' 0 s).mp h).1.symm

/-- The second entry `b` of the Koszul pair at the mark `r`, the marks taking as values their
variables, is homogeneous of degree `2 + wideShift w ε r`: of degree `4` at the second mark of a
wide edge and of degree `2` at every other mark. -/
theorem hasDegree_rowPair_snd (ε : Fin w.length → Bool) (r : Mark w) :
    HasDegree (rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) ε r).2
      (2 + wideShift w ε r) := by
  obtain ⟨l, s, rfl⟩ : ∃ l s, r = toLex (l, s) := ⟨(ofLex r).1, (ofLex r).2, rfl⟩
  induction l using Fin.cases with
  | zero =>
    rw [wideShift_of_forall_ne w ε _ (secondMark_ne_zero w s)]
    rw [rowPair_zero, arcRow]
    exact ((HasDegree.X _).sub (HasDegree.X _)).congr (by ring)
  | succ j =>
    rw [rowPair_succ]
    split_ifs with h1 h2
    · rw [wideShift_of_forall_ne w ε _ (secondMark_ne_of_ne_rightPos w j s
        (h1 ▸ leftPos_ne_rightPos _))]
      simp only [firstRow]
      exact ((((HasDegree.X _).add (HasDegree.X _)).sub (HasDegree.X _)).sub
        (HasDegree.X _)).congr (by ring)
    · have hr : (toLex (j.succ, s) : Mark w) = secondMark w j := by rw [h2]; rfl
      rw [hr, wideShift_secondMark]
      simp only [secondRow]
      cases ε j
      · simpa using (HasDegree.X _).sub (HasDegree.X _)
      · simpa using ((HasDegree.X _).sub (HasDegree.X _)).mul
          ((HasDegree.X _).sub (HasDegree.X _))
    · rw [wideShift_of_forall_ne w ε _ (secondMark_ne_of_ne_rightPos w j s h2)]
      simp only [arcRow]
      exact ((HasDegree.X _).sub (HasDegree.X _)).congr (by ring)

/-- The first entry `a` of the Koszul pair at the mark `r`, the marks taking as values their
variables, is homogeneous of degree `2 n - wideShift w ε r`: of degree `2 n - 2` at the second
mark of a wide edge and of degree `2 n` at every other mark. -/
theorem hasDegree_rowPair_fst (ε : Fin w.length → Bool) (r : Mark w) :
    HasDegree (rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) ε r).1
      (2 * n - wideShift w ε r) := by
  obtain ⟨l, s, rfl⟩ : ∃ l s, r = toLex (l, s) := ⟨(ofLex r).1, (ofLex r).2, rfl⟩
  induction l using Fin.cases with
  | zero =>
    rw [wideShift_of_forall_ne w ε _ (secondMark_ne_zero w s)]
    rw [rowPair_zero, arcRow]
    exact (hasDegree_arcPoly n (HasDegree.X _) (HasDegree.X _)).congr
        (sub_eq_zero.1 (sub_sub_cancel _ _))
  | succ j =>
    rw [rowPair_succ]
    split_ifs with h1 h2
    · rw [wideShift_of_forall_ne w ε _ (secondMark_ne_of_ne_rightPos w j s
        (h1 ▸ leftPos_ne_rightPos _))]
      simp only [firstRow]
      exact ((hasDegree_wideEdgeU₁ n _ _ _ _).add (((HasDegree.X _).mul
        (hasDegree_wideEdgeU₂ n _ _ _ _)).congr (add_sub_cancel _ _))).congr
            (sub_eq_zero.1 (sub_sub_cancel _ _))
    · have hr : (toLex (j.succ, s) : Mark w) = secondMark w j := by rw [h2]; rfl
      rw [hr, wideShift_secondMark]
      simp only [secondRow]
      cases ε j
      · simpa using ((hasDegree_wideEdgeU₂ n _ _ _ _).mul
          ((HasDegree.X _).sub (HasDegree.X _))).congr (sub_add_cancel _ _)
      · simpa using hasDegree_wideEdgeU₂ n _ _ _ _
    · rw [wideShift_of_forall_ne w ε _ (secondMark_ne_of_ne_rightPos w j s h2)]
      simp only [arcRow]
      exact (hasDegree_arcPoly n (HasDegree.X _) (HasDegree.X _)).congr
          (sub_eq_zero.1 (sub_sub_cancel _ _))

/-- The differential `d₊` lowers the homological degree by one, raises the quantum degree by
`2 n + 2` and lowers the filtration degree by two: it is homogeneous of the triple degree
`(-1, 2 n + 2, -2)`. -/
theorem dPlusPoly_mem_cubePiece (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ cubePiece n w i j p) :
    dPlusPoly n w z ∈ cubePiece n w (i - 1) (j + 2 * n + 2) (p - 2) := by
  rw [mem_cubePiece_iff] at hz ⊢
  intro ε I
  rw [show dPlusPoly n w z ε I = _ from dPlus_coeff n w MvPolynomial.X z ε I]
  have hcond : ∀ r ∈ Iᶜ,
      (cubeDegree w ε + (insert r I).card - m = i ∧
        p ≤ 2 * ((insert r I).card : ℤ) - writhe w - m) ↔
      (cubeDegree w ε + I.card - m = i - 1 ∧ p - 2 ≤ 2 * (I.card : ℤ) - writhe w - m) := by
    intro r hr
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hr)]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HasDegree.sum _ _ _ fun r hr => ?_
    have hr' := Finset.mem_compl.mp hr
    refine (((hasDegree_koszulSign w r I).mul (hasDegree_rowPair_snd n w ε r)).mul
      ((hz ε (insert r I)).1 ((hcond r hr).mpr h))).congr ?_
    rw [qShift_insert w ε I r hr', Finset.card_insert_of_notMem hr']
    push_cast
    ring
  · refine Finset.sum_eq_zero fun r hr => ?_
    rw [(hz ε (insert r I)).2 fun h' => h ((hcond r hr).mp h'), mul_zero]

/-- The differential `d₋` raises the homological degree by one, preserves the quantum degree
and raises the filtration degree by two. -/
theorem dMinus_mem_cubePiece (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ cubePiece n w i j p) :
    dMinus n w MvPolynomial.X z ∈ cubePiece n w (i + 1) j (p + 2) := by
  rw [mem_cubePiece_iff] at hz ⊢
  intro ε I
  rw [dMinus_coeff]
  have hcard : ∀ r ∈ I, ((I.erase r).card : ℤ) = I.card - 1 := by
    intro r hr
    rw [Finset.card_erase_of_mem hr, Nat.cast_sub (Finset.card_pos.mpr ⟨r, hr⟩)]
    rfl
  have hcond : ∀ r ∈ I,
      (cubeDegree w ε + (I.erase r).card - m = i ∧
        p ≤ 2 * ((I.erase r).card : ℤ) - writhe w - m) ↔
      (cubeDegree w ε + I.card - m = i + 1 ∧ p + 2 ≤ 2 * (I.card : ℤ) - writhe w - m) := by
    intro r hr
    rw [hcard r hr]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HasDegree.sum _ _ _ fun r hr => ?_
    refine (((hasDegree_koszulSign w r I).mul (hasDegree_rowPair_fst n w ε r)).mul
      ((hz ε (I.erase r)).1 ((hcond r hr).mpr h))).congr ?_
    rw [qShift_erase w ε I r hr, hcard r hr]
    ring
  · refine Finset.sum_eq_zero fun r hr => ?_
    rw [(hz ε (I.erase r)).2 fun h' => h ((hcond r hr).mp h'), mul_zero]

/-- Making the `j`-th crossing a wide edge adds `j` to the wide edges with a property `Q`, when
`j` has the property. -/
theorem card_filter_update_true (ε : Fin w.length → Bool) (j : Fin w.length) (hj : ε j = false)
    (Q : Fin w.length → Prop) [DecidablePred Q] :
    ((Finset.univ.filter fun l => Function.update ε j true l = true ∧ Q l).card : ℤ)
      = (Finset.univ.filter fun l => ε l = true ∧ Q l).card + if Q j then 1 else 0 := by
  by_cases hQ : Q j
  · have hset : (Finset.univ.filter fun l => Function.update ε j true l = true ∧ Q l)
        = insert j (Finset.univ.filter fun l => ε l = true ∧ Q l) := by
      ext l
      by_cases hl : l = j
      · subst hl
        simp [hQ]
      · simp [hl]
    rw [hset, Finset.card_insert_of_notMem (by simp [hj]), if_pos hQ]
    push_cast
    rfl
  · have hset : (Finset.univ.filter fun l => Function.update ε j true l = true ∧ Q l)
        = Finset.univ.filter fun l => ε l = true ∧ Q l := by
      ext l
      by_cases hl : l = j
      · subst hl
        simp [hQ, hj]
      · simp [Function.update_of_ne hl]
    rw [hset, if_neg hQ, add_zero]

/-- The map of the `j`-th crossing raises the homological degree of the resolution by one: the
resolution it starts from has homological degree one less than the resolution it arrives at. -/
theorem cubeDegree_update (ε : Fin w.length → Bool) (j : Fin w.length)
    (hj : ε j = !(w.get j).2) :
    cubeDegree w (Function.update ε j (w.get j).2) = cubeDegree w ε - 1 := by
  unfold cubeDegree
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (a := j) _ (fun l => if ε l = true then
      (if (w.get l).2 = true then (-1 : ℤ) else 1) else 0) (Finset.mem_univ j)]
  have hrest : ∑ l ∈ Finset.univ.erase j, (if Function.update ε j (w.get j).2 l = true then
        (if (w.get l).2 = true then (-1 : ℤ) else 1) else 0)
      = ∑ l ∈ Finset.univ.erase j, (if ε l = true then
        (if (w.get l).2 = true then (-1 : ℤ) else 1) else 0) :=
    Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest, Function.update_self, hj]
  cases (w.get j).2
  · simp
  · simp
    exact neg_add_eq_sub _ _

/-- The map of the `j`-th crossing shifts the `q`-exponent by the degree `2` of `chiFactor`
exactly at the sets where it multiplies by `chiFactor`. -/
theorem qShift_update (ε : Fin w.length → Bool) (I : Finset (Mark w)) (j : Fin w.length)
    (hj : ε j = !(w.get j).2) :
    qShift w (Function.update ε j (w.get j).2) I
      = qShift w ε I + if decide (secondMark w j ∈ I) = (w.get j).2 then 2 else 0 := by
  cases hb : (w.get j).2
  · have hj' : ε j = true := by rw [hj, hb]; rfl
    have hε : Function.update (Function.update ε j false) j true = ε := by
      rw [Function.update_idem, ← hj', Function.update_eq_self]
    have h1 := card_filter_update_true w (Function.update ε j false) j
      (Function.update_self ..) (fun l => secondMark w l ∈ I)
    have h2 := card_filter_update_true w (Function.update ε j false) j
      (Function.update_self ..) (fun l => (w.get l).2 = false)
    simp only [hε] at h1 h2
    unfold qShift
    rw [h1, h2, if_pos hb]
    by_cases hI : secondMark w j ∈ I <;> simp [hI] <;> ring
  · have hj' : ε j = false := by rw [hj, hb]; rfl
    have h1 := card_filter_update_true w ε j hj' (fun l => secondMark w l ∈ I)
    have h2 := card_filter_update_true w ε j hj' (fun l => (w.get l).2 = false)
    unfold qShift
    rw [h1, h2, if_neg (c := (w.get j).2 = false) (by rw [hb]; decide)]
    by_cases hI : secondMark w j ∈ I
    · simp [hI]
      ring
    · simp [hI]

/-- The differential `d_v` raises the homological degree by one and preserves the quantum
degree and the filtration degree. -/
theorem dVert_mem_cubePiece (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ cubePiece n w i j p) :
    dVert w MvPolynomial.X z ∈ cubePiece n w (i + 1) j p := by
  rw [mem_cubePiece_iff] at hz ⊢
  intro ε I
  rw [dVert_apply]
  have hcond : ∀ l : Fin w.length, ε l = !(w.get l).2 →
      ((cubeDegree w (Function.update ε l (w.get l).2) + I.card - m = i ∧
        p ≤ 2 * (I.card : ℤ) - writhe w - m) ↔
      (cubeDegree w ε + I.card - m = i + 1 ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m)) := by
    intro l hl
    rw [cubeDegree_update w ε l hl]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HasDegree.sum _ _ _ fun l _ => ?_
    by_cases hl : ε l = !(w.get l).2
    · rw [if_pos hl]
      have hsign : HasDegree ((-1 : MvPolynomial (Mark w) ℚ) ^ (I.card + wideBefore w ε l)) 0 :=
        (HasDegree.one.neg.pow _).congr (mul_zero _)
      have hfac : HasDegree
          (vertFactor w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) l I)
          (if decide (secondMark w l ∈ I) = (w.get l).2 then 2 else 0) := by
        unfold vertFactor
        split_ifs
        · exact (HasDegree.X _).sub (HasDegree.X _)
        · exact HasDegree.one
      refine ((hsign.mul hfac).mul ((hz _ I).1 ((hcond l hl).mpr h))).congr ?_
      rw [qShift_update w ε I l hl]
      ring
    · rw [if_neg hl]
      exact HasDegree.zero _
  · refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : ε l = !(w.get l).2
    · rw [if_pos hl, (hz _ I).2 fun h' => h ((hcond l hl).mp h'), mul_zero]
    · rw [if_neg hl]

/-- The sum `d₋ + d_v` raises the homological degree by one, preserves the quantum degree and
does not lower the filtration degree: it is a filtered map of degree one. -/
theorem dTotalPoly_mem_cubePiece (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ cubePiece n w i j p) :
    dTotalPoly n w z ∈ cubePiece n w (i + 1) j p := by
  have h : dTotalPoly n w z = dMinus n w MvPolynomial.X z + dVert w MvPolynomial.X z := rfl
  rw [h]
  exact add_mem (cubePiece_antitone n w (i + 1) j (by omega : p ≤ p + 2)
    (dMinus_mem_cubePiece n w i j p z hz)) (dVert_mem_cubePiece n w i j p z hz)

end Gradings

end Rasmussen
end KhovanovRozansky
