import Canon.Lemmas.KhovanovRozansky.FlatStrip
import Canon.Lemmas.KhovanovRozansky.TriangleModel
import Canon.Lemmas.KhovanovRozansky.Twist

/-!
# A chord and a twist that puts a curl into it

A chord of the ball whose left half is bent down and whose right half is bent up, and the twist of
the unit cylinder that turns the points above the plane of the great circle one way and those below
it the other way.  The projection of the twisted chord crosses itself once; this is the example of a
curl move for the tests of movies.
-/

open Set Topology OneCobordism

noncomputable section

namespace KhovanovRozansky.CurlModel

open FlatStrip
open TriangleModel (unitDisc mem_unitDisc)
open Twist (rot sq_rot)

/-- The two ends of the chord. -/
def ends : Bool ↪ ℝ × ℝ where
  toFun b := (if b then 4 / 5 else -4 / 5, 3 / 5)
  inj' := by
    intro b b' h
    cases b <;> cases b' <;> simp [Prod.ext_iff] at h ⊢ <;> linarith

/-- The orientations of the two ends. -/
def signs : Bool → ℤˣ := fun b => if b then 1 else -1

/-- The orientations of the two ends are balanced. -/
theorem signs_balanced : IsBalanced signs := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The only tail is the minus point. -/
theorem eq_tail (t : Tail (OrientedZeroManifold.std 0) (zeroManifold signs signs_balanced)) :
    t = .inr ⟨false, rfl⟩ := by
  rcases t with x | ⟨b, hb⟩
  · exact isEmptyElim x.1
  · cases b
    · rfl
    · exact absurd hb (by decide)

/-- One arc from the minus point to the plus point. -/
def arcObj : OneManifold Bool signs signs_balanced where
  arc :=
    { toFun := fun _ => .inr ⟨true, rfl⟩
      invFun := fun _ => .inr ⟨false, rfl⟩
      left_inv := fun t => (eq_tail t).symm
      right_inv := by
        rintro (x | ⟨b, hb⟩)
        · exact isEmptyElim x.1
        · cases b
          · exact absurd hb (by decide)
          · rfl }
  circles := 0

/-- The point of the chord with the abscissa `x`. -/
def chordPoint (x : ℝ) : (ℝ × ℝ) × ℝ := ((x, 3 / 5), x * (16 / 25 - x ^ 2))

/-- The abscissa of the point with parameter `u`. -/
def abscissa (u : ℝ) : ℝ := -4 / 5 + u * (8 / 5)

/-- The abscissas of the chord: at the ends their squares are `16 / 25`. -/
theorem sq_abscissa (u : unitInterval) : abscissa u ^ 2 ≤ 16 / 25 ∧
    (abscissa u ^ 2 = 16 / 25 ↔ u = 0 ∨ u = 1) := by
  have e : 16 / 25 - abscissa u ^ 2 = 64 / 25 * ((u : ℝ) * (1 - u)) := by rw [abscissa]; ring
  have h := mul_nonneg u.2.1 (sub_nonneg.2 u.2.2)
  refine ⟨by linarith, fun h' => ?_, ?_⟩
  · rcases mul_eq_zero.1 (show (u : ℝ) * (1 - u) = 0 by linarith) with h0 | h0
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext (by simp only [Icc.coe_one]; linarith))
  · rintro (rfl | rfl) <;> norm_num [abscissa]

/-- The chord is a continuously differentiable path. -/
theorem contDiff_chord : ContDiff ℝ 1 fun u => chordPoint (abscissa u) := by
  unfold chordPoint abscissa
  fun_prop

/-- The chord has a velocity that never vanishes. -/
theorem deriv_chord_ne (u : ℝ) : deriv (fun u => chordPoint (abscissa u)) u ≠ 0 := by
  intro h
  have h1 : HasDerivAt abscissa (8 / 5) u :=
    (((hasDerivAt_id u).mul_const (8 / 5 : ℝ)).const_add (-4 / 5)).congr_deriv (one_mul _)
  have h2 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).comp_hasDerivAt u
      (contDiff_chord.differentiable one_ne_zero u).hasDerivAt
  rw [h, map_zero] at h2
  have h3 := h1.unique (show HasDerivAt abscissa 0 u from h2)
  norm_num at h3

/-- The chord. -/
def chord : BallTangle ends signs signs_balanced where
  onCircle i := by cases i <;> norm_num [ends]
  N := arcObj
  emb := arcMap arcObj (fun _ u => chordPoint (abscissa u)) 0
  isEmbedding := isEmbedding_arcMap arcObj rfl _ _
    (fun _ => contDiff_chord.continuous.comp continuous_subtype_val) (by
      intro t t' u u' h
      have h1 : abscissa u = abscissa u' := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) h
      exact ⟨(eq_tail t).trans (eq_tail t').symm,
        Subtype.ext (by simp only [abscissa] at h1; linarith)⟩)
  boundary i := by
    cases i
    · refine (congrArg _ (boundary_inr_of_not_isPlus arcObj (y := (false : Bool)) rfl)).trans ?_
      norm_num [arcMap_inl, chordPoint, ends, abscissa]
    · refine (congrArg _ (boundary_inr_of_isPlus arcObj (y := (true : Bool)) rfl)).trans ?_
      norm_num [arcMap_inl, chordPoint, ends, abscissa]
  interior x hx := by
    obtain ⟨t, u, rfl, h0, h1⟩ := exists_of_notMem_range_boundary arcObj rfl hx
    rw [arcMap_inl]
    have hq : 0 < 16 / 25 - abscissa u ^ 2 := by simp only [abscissa]; nlinarith
    simp only [chordPoint]
    generalize abscissa u = x at hq
    have : (x * (16 / 25 - x ^ 2)) ^ 2 < 16 / 25 - x ^ 2 := by
      nlinarith [mul_pos hq hq, sq_nonneg x, mul_nonneg hq.le (sq_nonneg x)]
    nlinarith
  regular := ⟨fun _ => ⟨fun u => chordPoint (abscissa u), contDiff_chord,
    deriv_chord_ne, fun _ => rfl⟩, fun j => j.elim0⟩

/-- The point of the chord with parameter `u`. -/
def arcPoint (u : unitInterval) : arcObj.space := .inl ⟨.inr ⟨false, rfl⟩, u⟩

theorem exists_arcPoint_eq (y : arcObj.space) : ∃ u, arcPoint u = y := by
  rcases y with ⟨t, u⟩ | ⟨j, -⟩
  · exact ⟨u, by rw [eq_tail t]; rfl⟩
  · exact j.elim0

/-! ### The twist -/

/-- The twist turns a point by an angle that grows with its height. -/
theorem contDiff_rate : ContDiff ℝ 1 fun z : ℝ => 4 * z := by fun_prop

/-- The twist of the unit cylinder at the time `t`. -/
abbrev twist (t : ℝ) : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ := Twist.twist contDiff_rate 1 t

/-- The chord after the twist. -/
def curled : BallTangle ends signs signs_balanced := Twist.twisted contDiff_rate chord le_rfl

/-- The square of the distance from the axis of a point of the chord, twisted or not. -/
theorem sq_chordPoint (x : ℝ) :
    (twist 1 (chordPoint x)).1.1 ^ 2 + (twist 1 (chordPoint x)).1.2 ^ 2 = x ^ 2 + (3 / 5) ^ 2 :=
  sq_rot _ _

/-- The chord is turned at the abscissa `x` by the tangent of half the angle
`x * slope (x ^ 2)`. -/
def slope (X : ℝ) : ℝ := 4 * (16 / 25 - X) ^ 3

theorem twist_chordPoint {x : ℝ} (hx : x ^ 2 ≤ 16 / 25) :
    twist 1 (chordPoint x) = rot (x * slope (x ^ 2)) (chordPoint x) := by
  show rot (Twist.halfTan _ 1 1 (chordPoint x)) _ = _
  rw [Twist.halfTan, chordPoint, max_eq_left (by simp only; linarith), slope]
  congr 1
  ring

/-- The function whose value is one at the squared abscissas of the crossing. -/
def level (X : ℝ) : ℝ := 6 / 5 * slope X + X * slope X ^ 2

/-- That function is decreasing. -/
theorem level_strictAntiOn : StrictAntiOn level (Icc 0 (16 / 25)) := by
  rintro X ⟨hX0, -⟩ Y ⟨-, hY1⟩ hXY
  obtain ⟨a, rfl⟩ : ∃ a, 16 / 25 - a = X := ⟨16 / 25 - X, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, 16 / 25 - b = Y := ⟨16 / 25 - Y, by ring⟩
  have hb : 0 ≤ b := by linarith
  have hab : b < a := by linarith
  have ha : 0 < a := by linarith
  have h1 : b ^ 6 ≤ a ^ 2 * (16 / 25) ^ 4 := by
    rw [show b ^ 6 = b ^ 2 * b ^ 4 by ring]
    exact mul_le_mul (by gcongr) (by gcongr; linarith) (by positivity) (by positivity)
  have h2 : b ^ 6 ≤ a ^ 6 := by gcongr
  have h3 : 0 < (a - b) * (24 / 5 * a ^ 2 - 16 * b ^ 6) :=
    mul_pos (by linarith) (by nlinarith [pow_pos ha 2])
  have h4 : 0 ≤ (16 / 25 - a) * (a ^ 6 - b ^ 6) := mul_nonneg hX0 (by linarith)
  have h5 : 0 ≤ (a - b) * (a * b + b ^ 2) := mul_nonneg (by linarith) (by positivity)
  simp only [level, slope, sub_sub_cancel]
  nlinarith

/-- It takes the value one exactly once. -/
theorem existsUnique_level : ∃ X ∈ Icc (0 : ℝ) (16 / 25), X ≠ 0 ∧
    ∀ Y ∈ Icc (0 : ℝ) (16 / 25), level Y = 1 ↔ Y = X := by
  have hc : Continuous level := by unfold level slope; fun_prop
  obtain ⟨X, hX, h1⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 16 / 25) hc.continuousOn
    (show (1 : ℝ) ∈ Ioo (level (16 / 25)) (level 0) by norm_num [level, slope])
  refine ⟨X, Ioo_subset_Icc_self hX, hX.1.ne', fun Y hY => ⟨fun h => ?_, fun h => h ▸ h1⟩⟩
  exact level_strictAntiOn.injOn hY (Ioo_subset_Icc_self hX) (h.trans h1.symm)

/-- Two different points of the twisted chord have the same projection exactly at the crossing. -/
theorem fst_twist_eq_iff {x y : ℝ} (hx : x ^ 2 ≤ 16 / 25) (hxy : x ≠ y) :
    (twist 1 (chordPoint x)).1 = (twist 1 (chordPoint y)).1 ↔ y = -x ∧ level (x ^ 2) = 1 := by
  have key : x ≠ 0 → ((twist 1 (chordPoint x)).1 = (twist 1 (chordPoint (-x))).1 ↔
      level (x ^ 2) = 1) := by
    intro h0
    rw [twist_chordPoint hx, twist_chordPoint (by rwa [neg_sq]), neg_sq]
    have hp : (1 + (x * slope (x ^ 2)) ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [rot, chordPoint, Prod.ext_iff, neg_mul, neg_sq, div_left_inj' hp, level]
    constructor
    · rintro ⟨h, -⟩
      refine mul_left_cancel₀ h0 ?_
      linear_combination (-1 / 2 : ℝ) * h
    · intro h
      exact ⟨by linear_combination (-2 * x : ℝ) * h, by ring⟩
  constructor
  · intro h
    have hr : x ^ 2 = y ^ 2 := by
      have h1 := sq_chordPoint x
      rw [h, sq_chordPoint] at h1
      linarith
    have hy : y = -x := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hr with h' | h'
      · exact absurd h' hxy
      · linarith
    subst hy
    exact ⟨rfl, (key fun h0 => hxy (by rw [h0, neg_zero])).1 h⟩
  · rintro ⟨rfl, h⟩
    exact (key fun h0 => hxy (by rw [h0, neg_zero])).2 h

/-- The projection of the twisted chord has exactly one double point. -/
theorem exists_doublePoint : ∃ x, {x | ∃ y y', y ≠ y' ∧ (curled.emb y).1 = x ∧
    (curled.emb y').1 = x} ∩ unitDisc = {x} := by
  obtain ⟨X, hX, hX0, hlevel⟩ := existsUnique_level
  have hsq := Real.sq_sqrt hX.1
  have hpos : 0 < √X := Real.sqrt_pos.2 (lt_of_le_of_ne hX.1 hX0.symm)
  have hcross : (twist 1 (chordPoint √X)).1 = (twist 1 (chordPoint (-√X))).1 :=
    (fst_twist_eq_iff (hsq.trans_le hX.2) (by linarith)).2
      ⟨rfl, (hlevel _ (by rwa [hsq])).2 hsq⟩
  refine ⟨(twist 1 (chordPoint √X)).1, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_⟩)⟩
  · rintro _ ⟨⟨y, y', hne, rfl, hy⟩, -⟩
    obtain ⟨u, rfl⟩ := exists_arcPoint_eq y
    obtain ⟨v, rfl⟩ := exists_arcPoint_eq y'
    have huv : abscissa u ≠ abscissa v := fun e => hne (congrArg arcPoint (Subtype.ext (by
      simp only [abscissa] at e
      linarith)))
    obtain ⟨-, h1⟩ := (fst_twist_eq_iff (sq_abscissa u).1 huv).1 hy.symm
    have h2 := (hlevel _ ⟨sq_nonneg _, (sq_abscissa u).1⟩).1 h1
    rw [← hsq] at h2
    show (twist 1 (chordPoint (abscissa u))).1 = _
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h <;> rw [h]
    exact hcross.symm
  · have hu : ∀ x : ℝ, x ^ 2 ≤ 16 / 25 → ∃ u : unitInterval, abscissa u = x := fun x hx => by
      refine ⟨⟨(x + 4 / 5) * (5 / 8), by nlinarith, by nlinarith⟩, ?_⟩
      simp only [abscissa]
      ring
    obtain ⟨u, hu1⟩ := hu √X (hsq.trans_le hX.2)
    obtain ⟨v, hv1⟩ := hu (-√X) (by rw [neg_sq, hsq]; exact hX.2)
    refine ⟨arcPoint u, arcPoint v, fun e => ?_, ?_, ?_⟩
    · have e' : curled.emb (arcPoint u) = curled.emb (arcPoint v) := congrArg _ e
      have := (twist 1).injective (show twist 1 (chordPoint (abscissa u)) =
        twist 1 (chordPoint (abscissa v)) from e')
      have := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) this
      simp only [chordPoint, hu1, hv1] at this
      linarith
    · show (twist 1 (chordPoint (abscissa u))).1 = _
      rw [hu1]
    · show (twist 1 (chordPoint (abscissa v))).1 = _
      rw [hv1, hcross]
  · rw [(mem_unitDisc _).1, sq_chordPoint, hsq]
    linarith [hX.2]

/-- Over the unit disc both chords are one arc. -/
theorem hasArcs (emb : arcObj.space → (ℝ × ℝ) × ℝ)
    (h : ∀ u : unitInterval, (emb (arcPoint u)).1.1 ^ 2 + (emb (arcPoint u)).1.2 ^ 2 =
      abscissa u ^ 2 + (3 / 5) ^ 2) :
    (∀ _ : Fin 1, IsEmbedding arcPoint) ∧
      Pairwise (fun _ _ : Fin 1 => Disjoint (range arcPoint) (range arcPoint)) ∧
      (⋃ _ : Fin 1, range arcPoint) = {y | (emb y).1 ∈ unitDisc} ∧
      ∀ _ : Fin 1, ∀ u, (emb (arcPoint u)).1 ∈ frontier unitDisc ↔ u = 0 ∨ u = 1 := by
  refine ⟨fun _ => IsEmbedding.inl.comp IsEmbedding.sigmaMk,
    fun k l hkl => absurd (Subsingleton.elim k l) hkl, ?_, fun _ u => ?_⟩
  · ext y
    obtain ⟨u, rfl⟩ := exists_arcPoint_eq y
    refine iff_of_true (mem_iUnion.2 ⟨0, u, rfl⟩) ((mem_unitDisc _).1.2 ?_)
    rw [h]
    linarith [(sq_abscissa u).1]
  · rw [(mem_unitDisc _).2, h, ← (sq_abscissa u).2]
    constructor <;> intro <;> linarith

end KhovanovRozansky.CurlModel
