/-
The smooth end position of polygons with squares around the dotted circle.
-/
import Canon.Lemmas.Kirby.DualHandles.AlphaSquare
import Canon.Lemmas.Kirby.DualHandles.MeridianPlace
import Canon.Lemmas.Kirby.DualHandles.Meridians
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Polygon.SmoothParts
import Canon.Lemmas.Knot.PolygonChain.Class
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The end position

An integer polygon with the listed components squares around the circle and the others outside
the box is rounded by a dotted link in which the listed components are meridians, at levels
given by their places, and the others have `3/5 ≤ r`.  The rounding is done linearly, in two
steps, then the squares, now round, are moved to their circles by an isotopy.

## Main results

* `Kirby.DualHandles.IsMeridians.exists_dotted`.
* `Kirby.DualHandles.meridLevel_crossing_ne`: the levels differ.
-/

open PolyLink Real Function Set
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace Kirby.DualHandles

/-- The square is inside the circle. -/
theorem sq_squarePt_le_one (φ : ℝ) : squarePt φ 0 ^ 2 + squarePt φ 1 ^ 2 ≤ 1 := by
  obtain ⟨k, u, hu, rfl⟩ := exists_eq_quarter φ
  rw [squarePt_quarter k (Ico_subset_Icc_self hu)]
  simp only [edgePt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero,
    circlePt_one, cos_add_pi_div_two, sin_add_pi_div_two]
  nlinarith [sin_sq_add_cos_sq ((k : ℝ) * (π / 2)), mul_nonneg hu.1 (sub_nonneg.2 hu.2.le)]

/-! ### Places -/

/-- Strictly outside a box slightly smaller than the one of the normal positions. -/
def IsOutside (Y : R3) : Prop :=
  Y 0 ^ 2 + Y 1 ^ 2 < 1 / 5 ∨ 21 / 5 < Y 0 ^ 2 + Y 1 ^ 2 ∨ 9 / 16 < Y 2 ^ 2

/-- A place of the dotted component during the rounding. -/
def IsCorePlace (Y : R3) : Prop :=
  Y 2 = 0 ∧ 9 / 20 ≤ Y 0 ^ 2 + Y 1 ^ 2 ∧ Y 0 ^ 2 + Y 1 ^ 2 ≤ 1

/-- Outside the box is outside the smaller one. -/
theorem isOutside_of_not_inBox {Y : R3} (h : ¬InBox Y) : IsOutside Y := by
  by_contra hc
  simp only [IsOutside, not_or, not_lt] at hc
  exact h ⟨by linarith [hc.1], by linarith [hc.2.1], by linarith [hc.2.2]⟩

/-- Outside the box the radius is above `3/5`. -/
theorem three_fifths_lt_of_not_inBox {Y : R3} (h : ¬InBox Y) :
    3 / 5 < ‖zPart (ringSphere Y)‖ := by
  have hN : (0 : ℝ) < ‖Y‖ ^ 2 + 1 := by positivity
  have e := norm_sq_eq_horiz Y
  have eh : ‖horiz Y‖ ^ 2 = Y 0 ^ 2 + Y 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, horiz]
    ring
  have key : 25 * ‖horiz Y‖ ^ 2 < 4 * (‖Y‖ ^ 2 + 1) ^ 2 := by
    rw [InBox, not_and_or, not_and_or, not_lt, not_lt, not_lt] at h
    have hz := sq_nonneg (Y 2)
    have hh := sq_nonneg ‖horiz Y‖
    rw [e]
    rcases h with h | h | h
    · rw [← eh] at h
      nlinarith
    · rw [← eh] at h
      nlinarith
    · nlinarith [sq_nonneg (‖horiz Y‖ ^ 2 - 297 / 200)]
  have hw : ‖wPart (ringSphere Y)‖ ^ 2 < 16 / 25 := by
    rw [ringSphere, wPart_toR4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith [norm_sq_parts_ringSphere Y, norm_nonneg (zPart (ringSphere Y))]

/-- The points outside the box have a neighbourhood of points outside with radius above `3/5`. -/
theorem isOpen_outside :
    IsOpen {Y : R3 | IsOutside Y ∧ 3 / 5 < ‖zPart (ringSphere Y)‖} := by
  have hc : Continuous fun Y : R3 => ‖zPart (ringSphere Y)‖ := by
    simp only [ringSphere_eq_swapPairs]
    exact (contDiff_zPart.continuous.comp (Manifold.swapPairs.continuous.comp
      (continuous_subtype_val.comp Knot.contMDiff_stereoInv.continuous))).norm
  have h0 : Continuous fun Y : R3 => Y 0 ^ 2 + Y 1 ^ 2 := by fun_prop
  have h2 : Continuous fun Y : R3 => Y 2 ^ 2 := by fun_prop
  exact ((isOpen_lt h0 continuous_const).union ((isOpen_lt continuous_const h0).union
    (isOpen_lt continuous_const h2))).inter (isOpen_lt continuous_const hc)

/-- Paths in separate places are injective together when they are so on their own. -/
theorem injective_of_places {n : ℕ} (Mer : Fin n → Prop) {G : Fin (n + 1) → ℝ → R3}
    (hcore : ∀ t, IsCorePlace (G 0 t))
    (hcinj : ∀ s t, G 0 s = G 0 t → ∃ k : ℤ, s - t = k * (2 * π))
    (hmer : ∀ i t, Mer i → IsMeridPlace (G i.succ t))
    (hout : ∀ i t, ¬Mer i → IsOutside (G i.succ t))
    (hminj : ∀ i j s t, Mer i → Mer j → G i.succ s = G j.succ t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (hoinj : ∀ i j s t, ¬Mer i → ¬Mer j → G i.succ s = G j.succ t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π)) :
    ∀ i j s t, G i s = G j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hcm : ∀ {Y : R3}, IsCorePlace Y → ¬IsMeridPlace Y := fun {Y} hY hY' => by
    obtain ⟨h1, h2, h3⟩ := hY
    rw [hY'.plane] at h2 h3
    rcases hY'.cross h1 with h | h <;> nlinarith [hY'.left]
  have hco : ∀ {Y : R3}, IsCorePlace Y → ¬IsOutside Y := fun {Y} hY hY' => by
    obtain ⟨h1, h2, h3⟩ := hY
    rw [IsOutside, h1] at hY'
    rcases hY' with h | h | h <;> linarith
  have hmo : ∀ {Y : R3}, IsMeridPlace Y → ¬IsOutside Y := fun {Y} hY hY' => by
    obtain ⟨a1, a2⟩ := abs_le.1 hY.high
    rw [IsOutside, hY.plane] at hY'
    rcases hY' with h | h | h <;> nlinarith [hY.left, hY.right]
  have hcsucc : ∀ s j t, G 0 s ≠ G (Fin.succ j) t := fun s j t e => by
    by_cases hj : Mer j
    · exact hcm (hcore s) (e ▸ hmer j t hj)
    · exact hco (hcore s) (e ▸ hout j t hj)
  intro i j s t e
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact ⟨rfl, hcinj s t e⟩
    | succ j => exact absurd e (hcsucc s j t)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd e.symm (hcsucc t i s)
    | succ j =>
      by_cases hi : Mer i <;> by_cases hj : Mer j
      · exact (hminj i j s t hi hj e).imp_left (congrArg Fin.succ)
      · exact absurd (e ▸ hout j t hj) (hmo (hmer i s hi))
      · exact absurd (e.symm ▸ hout i s hi) (hmo (hmer j t hj))
      · exact (hoinj i j s t hi hj e).imp_left (congrArg Fin.succ)

/-! ### The angles during the move -/

/-- A smooth increasing angle that winds once. -/
structure IsWindingAngle (θ : ℝ → ℝ) : Prop where
  /-- The angle is smooth. -/
  smooth : ContDiff ℝ ∞ θ
  /-- The angle increases. -/
  deriv_pos : ∀ t, 0 < deriv θ t
  /-- The angle winds once. -/
  add_period : ∀ t, θ (t + 2 * π) = θ t + 2 * π

/-- The combination of an angle and the parameter. -/
def moveAngle (θ : ℝ → ℝ) (v t : ℝ) : ℝ := (1 - v) * θ t + v * t

/-- A positive combination of angles winds once and increases. -/
theorem moveAngle_props {θ : ℝ → ℝ} (hW : IsWindingAngle θ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (∀ t, ∃ d, 0 < d ∧ HasDerivAt (moveAngle θ v) d t) ∧
      (∀ t, moveAngle θ v (t + 2 * π) = moveAngle θ v t + 2 * π) ∧
      ∀ s t (m : ℤ), moveAngle θ v s - moveAngle θ v t = m * (2 * π) →
        s - t = m * (2 * π) := by
  obtain ⟨hθs, hθd, hθ⟩ := hW
  have hd : ∀ t, HasDerivAt (moveAngle θ v) ((1 - v) * deriv θ t + v * 1) t := fun t =>
    (((hθs.differentiable (by simp)) t).hasDerivAt.const_mul (1 - v)).add
      ((hasDerivAt_id t).const_mul v)
  have hpos : ∀ t, 0 < (1 - v) * deriv θ t + v * 1 := fun t => by
    rcases hv.2.eq_or_lt with rfl | h
    · norm_num
    · linarith [mul_pos (sub_pos.2 h) (hθd t), hv.1]
  have hper : ∀ t, moveAngle θ v (t + 2 * π) = moveAngle θ v t + 2 * π := fun t => by
    simp only [moveAngle, hθ]; ring
  refine ⟨fun t => ⟨_, hpos t, hd t⟩, hper, fun s t m e => ?_⟩
  have hmono : StrictMono (moveAngle θ v) := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]; exact hpos t
  have hP : Function.Periodic (fun t => moveAngle θ v t - t) (2 * π) := fun t => by
    simp only [hper]; ring
  have := hP.int_mul m t
  exact sub_eq_iff_eq_add'.2 (hmono.injective (by linarith))

/-- The start of the parameter of a moved circle. -/
def placeStart (rev : Bool) : ℝ := if rev then -(π / 4) else 5 * π / 4

/-- The parameter of a moved circle. -/
def placeParam (rev : Bool) (θ : ℝ → ℝ) (v t : ℝ) : ℝ :=
  placeSign rev * moveAngle θ v t + (1 - v) * placeStart rev

/-- A moved circle closes up. -/
theorem periodic_meridPt_placeParam {θ : ℝ → ℝ} (hW : IsWindingAngle θ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (c R r : ℝ) (rev : Bool) :
    Function.Periodic (fun t => meridPt c R r (placeParam rev θ v t)) (2 * π) := fun t => by
  have e : sin (placeParam rev θ v (t + 2 * π)) = sin (placeParam rev θ v t) ∧
      cos (placeParam rev θ v (t + 2 * π)) = cos (placeParam rev θ v t) := by
    simp only [placeParam, (moveAngle_props hW hv).2.1 t]
    set x := moveAngle θ v t
    set b := (1 - v) * placeStart rev
    cases rev <;> simp only [placeSign, if_true, if_false, Bool.false_eq_true]
    · rw [show -1 * (x + 2 * π) + b = -1 * x + b - 2 * π by ring]
      exact ⟨sin_sub_two_pi _, cos_sub_two_pi _⟩
    · rw [show 1 * (x + 2 * π) + b = 1 * x + b + 2 * π by ring]
      exact ⟨sin_add_two_pi _, cos_add_two_pi _⟩
  refine PolyLink.ext3 ?_ (by simp) ?_ <;> simp [e.1, e.2]

/-- A rounded square is the start of its move. -/
theorem squarePlace_arcPt_one (k : ℕ) (rev : Bool) (θ₁ : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    squarePlace k rev (arcPt 1 θ₁ (θ t)) =
      meridPt (movingCentre k 0) (movingRadius k 0) (0 * crossingShift k)
        (placeParam rev θ 0 t) := by
  have h2 : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  have e1 : sin (placeSign rev * θ t + placeStart rev) = √2 / 2 * (sin (θ t) - cos (θ t)) ∧
      cos (placeSign rev * θ t + placeStart rev) =
        placeSign rev * (√2 / 2 * (cos (θ t) + sin (θ t))) := by
    cases rev <;> simp only [placeSign, placeStart, if_true, if_false, Bool.false_eq_true,
      show (5 : ℝ) * π / 4 = π / 4 + π by ring]
    · rw [neg_one_mul, show -θ t + (π / 4 + π) = -(θ t - π / 4) + π by ring, sin_add_pi,
        cos_add_pi, sin_neg, cos_neg, sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four]
      constructor <;> ring
    · rw [one_mul, one_mul, ← sub_eq_add_neg, sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four]
      constructor <;> ring
  obtain ⟨es, ec⟩ := e1
  refine PolyLink.ext3 ?_ ?_ ?_ <;>
    simp [arcPt, placeParam, moveAngle, movingCentre, movingRadius, placeRadius, es, ec]
  · linear_combination (-(2 : ℝ) / 5 * squareSize k * (sin (θ t) - cos (θ t))) * h2
  · linear_combination
      (-(2 : ℝ) / 5 * placeSign rev * squareSize k * (cos (θ t) + sin (θ t))) * h2

/-- The crossings are in the range used. -/
theorem crossing_mem {k : ℕ} (hk : k ≤ 2) : crossing k ∈ Icc (11 / 21 : ℝ) (57 / 100) := by
  have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  constructor <;> simp only [crossing] <;> linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Different places have different levels. -/
theorem meridLevel_crossing_ne {k l : ℕ} (hk : k ≤ 2) (hl : l ≤ 2) (h : k ≠ l) :
    meridLevel (crossing k) ≠ meridLevel (crossing l) := by
  intro e
  obtain ⟨k1, k2⟩ := crossing_mem hk
  obtain ⟨l1, l2⟩ := crossing_mem hl
  have hnn : ∀ c : ℝ, 11 / 21 ≤ c → c ≤ 57 / 100 → 0 ≤ (3 / c ^ 2 - 5) / 4 := fun c c1 c2 => by
    have : 5 * c ^ 2 ≤ 3 := by nlinarith
    have := (le_div_iff₀ (pow_pos (by linarith : 0 < c) 2)).2 this
    linarith
  have e' := (sqrt_inj (hnn _ k1 k2) (hnn _ l1 l2)).1 e
  have e3 : crossing k ^ 2 = crossing l ^ 2 := inv_injective (by linear_combination 4 / 3 * e')
  have e4 := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 e3
  simp only [crossing, sub_right_inj, div_left_inj' (by norm_num : (100 : ℝ) ≠ 0),
    Nat.cast_inj] at e4
  exact h e4

/-- The moving circles are smooth in both variables. -/
theorem contDiff_meridPt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c R r s : E → ℝ}
    (hc : ContDiff ℝ ∞ c) (hR : ContDiff ℝ ∞ R) (hr : ContDiff ℝ ∞ r) (hr1 : ∀ x, |r x| < 1)
    (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ fun x => meridPt (c x) (R x) (r x) (s x) := by
  have hd : ∀ x, 1 - r x * sin (s x) ≠ 0 := fun x => (one_sub_mul_sin_pos (hr1 x) (s x)).ne'
  have hden := contDiff_const.sub (hr.mul hs.sin) (f := fun _ => (1 : ℝ))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, meridPt_zero]
    exact hc.add (hR.mul ((hs.sin.sub hr).div hden hd))
  · simp only [Fin.mk_one, meridPt_one]
    exact contDiff_const
  · simp only [Fin.reduceFinMk, meridPt_two]
    exact hR.mul ((((contDiff_const.sub (hr.pow 2)).sqrt fun x => by
      have := hr1 x
      have h0 : r x ^ 2 < 1 := by nlinarith [sq_abs (r x), abs_nonneg (r x)]
      linarith).mul hs.cos).div hden hd)

/-- A circle run at a moved angle does not stop. -/
theorem deriv_circlePt_ne_zero {φ : ℝ → ℝ} {d t : ℝ} (hφ : HasDerivAt φ d t) (hd : d ≠ 0) :
    deriv (fun t => circlePt (φ t)) t ≠ 0 := by
  intro h0
  have hdiff : DifferentiableAt ℝ (fun t => circlePt (φ t)) t := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · simpa using hφ.differentiableAt.cos
    · simpa using hφ.differentiableAt.sin
    · simp
  have hco : ∀ i, HasDerivAt (fun t => circlePt (φ t) i) 0 t := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
    rw [h0, map_zero] at this
    exact this
  have e0 := (hco 0).unique (hφ.cos.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => circlePt_zero (φ t)))
  have e1 := (hco 1).unique (hφ.sin.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => circlePt_one (φ t)))
  rw [eq_comm, mul_eq_zero] at e0 e1
  have := sin_sq_add_cos_sq (φ t)
  rw [neg_eq_zero] at e0
  rw [e0.resolve_right hd, e1.resolve_right hd] at this
  norm_num at this

/-! ### The end position -/

open Classical in
/-- Each listed component is its square at a piecewise linear angle, with a smooth angle near it. -/
theorem IsMeridians.exists_roundData {n : ℕ} {u : Fin (n + 1) → List IntPoint}
    {ms : List (Fin n × ℕ × Bool)} (hu : IsMeridians u ms) {B : Fin (n + 1) → Set ℝ} {γ : ℝ}
    {q : Fin (n + 1) → ℝ → R3} (hq : Knot.Realises (realLink u) B γ q) (i : Fin n) :
    ∃ (k : ℕ) (rev : Bool) (θ θ₁ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (i ∈ ms.map Prod.fst →
      k ≤ 2 ∧ (i, k, rev) ∈ ms ∧ IsWindingAngle θ ∧ Continuous θ₁ ∧
      (∀ t, θ₁ (t + 2 * π) = θ₁ t + 2 * π) ∧ StrictMono θ₁ ∧
      (∀ t, q i.succ t = squarePlace k rev (squarePt (θ₁ t))) ∧
      (∀ t, |θ t - θ₁ t| ≤ 1 / 40) ∧ ∀ a ∈ Icc (0 : ℝ) 1,
        Knot.LocDir (fun t => blendPt a (θ₁ t)) δ ∧
        Knot.LocDir (fun t => arcPt a (θ₁ t) (θ t)) δ ∧
        ∀ s t, arcPt a (θ₁ s) (θ s) = arcPt a (θ₁ t) (θ t) →
          ∃ k : ℤ, s - t = k * (2 * π)) := by
  by_cases hi : i ∈ ms.map Prod.fst
  · obtain ⟨⟨i', k, rev⟩, hm, rfl⟩ := List.mem_map.1 hi
    obtain ⟨hk, hsq⟩ := hu.meridian _ hm
    have h' := hq.map_component i'.succ (S := squareUnplace k rev)
      (LeftInverse.injective (g := squarePlace k rev) (squarePlace_squareUnplace k rev))
      (squareUnplace_add_smul k rev)
    obtain ⟨θ, θ₁, f1, f2, f3, f4, f5, f6, f7, f8, δ, hδ, f9⟩ :=
      h'.exists_round_concentric (i := 0) (by
        simp only [realLink, hsq, map_meridianSquare, List.map_map]
        rw [show squareUnplace k rev ∘ squarePlace k rev = id from
          funext (squareUnplace_squarePlace k rev), List.map_id])
    exact ⟨k, rev, θ, θ₁, δ, hδ, fun _ => ⟨hk, hm, ⟨f1, f2, f3⟩, f4, f5, f6,
      fun t => by rw [← f7 t, squarePlace_squareUnplace], f8, f9⟩⟩
  · exact ⟨0, false, id, id, 1, one_pos, fun h => absurd h hi⟩

/-- The components that are not listed avoid the box. -/
theorem IsMeridians.not_inBox {n : ℕ} {u : Fin (n + 1) → List IntPoint}
    {ms : List (Fin n × ℕ × Bool)} (hu : IsMeridians u ms) {B : Fin (n + 1) → Set ℝ} {γ : ℝ}
    {q : Fin (n + 1) → ℝ → R3} (hq : Knot.Realises (realLink u) B γ q) (i : Fin n) (t : ℝ)
    (hi : i ∉ ms.map Prod.fst) : ¬InBox (q i.succ t) := by
  obtain ⟨a, b, hg, h1, h2⟩ := (hq.breaks i.succ).exists_gap t
  have hm := hq.mem_edge i.succ a b hg
  rw [realLink, edgeList_map_intPoint, List.mem_map] at hm
  obtain ⟨e, he, hee⟩ := hm
  obtain ⟨ea, eb⟩ := Prod.mk.inj hee
  refine not_inBox_of_outsideBox (hu.outside i hi e he) ?_
  rw [ea, eb]
  exact PolyLink.mem_segment_iff.2 ⟨_, div_nonneg (sub_nonneg.2 h1) (sub_pos.2 hg.2.2.1).le,
    (div_le_one (sub_pos.2 hg.2.2.1)).2 (by linarith), hq.apply_of_gap hg h1 h2.le⟩

open Classical in
/-- Paths outside the box have neighbourhoods outside, with radius above `3/5`. -/
theorem exists_margin {n : ℕ} {Mer : Fin n → Prop} {q : Fin (n + 1) → ℝ → R3}
    (hqc : ∀ i, Continuous (q i)) (hqp : ∀ i, Function.Periodic (q i) (2 * π))
    (hout : ∀ i t, ¬Mer i → ¬InBox (q i.succ t)) :
    ∃ ε', 0 < ε' ∧ ∀ i, ¬Mer i → ∀ Y t, ‖Y - q i.succ t‖ ≤ ε' →
      IsOutside Y ∧ 3 / 5 < ‖zPart (ringSphere Y)‖ := by
  have : ∀ i : Fin n, ∃ e, 0 < e ∧ (¬Mer i → ∀ Y t, ‖Y - q i.succ t‖ ≤ e →
      IsOutside Y ∧ 3 / 5 < ‖zPart (ringSphere Y)‖) := fun i => by
    by_cases hi : Mer i
    · exact ⟨1, one_pos, fun h => absurd hi h⟩
    obtain ⟨e, he, hsub⟩ := ((hqp i.succ).compact_of_continuous Real.two_pi_pos.ne'
      (hqc i.succ)).exists_thickening_subset_open isOpen_outside (by
        rintro _ ⟨t, rfl⟩
        exact ⟨isOutside_of_not_inBox (hout i t hi),
          three_fifths_lt_of_not_inBox (hout i t hi)⟩)
    refine ⟨e / 2, half_pos he, fun _ Y t hY => hsub ?_⟩
    exact Metric.mem_thickening_iff.2 ⟨_, mem_range_self t, by
      rw [dist_eq_norm]; linarith⟩
  choose e he heU using this
  obtain ⟨c, hc, hcle⟩ := Knot.exists_pos_forall_le_of_finite e he
  exact ⟨c, hc, fun i hi Y t hY => heU i hi Y t (hY.trans (hcle i))⟩

/-- The first base path: the dotted component round, the squares round at their linear angles. -/
def roundPath₁ {n : ℕ} (q : Fin (n + 1) → ℝ → R3) (Mer : Fin n → Prop) [DecidablePred Mer]
    (φ : ℝ → ℝ) (k : Fin n → ℕ) (rev : Fin n → Bool) (θ₁ : Fin n → ℝ → ℝ) :
    Fin (n + 1) → ℝ → R3 :=
  Fin.cases (fun t => circlePt (φ t))
    (fun i t => if Mer i then squarePlace (k i) (rev i) (blendPt 1 (θ₁ i t)) else q i.succ t)

/-- The second base path: all the round components at smooth angles. -/
def roundPath₂ {n : ℕ} (q : Fin (n + 1) → ℝ → R3) (Mer : Fin n → Prop) [DecidablePred Mer]
    (φ : ℝ → ℝ) (k : Fin n → ℕ) (rev : Fin n → Bool) (θ₁ θ : Fin n → ℝ → ℝ) :
    Fin (n + 1) → ℝ → R3 :=
  Fin.cases (fun t => circlePt (φ t))
    (fun i t => if Mer i then squarePlace (k i) (rev i) (arcPt 1 (θ₁ i t) (θ i t))
      else q i.succ t)

open Classical in
/-- The rounded link before the circles are moved. -/
theorem IsMeridians.exists_round_link {n : ℕ} {u : Fin (n + 1) → List IntPoint}
    {ms : List (Fin n × ℕ × Bool)} (hu : IsMeridians u ms) (hP : (realLink u).Embedded)
    {L : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)} (hL : Knot.IsRoundedBy (realLink u) L) :
    ∃ (φ : ℝ → ℝ) (k : Fin n → ℕ) (rev : Fin n → Bool) (θ : Fin n → ℝ → ℝ)
      (L₀ : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)), L.IsotopicB L₀ ∧ IsWindingAngle φ ∧
      (∀ t, L₀ 0 t = circlePt (φ t)) ∧
      (∀ i ∈ ms.map Prod.fst, k i ≤ 2 ∧ (i, k i, rev i) ∈ ms ∧ IsWindingAngle (θ i) ∧
        ∀ t, L₀ i.succ t = meridPt (movingCentre (k i) 0) (movingRadius (k i) 0)
          (0 * crossingShift (k i)) (placeParam (rev i) (θ i) 0 t)) ∧
      ∀ i ∉ ms.map Prod.fst, ∀ t,
        IsOutside (L₀ i.succ t) ∧ 3 / 5 < ‖zPart (ringSphere (L₀ i.succ t))‖ := by
  obtain ⟨B, γ, q, hq, hnear⟩ := hL
  set Mer : Fin n → Prop := fun i => i ∈ ms.map Prod.fst with hMer
  have hγ : 0 < γ := hq.pos 0
  have hqloc : ∀ i, Knot.LocDir (q i) (γ / 2) := fun i =>
    (hq.pl i).locDir hγ hq.lt_pi fun x y e => (hq.injective hP i i x y e).2
  -- the dotted component
  have hα : realLink u 0 = [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)] := by
    rw [realLink, hu.alpha, map_alphaSquare]
  obtain ⟨φ, hφs, hφd, hφ2π, δ₀, hδ₀, hφ⟩ := hq.exists_round_square hα
  obtain ⟨-, α₁, -, -, -, -, -, -, hqα, -⟩ := hq.exists_round_concentric hα
  -- the others
  choose k rev θ θ₁ δ hδ hd using hu.exists_roundData hq
  have hk := fun i (h : Mer i) => (hd i h).1
  have hms := fun i (h : Mer i) => (hd i h).2.1
  have hθW := fun i (h : Mer i) => (hd i h).2.2.1
  have hθ₁c := fun i (h : Mer i) => (hd i h).2.2.2.1
  have hθ₁2π := fun i (h : Mer i) => (hd i h).2.2.2.2.1
  have hθ₁m := fun i (h : Mer i) => (hd i h).2.2.2.2.2.1
  have hqm := fun i (h : Mer i) => (hd i h).2.2.2.2.2.2.1
  have hθn := fun i (h : Mer i) => (hd i h).2.2.2.2.2.2.2.1
  have hround := fun i (h : Mer i) => (hd i h).2.2.2.2.2.2.2.2
  have hθs := fun i (h : Mer i) => (hθW i h).smooth
  have hθ2π := fun i (h : Mer i) => (hθW i h).add_period
  have hlevel : ∀ i j, Mer i → Mer j → k i = k j → i = j := fun i j hi hj e =>
    congrArg Prod.fst (List.inj_on_of_nodup_map hu.nodup_level (hms i hi) (hms j hj) e)
  have hout : ∀ i t, ¬Mer i → ¬InBox (q i.succ t) := hu.not_inBox hq
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ : ∃ δ₁, 0 < δ₁ ∧ (δ₁ ≤ δ₀ ∧ δ₁ ≤ γ / 2) ∧ ∀ i, δ₁ ≤ δ i := by
    obtain ⟨c, hc, hcle⟩ := Knot.exists_pos_forall_le_of_finite δ hδ
    exact ⟨min c (min δ₀ (γ / 2)), lt_min hc (lt_min hδ₀ (half_pos hγ)),
      ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩,
      fun i => (min_le_left _ _).trans (hcle i)⟩
  have hmono : ∀ {G : ℝ → R3} {d : ℝ}, Knot.LocDir G d → δ₁ ≤ d → Knot.LocDir G δ₁ :=
    fun {G d} h hle s => by
      obtain ⟨w, m, hm, hw⟩ := h s
      exact ⟨w, m, hm, hw.mono le_rfl (by linarith)⟩
  set p₁ := roundPath₁ q Mer φ k rev θ₁ with hp₁
  set p₂ := roundPath₂ q Mer φ k rev θ₁ θ with hp₂
  have hT : ∀ k rev, Continuous (squarePlace k rev) := fun k rev => by
    unfold squarePlace; fun_prop
  have hC : Continuous circlePt := by unfold circlePt; fun_prop
  have hc₁ : ∀ i, Continuous (p₁ i) := fun i => by
    induction i using Fin.cases with
    | zero => exact hC.comp hφs.continuous
    | succ i =>
      simp only [hp₁, roundPath₁, Fin.cases_succ]
      split_ifs with hi
      · have : Continuous fun t => blendPt 1 (θ₁ i t) := by
          simp only [blendPt, sub_self, zero_smul, zero_add, mul_one]
          exact (hC.comp (hθ₁c i hi)).const_smul (4 / 5 : ℝ)
        exact (hT _ _).comp this
      · exact hq.continuous i.succ
  have hc₂ : ∀ i, Continuous (p₂ i) := fun i => by
    induction i using Fin.cases with
    | zero => exact hC.comp hφs.continuous
    | succ i =>
      simp only [hp₂, roundPath₂, Fin.cases_succ]
      split_ifs with hi
      · have : Continuous fun t => arcPt 1 (θ₁ i t) (θ i t) := by
          simp only [arcPt, sub_self, zero_smul, zero_add, one_smul]
          exact (hC.comp (hθs i hi).continuous).const_smul (4 / 5 : ℝ)
        exact (hT _ _).comp this
      · exact hq.continuous i.succ
  have hCper : ∀ x, circlePt (x + 2 * π) = circlePt x := fun x => by simp [circlePt]
  have hper₁ : ∀ i, Function.Periodic (p₁ i) (2 * π) := fun i t => by
    induction i using Fin.cases with
    | zero => simp [hp₁, roundPath₁, hφ2π, hCper]
    | succ i =>
      simp only [hp₁, roundPath₁, Fin.cases_succ]
      split_ifs with hi
      · simp [blendPt, hθ₁2π i hi, hCper]
      · exact hq.periodic i.succ t
  have hper₂ : ∀ i, Function.Periodic (p₂ i) (2 * π) := fun i t => by
    induction i using Fin.cases with
    | zero => simp [hp₂, roundPath₂, hφ2π, hCper]
    | succ i =>
      simp only [hp₂, roundPath₂, Fin.cases_succ]
      split_ifs with hi
      · simp [arcPt, hθ2π i hi, hCper]
      · exact hq.periodic i.succ t
  have hA : ∀ a i t, Mer i → (1 - a) • q i.succ t + a • p₁ i.succ t =
      squarePlace (k i) (rev i) (blendPt a (θ₁ i t)) := fun a i t hi => by
    simp only [hp₁, roundPath₁, Fin.cases_succ, if_pos hi, hqm i hi t, ← squarePlace_combine]
    congr 1
    simp only [blendPt, sub_self, zero_smul, zero_add, mul_one, smul_smul, mul_comm a]
  have hA' : ∀ (a : ℝ) i t, ¬Mer i → (1 - a) • q i.succ t + a • p₁ i.succ t = q i.succ t :=
    fun a i t hi => by
      simp only [hp₁, roundPath₁, Fin.cases_succ, if_neg hi, ← add_smul, sub_add_cancel, one_smul]
  have hθ₁inj : ∀ i, Mer i → ∀ s t (m : ℤ), θ₁ i s = θ₁ i t + m * (2 * π) →
      s - t = m * (2 * π) := fun i hi s t m e => by
    have hP : Function.Periodic (fun t => θ₁ i t - t) (2 * π) := fun t => by
      simp only [hθ₁2π i hi]; ring
    have := hP.int_mul m t
    exact sub_eq_iff_eq_add'.2 ((hθ₁m i hi).injective (by linarith))
  have h₁ : Knot.NearIso p₁ L := by
    refine Knot.NearIso.of_segment (fun i => hq.continuous i) hc₁ hq.periodic hper₁ hδ₁
      (fun a ha => ?_) (fun a ha i => ?_) hnear
    · refine injective_of_places Mer (fun t => ?_) (fun s t e => ?_) (fun i t hi => ?_)
        (fun i t hi => ?_) (fun i j s t hi hj e => ?_) (fun i j s t hi hj e => ?_)
      · obtain ⟨h1, h2⟩ := (hφ a ha).2.1 t
        refine ⟨h1, h2, ?_⟩
        have hs := sq_squarePt_le_one (α₁ t)
        rw [← hqα t] at hs
        simp only [hp₁, roundPath₁, Fin.cases_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          circlePt_zero, circlePt_one]
        have hcs := sin_sq_add_cos_sq (φ t)
        have ha1 := sub_nonneg.2 ha.2
        nlinarith [mul_nonneg (mul_nonneg ha.1 ha1) (sq_nonneg (q 0 t 0 - cos (φ t))),
          mul_nonneg (mul_nonneg ha.1 ha1) (sq_nonneg (q 0 t 1 - sin (φ t))),
          mul_le_mul_of_nonneg_left hs ha1]
      · exact (hφ a ha).2.2 s t (by simpa [hp₁, roundPath₁] using e)
      · rw [hA a i t hi]
        obtain ⟨b1, b2⟩ := abs_add_blendPt_le ha (θ₁ i t)
        exact isMeridPlace_squarePlace (hk i hi) _ (by simp [blendPt, squarePt, edgePt]) b1 b2
          (one_le_abs_sub_blendPt ha)
      · rw [hA' a i t hi]
        exact isOutside_of_not_inBox (hout i t hi)
      · simp only [hA a i s hi, hA a j t hj] at e
        obtain ⟨hsz, hang⟩ := squarePlace_blendPt_inj ha e
        obtain rfl : i = j := hlevel i j hi hj (by simpa [squareSize] using hsz)
        obtain ⟨m, hm⟩ := hang rfl
        exact ⟨rfl, m, hθ₁inj i hi s t m hm⟩
      · simp only [hA' a i s hi, hA' a j t hj] at e
        exact (hq.injective hP i.succ j.succ s t e).imp_left (Fin.succ_inj.1 ·)
    · induction i using Fin.cases with
      | zero => simpa [hp₁, roundPath₁] using hmono (hφ a ha).1 hδ₁le.1.1
      | succ i =>
        by_cases hi : Mer i
        · simp only [hA a i _ hi]
          exact hmono (locDir_squarePlace (hround i hi a ha).1 _ _) (hδ₁le.2 i)
        · simp only [hA' a i _ hi]
          exact hmono (hqloc i.succ) hδ₁le.1.2
  -- the second step
  have hB : ∀ a i t, Mer i → (1 - a) • p₁ i.succ t + a • p₂ i.succ t =
      squarePlace (k i) (rev i) (arcPt a (θ₁ i t) (θ i t)) := fun a i t hi => by
    simp only [hp₁, hp₂, roundPath₁, roundPath₂, Fin.cases_succ, if_pos hi, ← squarePlace_combine]
    congr 1
    simp only [blendPt, arcPt, sub_self, zero_smul, zero_add, mul_one, one_smul]
  have hB' : ∀ (a : ℝ) i t, ¬Mer i → (1 - a) • p₁ i.succ t + a • p₂ i.succ t = q i.succ t :=
    fun a i t hi => by
      simp only [hp₁, hp₂, roundPath₁, roundPath₂, Fin.cases_succ, if_neg hi, ← add_smul,
        sub_add_cancel, one_smul]
  have hB0 : ∀ (a t : ℝ), (1 - a) • p₁ 0 t + a • p₂ 0 t = circlePt (φ t) := fun a t => by
    simp only [hp₁, hp₂, roundPath₁, roundPath₂, Fin.cases_zero, ← add_smul,
      sub_add_cancel, one_smul]
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hinj₂ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • p₁ i s + a • p₂ i s = (1 - a) • p₁ j t + a • p₂ j t →
        i = j ∧ ∃ m : ℤ, s - t = m * (2 * π) := by
    intro a ha
    refine injective_of_places Mer (fun t => ?_) (fun s t e => ?_) (fun i t hi => ?_)
      (fun i t hi => ?_) (fun i j s t hi hj e => ?_) (fun i j s t hi hj e => ?_)
    · rw [hB0]
      refine ⟨by simp, ?_, ?_⟩ <;> simp [cos_sq_add_sin_sq]
      norm_num
    · rw [hB0, hB0] at e
      exact (hφ 1 h1mem).2.2 s t (by simpa using e)
    · rw [hB a i t hi]
      obtain ⟨b1, b2, b3⟩ := abs_add_arcPt_le ha (hθn i hi t)
      exact isMeridPlace_squarePlace (hk i hi) _ (by simp [arcPt]) b1 b2 b3
    · rw [hB' a i t hi]
      exact isOutside_of_not_inBox (hout i t hi)
    · simp only [hB a i s hi, hB a j t hj] at e
      obtain rfl : i = j := hlevel i j hi hj
        (squarePlace_arcPt_inj (hk i hi) (hk j hj) ha (hθn i hi s) (hθn j hj t) e)
      exact ⟨rfl, (hround i hi a ha).2.2 s t
        ((LeftInverse.injective (squareUnplace_squarePlace _ _)) e)⟩
    · simp only [hB' a i s hi, hB' a j t hj] at e
      exact (hq.injective hP i.succ j.succ s t e).imp_left (Fin.succ_inj.1 ·)
  have hloc₂ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i,
      Knot.LocDir (fun t => (1 - a) • p₁ i t + a • p₂ i t) δ₁ := by
    intro a ha i
    induction i using Fin.cases with
    | zero =>
      simp only [hB0]
      simpa using hmono (hφ 1 h1mem).1 hδ₁le.1.1
    | succ i =>
      by_cases hi : Mer i
      · simp only [hB a i _ hi]
        exact hmono (locDir_squarePlace (hround i hi a ha).2.1 _ _) (hδ₁le.2 i)
      · simp only [hB' a i _ hi]
        exact hmono (hqloc i.succ) hδ₁le.1.2
  obtain ⟨ρ, hρ, ε, hε, H⟩ :=
    Knot.NearIso.of_segment hc₁ hc₂ hper₁ hper₂ hδ₁ hinj₂ hloc₂ h₁
  -- a link that equals the base path on the round components
  obtain ⟨ε', hε', hε'U⟩ := exists_margin (fun i => hq.continuous i) hq.periodic hout
  set A : Fin (n + 1) → Set ℝ := Fin.cases univ fun i => if Mer i then univ else ∅ with hAdef
  have hAcases : ∀ i, A i = univ ∨ A i = ∅ := fun i => by
    induction i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => simp only [hAdef, Fin.cases_succ]; split_ifs <;> simp
  have hinj0 := hinj₂ 1 h1mem
  have hloc0 := hloc₂ 1 h1mem
  simp only [sub_self, zero_smul, one_smul, zero_add] at hinj0 hloc0
  obtain ⟨η, hη, Hη⟩ := Knot.Link.exists_isNear_eqOn hc₂ hper₂ hδ₁ hinj0 hloc0 (A := A)
    (fun i => by rcases hAcases i with h | h <;> simp [h])
    (fun i x => by rcases hAcases i with h | h <;> simp [h])
    (fun i => by
      induction i using Fin.cases with
      | zero =>
        simp only [hp₂, roundPath₂, Fin.cases_zero]
        refine (contDiff_euclidean.2 fun j => ?_).contDiffOn
        fin_cases j
        · simpa using hφs.cos
        · simpa using hφs.sin
        · simpa using contDiff_const
      | succ i =>
        by_cases hi : Mer i
        · simp only [hp₂, roundPath₂, Fin.cases_succ, if_pos hi]
          refine (contDiff_euclidean.2 fun j => ?_).contDiffOn
          have hc := (hθs i hi).cos
          have hs := (hθs i hi).sin
          fin_cases j
          · simp only [Fin.zero_eta, squarePlace_zero, arcPt, sub_self, zero_smul, zero_add,
              one_smul, PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one]
            fun_prop
          · simp [arcPt, contDiff_const]
          · simp only [Fin.reduceFinMk, squarePlace_two, arcPt, sub_self, zero_smul, zero_add,
              one_smul, PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one]
            fun_prop
        · simp only [hAdef, Fin.cases_succ, if_neg hi]
          exact contDiffOn_empty)
    one_pos (fun i x hx => by rcases hAcases i with h | h <;> simp [h] at hx)
    hρ (lt_min hε hε')
  obtain ⟨L₀, hL₀near, hL₀eq, -⟩ := Hη ⟨η / 2, η, half_pos hη, half_lt_self hη⟩ le_rfl
  have hLL₀ : L.IsotopicB L₀ := (H L₀ (hL₀near.mono le_rfl (min_le_left _ _))).symm
  have hL₀0 : ∀ t, L₀ 0 t = circlePt (φ t) := fun t => by
    rw [hL₀eq 0 t trivial]; simp [hp₂, roundPath₂]
  have hL₀m : ∀ i t, Mer i → L₀ i.succ t =
      squarePlace (k i) (rev i) (arcPt 1 (θ₁ i t) (θ i t)) := fun i t hi => by
    rw [hL₀eq i.succ t (by simp [hAdef, hi])]; simp [hp₂, roundPath₂, hi]
  have hL₀o : ∀ i t, ¬Mer i →
      IsOutside (L₀ i.succ t) ∧ 3 / 5 < ‖zPart (ringSphere (L₀ i.succ t))‖ := fun i t hi => by
    have := (hL₀near.1 i.succ t).trans (min_le_right ε ε')
    simp only [hp₂, roundPath₂, Fin.cases_succ, if_neg hi] at this
    exact hε'U i hi _ t this
  refine ⟨φ, k, rev, θ, L₀, hLL₀, ⟨hφs, hφd, hφ2π⟩, hL₀0, fun i hi => ⟨hk i hi, hms i hi,
    hθW i hi, fun t => ?_⟩, fun i hi t => hL₀o i t hi⟩
  rw [hL₀m i t hi, squarePlace_arcPt_one]

/-- The family moving the round components to their circles, by the weight `v`. -/
def moveFamily {n : ℕ} (Mer : Fin n → Prop) [DecidablePred Mer] (L₀ : Fin (n + 1) → ℝ → R3)
    (φ : ℝ → ℝ) (k : Fin n → ℕ) (rev : Fin n → Bool) (θ : Fin n → ℝ → ℝ) (v : ℝ) :
    Fin (n + 1) → ℝ → R3 :=
  Fin.cases (fun t => circlePt (moveAngle φ v t))
    (fun i t => if Mer i then meridPt (movingCentre (k i) v) (movingRadius (k i) v)
      (v * crossingShift (k i)) (placeParam (rev i) (θ i) v t) else L₀ i.succ t)

/-- A link whose round components can be moved to their circles. -/
structure IsRoundPosition {n : ℕ} (Mer : Fin n → Prop) (L₀ : Knot.Link 𝓘(ℝ, R3) R3 (n + 1))
    (φ : ℝ → ℝ) (k : Fin n → ℕ) (θ : Fin n → ℝ → ℝ) : Prop where
  /-- The angle of the dotted component winds once. -/
  core : IsWindingAngle φ
  /-- The angles of the squares wind once. -/
  angle : ∀ i, Mer i → IsWindingAngle (θ i)
  /-- There are three places. -/
  le : ∀ i, Mer i → k i ≤ 2
  /-- The places differ. -/
  level : ∀ i j, Mer i → Mer j → k i = k j → i = j
  /-- The other components are outside. -/
  outside : ∀ i t, ¬Mer i → IsOutside (L₀ i.succ t)

/-- The Möbius parameters stay in the disc. -/
theorem abs_mul_crossingShift_lt {k : ℕ} (hk : k ≤ 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    |v * crossingShift k| < 1 := by
  obtain ⟨c1, c2⟩ := crossing_mem hk
  have hc : |crossingShift k| < 1 := by
    rw [crossingShift, abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_nonneg hv.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans_lt hc

namespace IsRoundPosition

variable {n : ℕ} {Mer : Fin n → Prop} [DecidablePred Mer]
  {L₀ : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)} {φ : ℝ → ℝ} {k : Fin n → ℕ} {θ : Fin n → ℝ → ℝ}

/-- The moved curves close up. -/
theorem periodic_moveFamily (h : IsRoundPosition Mer L₀ φ k θ) (rev : Fin n → Bool) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (i : Fin (n + 1)) :
    Function.Periodic (moveFamily Mer L₀ φ k rev θ v i) (2 * π) := fun t => by
  induction i using Fin.cases with
  | zero =>
    simp only [moveFamily, Fin.cases_zero, (moveAngle_props h.core hv).2.1]
    simp [circlePt]
  | succ i =>
    simp only [moveFamily, Fin.cases_succ]
    split_ifs with hi
    · exact periodic_meridPt_placeParam (h.angle i hi) hv _ _ _ _ t
    · exact L₀.periodic i.succ t

/-- The moved curves do not stop. -/
theorem deriv_moveFamily_ne_zero (h : IsRoundPosition Mer L₀ φ k θ) (rev : Fin n → Bool) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (i : Fin (n + 1)) (t : ℝ) :
    deriv (moveFamily Mer L₀ φ k rev θ v i) t ≠ 0 := by
  induction i using Fin.cases with
  | zero =>
    obtain ⟨d, hd, hd'⟩ := (moveAngle_props h.core hv).1 t
    simpa [moveFamily] using deriv_circlePt_ne_zero hd' hd.ne'
  | succ i =>
    simp only [moveFamily, Fin.cases_succ]
    by_cases hi : Mer i
    · simp only [if_pos hi]
      obtain ⟨d, hd, hd'⟩ := (moveAngle_props (h.angle i hi) hv).1 t
      have hr := abs_mul_crossingShift_lt (h.le i hi) hv
      exact hasDerivAt_meridPt_ne_zero hr ((isMeridPlace_moving (h.le i hi) hv hr 0).1).ne'
        ((hd'.const_mul (placeSign (rev i))).add_const _)
        (mul_ne_zero (by cases rev i <;> norm_num [placeSign]) hd.ne')
    · simp only [if_neg hi]
      exact L₀.deriv_ne_zero i.succ t

/-- The moved curves are disjoint and simple. -/
theorem injective_moveFamily (h : IsRoundPosition Mer L₀ φ k θ) (rev : Fin n → Bool) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : ∀ i j s t,
      moveFamily Mer L₀ φ k rev θ v i s = moveFamily Mer L₀ φ k rev θ v j t →
        i = j ∧ ∃ m : ℤ, s - t = m * (2 * π) := by
  refine injective_of_places Mer (fun t => ?_) (fun s t e => ?_) (fun i t hi => ?_)
    (fun i t hi => ?_) (fun i j s t hi hj e => ?_) (fun i j s t hi hj e => ?_)
  · refine ⟨by simp [moveFamily], ?_, ?_⟩ <;> simp [moveFamily, cos_sq_add_sin_sq]
    norm_num
  · obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (show cos (moveAngle φ v s) = cos (moveAngle φ v t) by
        simpa [moveFamily] using congrArg (fun p : R3 => p 0) e)
      (show sin (moveAngle φ v s) = sin (moveAngle φ v t) by
        simpa [moveFamily] using congrArg (fun p : R3 => p 1) e))
    exact ⟨m, (moveAngle_props h.core hv).2.2 s t m (by linarith)⟩
  · simp only [moveFamily, Fin.cases_succ, if_pos hi]
    exact (isMeridPlace_moving (h.le i hi) hv (abs_mul_crossingShift_lt (h.le i hi) hv) _).2
  · simpa [moveFamily, hi] using h.outside i t hi
  · simp only [moveFamily, Fin.cases_succ, if_pos hi, if_pos hj] at e
    have hr := abs_mul_crossingShift_lt (h.le i hi) hv
    obtain rfl : i = j := h.level i j hi hj (movingCircle_inj (h.le i hi) (h.le j hj) hv hr
      (abs_mul_crossingShift_lt (h.le j hj) hv) e)
    obtain ⟨m, hm⟩ := meridPt_inj hr (isMeridPlace_moving (h.le i hi) hv hr 0).1.ne' e
    have hprops := (moveAngle_props (h.angle i hi) hv).2.2 s t
    cases hrev : rev i <;> simp only [placeParam, hrev, placeSign, if_true, if_false,
      Bool.false_eq_true] at hm
    · refine ⟨rfl, -m, hprops (-m) ?_⟩
      push_cast
      linarith
    · exact ⟨rfl, m, hprops m (by linarith)⟩
  · simp only [moveFamily, Fin.cases_succ, if_neg hi, if_neg hj] at e
    exact (L₀.injective e).imp_left (Fin.succ_inj.1 ·)

/-- The moved curves depend smoothly on a weight in the interval. -/
theorem contDiff_moveFamily (h : IsRoundPosition Mer L₀ φ k θ) (rev : Fin n → Bool) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσI : ∀ v, σ v ∈ Icc (0 : ℝ) 1) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => moveFamily Mer L₀ φ k rev θ (σ p.1) i p.2 := by
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := hσ.comp contDiff_fst
  induction i using Fin.cases with
  | zero =>
    simp only [moveFamily, Fin.cases_zero]
    have hφ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.2 := h.core.smooth.comp contDiff_snd
    have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => moveAngle φ (σ p.1) p.2 :=
      ((contDiff_const.sub hv).mul hφ').add (hv.mul contDiff_snd)
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · simpa using hm.cos
    · simpa using hm.sin
    · simpa using contDiff_const
  | succ i =>
    simp only [moveFamily, Fin.cases_succ]
    by_cases hi : Mer i
    · simp only [if_pos hi]
      have hθ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => θ i p.2 :=
        (h.angle i hi).smooth.comp contDiff_snd
      refine contDiff_meridPt ?_ ?_ (hv.mul contDiff_const)
        (fun p => abs_mul_crossingShift_lt (h.le i hi) (hσI p.1)) ?_
      · exact ((contDiff_const.sub hv).mul contDiff_const).add (hv.mul contDiff_const)
      · exact ((contDiff_const.sub hv).mul contDiff_const).add (hv.mul contDiff_const)
      · exact (contDiff_const.mul (((contDiff_const.sub hv).mul hθ').add
          (hv.mul contDiff_snd))).add ((contDiff_const.sub hv).mul contDiff_const)
    · simp only [if_neg hi]
      exact (L₀.contDiff i.succ).comp contDiff_snd

/-- The link at the end of the move. -/
theorem exists_moved (h : IsRoundPosition Mer L₀ φ k θ) (rev : Fin n → Bool)
    (h0 : ∀ i t, moveFamily Mer L₀ φ k rev θ 0 i t = L₀ i t) :
    ∃ L₁ : Knot.Link 𝓘(ℝ, R3) R3 (n + 1), L₀.IsotopicB L₁ ∧
      ∀ i t, L₁ i t = moveFamily Mer L₀ φ k rev θ 1 i t := by
  have hσI : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hsm := h.contDiff_moveFamily rev Real.smoothTransition.contDiff hσI
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsm1 : ∀ i, ContDiff ℝ ∞ (moveFamily Mer L₀ φ k rev θ 1 i) := fun i => by
    have := (hsm i).comp (contDiff_const.prodMk contDiff_id) (f := fun t : ℝ => ((1 : ℝ), t))
    simpa [Function.comp_def, Real.smoothTransition.one] using this
  refine ⟨Knot.Link.ofContDiff _ hsm1 (h.periodic_moveFamily rev h1)
    (h.deriv_moveFamily_ne_zero rev h1) (h.injective_moveFamily rev h1), ?_, fun _ _ => rfl⟩
  refine Knot.Link.isotopic_of_curveFamily _ _
    (fun v => moveFamily Mer L₀ φ k rev θ (Real.smoothTransition v)) hsm
    (fun v _ => h.periodic_moveFamily rev (hσI v))
    (fun v _ => h.deriv_moveFamily_ne_zero rev (hσI v))
    (fun v _ => h.injective_moveFamily rev (hσI v)) (fun i t => ?_) fun i t => ?_
  · rw [Real.smoothTransition.zero, h0]
  · rw [Real.smoothTransition.one]
    rfl

end IsRoundPosition

open Classical in
/-- **The smooth end position.**  A link that rounds an embedded polygon in end position is
isotopic to a dotted link whose listed components are meridians and whose others have
`3/5 ≤ r`. -/
theorem IsMeridians.exists_dotted {n : ℕ} {u : Fin (n + 1) → List IntPoint}
    {ms : List (Fin n × ℕ × Bool)} (hu : IsMeridians u ms) (hP : (realLink u).Embedded)
    {L : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)} (hL : Knot.IsRoundedBy (realLink u) L) :
    ∃ L₁ : Knot.Link 𝓘(ℝ, R3) R3 (n + 1), L.IsotopicB L₁ ∧ IsDotted L₁ ∧
      (∀ m ∈ ms, IsMeridian L₁ m.1 (!m.2.2) 0 (meridLevel (crossing m.2.1) : ℂ)) ∧
      ∀ i ∉ ms.map Prod.fst, ∀ t, 3 / 5 ≤ ‖zPart (ringSphere (L₁ i.succ t))‖ := by
  obtain ⟨φ, k, rev, θ, L₀, hLL₀, hφW, hL₀0, hd, hL₀o'⟩ := hu.exists_round_link hP hL
  set Mer : Fin n → Prop := fun i => i ∈ ms.map Prod.fst with hMer
  have hk := fun i (h : Mer i) => (hd i h).1
  have hms := fun i (h : Mer i) => (hd i h).2.1
  have hL₀o : ∀ i t, ¬Mer i →
      IsOutside (L₀ i.succ t) ∧ 3 / 5 < ‖zPart (ringSphere (L₀ i.succ t))‖ :=
    fun i t hi => hL₀o' i hi t
  have hpos : IsRoundPosition Mer L₀ φ k θ :=
    ⟨hφW, fun i hi => (hd i hi).2.2.1, hk, fun i j hi hj e =>
      congrArg Prod.fst (List.inj_on_of_nodup_map hu.nodup_level (hms i hi) (hms j hj) e),
      fun i t hi => (hL₀o i t hi).1⟩
  obtain ⟨L₁, hiso, hval⟩ := hpos.exists_moved rev fun i t => by
    induction i using Fin.cases with
    | zero => simp [moveFamily, moveAngle, hL₀0]
    | succ i =>
      by_cases hi : Mer i
      · rw [(hd i hi).2.2.2 t]
        simp [moveFamily, hi]
      · simp [moveFamily, hi]
  have hmer : ∀ i t, Mer i → ringSphere (L₁ i.succ (Knot.Link.flip (!rev i) t)) =
      ringPoint ((Circle.exp t : ℂ), polePoint 1 (meridLevel (crossing (k i)) : ℂ)) := by
    intro i t hi
    have hs : placeParam (rev i) (θ i) 1 (Knot.Link.flip (!rev i) t) = t := by
      cases rev i <;> simp [placeParam, moveAngle, placeSign, Knot.Link.flip]
    rw [hval]
    simp only [moveFamily, Fin.cases_succ, if_pos hi, one_mul, hs, movingCentre, movingRadius,
      sub_self, zero_mul, zero_add]
    obtain ⟨c1, c2⟩ := crossing_mem (hk i hi)
    exact ringSphere_meridPt c1 c2 t
  have hlev : ∀ i, Mer i → 1 < ‖((meridLevel (crossing (k i)) : ℝ) : ℂ)‖ ∧
      ‖((meridLevel (crossing (k i)) : ℝ) : ℂ)‖ < 13 / 10 := fun i hi => by
    obtain ⟨c1, c2⟩ := crossing_mem (hk i hi)
    rw [Complex.norm_of_nonneg (le_trans zero_le_one (meridLevel_mem c1 c2).1.le)]
    exact meridLevel_mem c1 c2
  refine ⟨L₁, hLL₀.trans hiso, ⟨fun t => ?_, fun i t => ?_⟩, fun m hm => ?_, fun i hi t => ?_⟩
  · rw [hval]
    simp [moveFamily, moveAngle]
  · by_cases hi : Mer i
    · have e := hmer i (Knot.Link.flip (!rev i) t) hi
      rw [Knot.Link.flip_flip] at e
      rw [e]
      obtain ⟨l1, -⟩ := hlev i hi
      set y : ℂ := ((meridLevel (crossing (k i)) : ℝ) : ℂ)
      have hc : ((Circle.exp (Knot.Link.flip (!rev i) t) : ℂ), polePoint 1 y) ∈ coordRing :=
        mem_coordRing_polePoint (Circle.norm_coe _) y
      rw [norm_zPart_ringPoint hc.1 (height_mem_Ioo_of_mem_coordRing hc)]
      refine half_lt_rad ?_ (height_mem_Ioo_of_mem_coordRing hc).2
      show 0 < 1 * (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)
      have hy : 0 < ‖y‖ ^ 2 - 1 := by nlinarith
      positivity
    · rw [hval]
      simp only [moveFamily, Fin.cases_succ, if_neg hi]
      linarith [(hL₀o i t hi).2]
  · obtain ⟨i, k', rev'⟩ := m
    have hi : Mer i := List.mem_map.2 ⟨_, hm, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj
      (List.inj_on_of_nodup_map hu.nodup (hms i hi) hm rfl)).2
    exact ⟨(hlev i hi).1, (hlev i hi).2, fun t => by rw [add_zero]; exact hmer i t hi⟩
  · rw [hval]
    simp only [moveFamily, Fin.cases_succ, if_neg (show ¬Mer i from hi)]
    exact (hL₀o i t hi).2.le

end Kirby.DualHandles

end
