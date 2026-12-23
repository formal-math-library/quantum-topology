/-
A family of thickened bodies for the charts of a drawn ribbon graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Model.CollarShape
import Canon.Lemmas.Jordan.Arc
import Mathlib.Topology.Order.IntermediateValue

/-!
# The bodies at the levels between `5 / 8` and `11 / 16`

At the level `h` the body in the chart of a vertex is bounded by the planes at height `± h` and,
in the direction of the legs, by the roll of radius `height h`; the body of an edge runs between
the rolls of its two ends. Both are images of fixed boxes under coordinates that are continuous in
the level, agree on the mouths of the legs and leave the places of the loops fixed.

## Main definitions

* `LatticeConjectures.Skein.bodyPoint`, `LatticeConjectures.Skein.bandPoint`: the coordinates.
* `LatticeConjectures.Skein.bodyTop`: the end of a body towards the legs.
* `LatticeConjectures.Skein.bodySet`, `LatticeConjectures.Skein.bandSet`: the bodies, with their
  open versions, and `LatticeConjectures.Skein.bandSlab`.

## Main results

* `LatticeConjectures.Skein.image_bodyPoint`, `LatticeConjectures.Skein.image_bandPoint`: the
  images of the boxes, closed and open.
* `LatticeConjectures.Skein.ThickGraph.bandMap_bandPoint_tail`: the mouths agree.
-/

open Real Set CombinatorialMapB
open Function (invFunOn invFunOn_mem invFunOn_eq)

noncomputable section

namespace LatticeConjectures.Skein

/-- The levels of the bodies. -/
def bodyLevels : Set ℝ :=
  Icc (5 / 8) (11 / 16)

/-- The levels lie between zero and one. -/
theorem bodyLevels_subset : bodyLevels ⊆ Ioo (0 : ℝ) 1 :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

/-- The growth of a body beyond the lowest level. -/
def bodyMargin (h : ℝ) : ℝ :=
  h - 5 / 8

/-- The growth is small. -/
theorem bodyMargin_mem {h : ℝ} (hh : h ∈ bodyLevels) : bodyMargin h ∈ Icc (0 : ℝ) (1 / 16) :=
  ⟨by simp only [bodyMargin]; linarith [hh.1], by simp only [bodyMargin]; linarith [hh.2]⟩

/-- The coordinate normal to the surface at the parameter `ζ` of the roll of level `h`. -/
def bodyHeight (h ζ : ℝ) : ℝ :=
  squash (roll (height h) (-ζ)).2

/-- The coordinate towards the legs at the parameter `ζ` of the roll of level `h`. -/
def bodyRise (h ζ : ℝ) : ℝ :=
  1 + squash (roll (height h) (-ζ)).1

/-- The end of the body of level `h` towards the legs, over the height `z`. -/
def bodyTop (h z : ℝ) : ℝ :=
  bodyRise h (invFunOn (bodyHeight h) (Icc (-1) 1) z)

/-- The pairs of a level and a parameter give a continuous point of the roll. -/
theorem continuousOn_roll_height :
    ContinuousOn (fun q : ℝ × ℝ => roll (height q.1) (-q.2)) (Ioo 0 1 ×ˢ univ) := by
  have hh : ContinuousOn (fun q : ℝ × ℝ => height q.1) (Ioo 0 1 ×ˢ univ) :=
    continuousOn_height.comp continuous_fst.continuousOn fun q hq =>
      ⟨by linarith [hq.1.1], hq.1.2⟩
  have ht : Continuous fun q : ℝ × ℝ => turning (-q.2) :=
    (contDiff_turning (n := ⊤)).continuous.comp continuous_snd.neg
  exact ((continuous_const.sub (continuous_snd.neg.pow 2)).continuousOn.add
    (hh.mul (continuous_sin.comp ht).continuousOn)).prodMk
      (hh.mul (continuous_cos.comp ht).continuousOn)

/-- The squash is continuous. -/
theorem continuous_squash : Continuous squash :=
  (contDiff_squash (n := ⊤)).continuous

/-- The normal coordinate is continuous in level and parameter. -/
theorem continuousOn_bodyHeight :
    ContinuousOn (fun q : ℝ × ℝ => bodyHeight q.1 q.2) (Ioo 0 1 ×ˢ univ) :=
  continuous_squash.comp_continuousOn continuousOn_roll_height.snd

/-- The coordinate towards the legs is continuous in level and parameter. -/
theorem continuousOn_bodyRise :
    ContinuousOn (fun q : ℝ × ℝ => bodyRise q.1 q.2) (Ioo 0 1 ×ˢ univ) :=
  continuousOn_const.add (continuous_squash.comp_continuousOn continuousOn_roll_height.fst)

/-- At the two ends of the parameters the roll has reached the level. -/
theorem bodyHeight_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    bodyHeight h 1 = h ∧ bodyHeight h (-1) = -h := by
  have hs := squash_height (r := h) ⟨by linarith [hh.1], hh.2⟩
  constructor
  · rw [bodyHeight, roll_of_le le_rfl, hs]
  · rw [bodyHeight, neg_neg, roll_of_ge le_rfl, squash_neg, hs]

/-- The normal coordinate increases along the roll. -/
theorem strictMonoOn_bodyHeight {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (bodyHeight h) (Icc (-1) 1) := by
  intro a ha b hb hab
  refine strictMono_squash (mul_lt_mul_of_pos_left ?_ (height_pos hh))
  exact cos_lt_cos_of_nonneg_of_le_pi (turning_mem_Icc _).1 (turning_mem_Icc _).2
    (strictMonoOn_turning ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith))

/-- The heights of the roll of level `h` are those from `-h` to `h`, the inner ones inner. -/
theorem image_bodyHeight {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    bodyHeight h '' Icc (-1) 1 = Icc (-h) h ∧ bodyHeight h '' Ioo (-1) 1 = Ioo (-h) h := by
  obtain ⟨h₁, h₂⟩ := bodyHeight_one hh
  have hc : ContinuousOn (bodyHeight h) (Icc (-1) 1) :=
    ContinuousOn.comp (g := fun q : ℝ × ℝ => bodyHeight q.1 q.2) (f := fun ζ => (h, ζ))
      (t := Ioo 0 1 ×ˢ univ) continuousOn_bodyHeight
      (continuous_const.prodMk continuous_id).continuousOn
      fun ζ _ => ⟨hh, mem_univ _⟩
  have hm := strictMonoOn_bodyHeight hh
  constructor
  · rw [hc.image_Icc_of_monotoneOn (by norm_num) hm.monotoneOn, h₁, h₂]
  · refine Subset.antisymm (image_subset_iff.2 fun ζ hζ => ?_) ?_
    · have hζ' := Ioo_subset_Icc_self hζ
      exact ⟨h₂ ▸ hm (left_mem_Icc.2 (by norm_num)) hζ' hζ.1,
        lt_of_lt_of_eq (hm hζ' (right_mem_Icc.2 (by norm_num)) hζ.2) h₁⟩
    · have := intermediate_value_Ioo (by norm_num) hc
      rwa [h₁, h₂] at this

/-- Below its end a body is cut at the roll. -/
theorem bodyTop_bodyHeight {h ζ : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    bodyTop h (bodyHeight h ζ) = bodyRise h ζ := by
  rw [bodyTop, (strictMonoOn_bodyHeight hh).injOn.leftInvOn_invFunOn hζ]

/-- The end of a body over the planes at height `± h`. -/
theorem bodyRise_one {h : ℝ} : bodyRise h 1 = 1 + squash 3 ∧ bodyRise h (-1) = 1 + squash 3 := by
  constructor
  · rw [bodyRise, roll_of_le le_rfl]; norm_num
  · rw [bodyRise, neg_neg, roll_of_ge le_rfl]; norm_num

/-- The rise lies between `1` and `2`. -/
theorem bodyRise_mem {h ζ : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    bodyRise h ζ ∈ Ioo (1 : ℝ) 2 := by
  have h₁ := le_roll_fst (height_pos hh).le (-ζ)
  have h₂ : 0 < squash (roll (height h) (-ζ)).1 :=
    squash_zero ▸ strictMono_squash (by nlinarith [hζ.1, hζ.2])
  exact ⟨by simp only [bodyRise]; linarith,
    by simp only [bodyRise]; linarith [(squash_mem_Ioo (roll (height h) (-ζ)).1).2]⟩

/-- The end of a body lies between `1` and `2`. -/
theorem bodyTop_mem {h z : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Icc (-h) h) :
    bodyTop h z ∈ Ioo (1 : ℝ) 2 := by
  rw [← (image_bodyHeight hh).1] at hz
  exact bodyRise_mem hh (invFunOn_mem hz)

/-- The end of a body is continuous in level and height. -/
theorem continuousOn_bodyTop :
    ContinuousOn (fun q : ℝ × ℝ => bodyTop q.1 q.2)
      {q | q.1 ∈ bodyLevels ∧ q.2 ∈ Icc (-q.1) q.1} := by
  set K : Set (ℝ × ℝ) := bodyLevels ×ˢ Icc (-1) 1
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, bodyHeight q.1 q.2)
  have hK : K ⊆ Ioo 0 1 ×ˢ univ := prod_mono bodyLevels_subset (subset_univ _)
  have hΦ : ContinuousOn Φ K :=
    continuous_fst.continuousOn.prodMk (continuousOn_bodyHeight.mono hK)
  have hinj : InjOn Φ K := by
    rintro ⟨a, ζ⟩ ha ⟨b, ξ⟩ hb he
    simp only [Φ, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    exact Prod.ext rfl ((strictMonoOn_bodyHeight (bodyLevels_subset ha.1)).injOn ha.2 hb.2 he)
  have him : Φ '' K = {q | q.1 ∈ bodyLevels ∧ q.2 ∈ Icc (-q.1) q.1} := by
    ext ⟨a, z⟩
    constructor
    · rintro ⟨⟨b, ζ⟩, ⟨hb, hζ⟩, he⟩
      simp only [Φ, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hb, (image_bodyHeight (bodyLevels_subset hb)).1 ▸ mem_image_of_mem _ hζ⟩
    · rintro ⟨ha, hz⟩
      dsimp only at ha hz
      rw [← (image_bodyHeight (bodyLevels_subset ha)).1] at hz
      obtain ⟨ζ, hζ, rfl⟩ := hz
      exact ⟨(a, ζ), ⟨ha, hζ⟩, rfl⟩
  have hinv : ContinuousOn (invFunOn Φ K) (Φ '' K) :=
    Jordan.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc) hΦ hinj
  rw [← him]
  refine ((continuousOn_bodyRise.mono hK).comp hinv fun q hq => invFunOn_mem hq).congr ?_
  rintro _ ⟨⟨a, ζ⟩, ha, rfl⟩
  simp only [Function.comp_apply]
  rw [hinj.leftInvOn_invFunOn ha]
  exact bodyTop_bodyHeight (bodyLevels_subset ha.1) ha.2

/-- A hat of height `1 / 4` over `7 / 32` and its opposite over `-7 / 32`. -/
def legTent (ξ : ℝ) : ℝ :=
  max 0 (1 / 4 - 8 * |ξ - 7 / 32|) - max 0 (1 / 4 - 8 * |ξ + 7 / 32|)

/-- The hats vanish off their sides. -/
theorem legTent_eq_zero {ξ : ℝ} (hξ : |ξ| ≤ 3 / 16 ∨ 1 / 4 ≤ |ξ|) : legTent ξ = 0 := by
  have h₁ : 1 / 32 ≤ |ξ - 7 / 32| ∧ 1 / 32 ≤ |ξ + 7 / 32| := by
    rcases hξ with h | h
    · obtain ⟨a, b⟩ := abs_le.1 h
      exact ⟨le_abs.2 (Or.inr (by linarith)), le_abs.2 (Or.inl (by linarith))⟩
    · rcases le_abs.1 h with a | a
      · exact ⟨le_abs.2 (Or.inl (by linarith)), le_abs.2 (Or.inl (by linarith))⟩
      · exact ⟨le_abs.2 (Or.inr (by linarith)), le_abs.2 (Or.inr (by linarith))⟩
  rw [legTent, max_eq_left (by linarith [h₁.1]), max_eq_left (by linarith [h₁.2]), sub_zero]

/-- The hats fall at most eight times as fast as the line rises. -/
theorem monotone_legTent_add : Monotone fun ξ => 8 * ξ + legTent ξ := by
  have hone : ∀ c a b : ℝ, a ≤ b →
      |max 0 (1 / 4 - 8 * |a - c|) - max 0 (1 / 4 - 8 * |b - c|)| ≤ 8 * (b - a) := by
    intro c a b hab
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp [hab]) ?_)
    have h := abs_abs_sub_abs_le_abs_sub (a - c) (b - c)
    rw [show (1 / 4 - 8 * |a - c|) - (1 / 4 - 8 * |b - c|) = -(8 * (|a - c| - |b - c|)) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    rw [show a - c - (b - c) = -(b - a) by ring, abs_neg, abs_of_nonneg (sub_nonneg.2 hab)] at h
    linarith
  have hl : ∀ ξ : ℝ, ξ ≤ 0 → max 0 (1 / 4 - 8 * |ξ - 7 / 32|) = 0 := fun ξ h =>
    max_eq_left (by linarith [neg_le_abs (ξ - 7 / 32)])
  have hr : ∀ ξ : ℝ, 0 ≤ ξ → max 0 (1 / 4 - 8 * |ξ + 7 / 32|) = 0 := fun ξ h =>
    max_eq_left (by linarith [le_abs_self (ξ + 7 / 32)])
  have hneg : MonotoneOn (fun ξ => 8 * ξ + legTent ξ) (Iic 0) := by
    intro a ha b hb hab
    have h := (abs_le.1 (hone (-(7 / 32)) a b hab)).1
    simp only [sub_neg_eq_add] at h
    simp only [legTent, hl a ha, hl b hb]
    linarith
  have hpos : MonotoneOn (fun ξ => 8 * ξ + legTent ξ) (Ici 0) := by
    intro a ha b hb hab
    have h := (abs_le.1 (hone (7 / 32) a b hab)).2
    simp only [legTent, hr a ha, hr b hb]
    linarith
  rw [← monotoneOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact hneg.union_right hpos isGreatest_Iic isLeast_Ici

/-- The unit shift at the sides of the mouths, outward from their middles. -/
def legShift (x : ℝ) : ℝ :=
  legTent (x + 1) + legTent x + legTent (x - 1)

/-- The unit shift at the two sides of a body, outward. -/
def sideShift (x : ℝ) : ℝ :=
  16 * (max 0 (x - 29 / 16) - max 0 (-x - 29 / 16))

/-- The weight of the shift of the mouths: zero up to `2 / 3`, one at the front. -/
def frontWeight (v : ℝ) : ℝ :=
  max 0 (min 1 (3 * v - 2))

/-- The coordinate across a vertex chart at level `h` and the place `v` along the body. -/
def bodyAcross (h v x : ℝ) : ℝ :=
  x + bodyMargin h * (frontWeight v * legShift x + sideShift x)

/-- The shift of the mouths falls at most eight times as fast as the line rises. -/
theorem monotone_legShift_add : Monotone fun x => 8 * x + legShift x := by
  have hout : ∀ {ξ : ℝ}, 1 / 2 ≤ |ξ| → legTent ξ = 0 := fun h =>
    legTent_eq_zero (Or.inr (by linarith))
  have key : ∀ {a b : ℝ} (c : ℝ), a ≤ b →
      8 * (a - c) + legTent (a - c) ≤ 8 * (b - c) + legTent (b - c) := fun c hab =>
    monotone_legTent_add (by linarith)
  have h₁ : MonotoneOn (fun x => 8 * x + legShift x) (Iic (-(1 / 2))) := by
    intro a ha b hb hab
    have ha' : a ≤ -(1 / 2) := ha
    have hb' : b ≤ -(1 / 2) := hb
    have e : ∀ x : ℝ, x ≤ -(1 / 2) → legTent x = 0 ∧ legTent (x - 1) = 0 := fun x hx =>
      ⟨hout (le_abs.2 (Or.inr (by linarith))), hout (le_abs.2 (Or.inr (by linarith)))⟩
    have := key (-1) hab
    rw [sub_neg_eq_add, sub_neg_eq_add] at this
    simp only [legShift, (e a ha').1, (e a ha').2, (e b hb').1, (e b hb').2]
    linarith
  have h₂ : MonotoneOn (fun x => 8 * x + legShift x) (Icc (-(1 / 2)) (1 / 2)) := by
    intro a ha b hb hab
    have e : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), legTent (x + 1) = 0 ∧ legTent (x - 1) = 0 :=
      fun x hx => ⟨hout (le_abs.2 (Or.inl (by linarith [hx.1]))),
        hout (le_abs.2 (Or.inr (by linarith [hx.2])))⟩
    have := key 0 hab
    rw [sub_zero, sub_zero] at this
    simp only [legShift, (e a ha).1, (e a ha).2, (e b hb).1, (e b hb).2]
    linarith
  have h₃ : MonotoneOn (fun x => 8 * x + legShift x) (Ici (1 / 2)) := by
    intro a ha b hb hab
    have ha' : 1 / 2 ≤ a := ha
    have hb' : 1 / 2 ≤ b := hb
    have e : ∀ x : ℝ, 1 / 2 ≤ x → legTent (x + 1) = 0 ∧ legTent x = 0 := fun x hx =>
      ⟨hout (le_abs.2 (Or.inl (by linarith))), hout (le_abs.2 (Or.inl (by linarith)))⟩
    have := key 1 hab
    simp only [legShift, (e a ha').1, (e a ha').2, (e b hb').1, (e b hb').2]
    linarith
  have h₁₂ := h₁.union_right h₂ isGreatest_Iic (isLeast_Icc (by norm_num))
  rw [Iic_union_Icc_eq_Iic (by norm_num)] at h₁₂
  have h := h₁₂.union_right h₃ isGreatest_Iic isLeast_Ici
  rwa [Iic_union_Ici, monotoneOn_univ] at h

/-- The weight lies between zero and one. -/
theorem frontWeight_mem (v : ℝ) : frontWeight v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

/-- The weight at the front. -/
theorem frontWeight_one : frontWeight 1 = 1 := by
  norm_num [frontWeight]

/-- The weight vanishes up to `2 / 3`. -/
theorem frontWeight_of_le {v : ℝ} (hv : v ≤ 2 / 3) : frontWeight v = 0 :=
  max_eq_left ((min_le_right ..).trans (by linarith))

/-- The coordinate across a chart increases strictly. -/
theorem strictMono_bodyAcross {h : ℝ} (hh : h ∈ bodyLevels) (v : ℝ) :
    StrictMono (bodyAcross h v) := by
  intro a b hab
  obtain ⟨h₀, h₁⟩ := bodyMargin_mem hh
  obtain ⟨w₀, w₁⟩ := frontWeight_mem v
  have hL := mul_le_mul_of_nonneg_left (monotone_legShift_add hab.le) (mul_nonneg h₀ w₀)
  have hS : bodyMargin h * sideShift a ≤ bodyMargin h * sideShift b :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub (max_le_max le_rfl (by linarith)) (max_le_max le_rfl (by linarith)))
      (by norm_num)) h₀
  have hw : bodyMargin h * frontWeight v ≤ 1 / 16 :=
    (mul_le_of_le_one_right h₀ w₁).trans h₁
  simp only [bodyAcross]
  nlinarith [mul_le_mul_of_nonneg_right hw (sub_nonneg.2 hab.le)]

/-- The coordinate across a chart is continuous in level, place along and place across. -/
theorem continuous_bodyAcross :
    Continuous fun q : ℝ × ℝ × ℝ => bodyAcross q.1 q.2.1 q.2.2 := by
  unfold bodyAcross frontWeight legShift sideShift legTent bodyMargin
  fun_prop

/-- The sides of the body move outward. -/
theorem bodyAcross_side (h v : ℝ) : bodyAcross h v (15 / 8) = 15 / 8 + bodyMargin h ∧
    bodyAcross h v (-(15 / 8)) = -(15 / 8 + bodyMargin h) := by
  constructor <;>
  · simp only [bodyAcross, legShift, sideShift]
    rw [legTent_eq_zero (Or.inr (by norm_num)), legTent_eq_zero (Or.inr (by norm_num)),
      legTent_eq_zero (Or.inr (by norm_num))]
    norm_num
    try ring

/-- Up to `29 / 16` from the middle only the sides of the mouths near the front move. -/
theorem bodyAcross_eq_self (h : ℝ) {v x : ℝ} (hx : |x| ≤ 29 / 16)
    (hleg : v ≤ 2 / 3 ∨
      ∀ pos ∈ ({-1, 0, 1} : Set ℝ), |x - pos| ≤ 3 / 16 ∨ 1 / 4 ≤ |x - pos|) :
    bodyAcross h v x = x := by
  have hL : frontWeight v * legShift x = 0 := by
    rcases hleg with hv | hleg
    · rw [frontWeight_of_le hv, zero_mul]
    have h₁ := hleg (-1) (by simp)
    have h₂ := hleg 0 (by simp)
    rw [sub_neg_eq_add] at h₁
    rw [sub_zero] at h₂
    rw [legShift, legTent_eq_zero h₁, legTent_eq_zero h₂, legTent_eq_zero (hleg 1 (by simp))]
    simp
  obtain ⟨a, b⟩ := abs_le.1 hx
  rw [bodyAcross, hL, sideShift, max_eq_left (by linarith : x - 29 / 16 ≤ 0),
    max_eq_left (by linarith : -x - 29 / 16 ≤ 0)]
  simp

/-- At the front near the mouth at `pos` the shift is that of the mouth. -/
theorem bodyAcross_mouth (h : ℝ) {pos ξ : ℝ} (hpos : pos ∈ ({-1, 0, 1} : Set ℝ))
    (hξ : |ξ| ≤ 7 / 32) :
    bodyAcross h 1 (pos + ξ) = pos + ξ + bodyMargin h * legTent ξ := by
  obtain ⟨a, b⟩ := abs_le.1 hξ
  have hr : ∀ x : ℝ, |x| ≤ 29 / 16 → sideShift x = 0 := by
    intro x hx
    obtain ⟨c, d⟩ := abs_le.1 hx
    rw [sideShift, max_eq_left (by linarith), max_eq_left (by linarith), sub_zero, mul_zero]
  rw [bodyAcross, frontWeight_one, one_mul, legShift, hr _ (abs_le.2 ⟨?_, ?_⟩), add_zero]
  · rcases hpos with rfl | rfl | rfl
    · rw [legTent_eq_zero (ξ := -1 + ξ) (Or.inr (le_abs.2 (Or.inr (by linarith)))),
        legTent_eq_zero (ξ := -1 + ξ - 1) (Or.inr (le_abs.2 (Or.inr (by linarith))))]
      simp
    · rw [legTent_eq_zero (ξ := 0 + ξ + 1) (Or.inr (le_abs.2 (Or.inl (by linarith)))),
        legTent_eq_zero (ξ := 0 + ξ - 1) (Or.inr (le_abs.2 (Or.inr (by linarith))))]
      simp
    · rw [legTent_eq_zero (ξ := 1 + ξ + 1) (Or.inr (le_abs.2 (Or.inl (by linarith)))),
        legTent_eq_zero (ξ := 1 + ξ) (Or.inr (le_abs.2 (Or.inl (by linarith))))]
      simp
  all_goals rcases hpos with rfl | rfl | rfl <;> linarith

/-- The coordinate from the bottom of a body to the mark `T`, passing zero at `1 / 3`. -/
def bodyAlong (h T v : ℝ) : ℝ :=
  max (3 * v - 1) 0 / 2 * T - max (1 - 3 * v) 0 * (3 / 4 + bodyMargin h)

/-- The coordinate along a body increases strictly. -/
theorem strictMono_bodyAlong {h T : ℝ} (hh : h ∈ bodyLevels) (hT : 0 < T) :
    StrictMono (bodyAlong h T) := by
  intro a b hab
  have hm : 0 < 3 / 4 + bodyMargin h := by linarith [(bodyMargin_mem hh).1]
  simp only [bodyAlong]
  rcases lt_or_ge (3 * b) 1 with h₁ | h₁
  · rw [max_eq_right (by linarith : 3 * a - 1 ≤ 0), max_eq_right (by linarith : 3 * b - 1 ≤ 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 3 * a),
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 3 * b)]
    nlinarith
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 3 * b - 1), max_eq_right (by linarith : 1 - 3 * b ≤ 0)]
    rcases lt_or_ge (3 * a) 1 with h₂ | h₂
    · rw [max_eq_right (by linarith : 3 * a - 1 ≤ 0),
        max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 3 * a)]
      nlinarith [mul_pos (sub_pos.2 h₂) hm, mul_nonneg (sub_nonneg.2 h₁) hT.le]
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 3 * a - 1),
        max_eq_right (by linarith : 1 - 3 * a ≤ 0)]
      nlinarith

/-- The ends of the coordinate along a body. -/
theorem bodyAlong_ends (h T : ℝ) :
    bodyAlong h T 0 = -(3 / 4 + bodyMargin h) ∧ bodyAlong h T 1 = T := by
  constructor <;> norm_num [bodyAlong]

/-- The coordinate towards the legs is linear above the middle of the body. -/
theorem bodyAlong_of_le (h T : ℝ) {v : ℝ} (hv : 1 / 3 ≤ v) :
    bodyAlong h T v = (3 * v - 1) / 2 * T := by
  rw [bodyAlong, max_eq_left (by linarith : (0 : ℝ) ≤ 3 * v - 1),
    max_eq_right (by linarith : 1 - 3 * v ≤ 0)]
  ring

/-- The coordinates of the body of a vertex at level `h`: place across, along and through. -/
def bodyPoint (h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (bodyAcross h p.2.1 p.1, bodyAlong h (bodyRise h p.2.2) p.2.1, bodyHeight h p.2.2)

/-- The coordinates of the body of an edge at level `h`. -/
def bandPoint (h : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - q.1) * ((bodyRise h q.2.2 - 1) / 4) + q.1 * (1 - (bodyRise h q.2.2 - 1) / 4),
    q.2.1 - 4 * bodyMargin h * legTent (-q.2.1 / 4), bodyHeight h q.2.2)

/-- The rise and the height at a point of the boxes are continuous. -/
theorem continuousOn_levelRise :
    ContinuousOn (fun a : ℝ × ℝ × ℝ × ℝ => bodyRise a.1 a.2.2.2) (bodyLevels ×ˢ univ) ∧
      ContinuousOn (fun a : ℝ × ℝ × ℝ × ℝ => bodyHeight a.1 a.2.2.2) (bodyLevels ×ˢ univ) := by
  have hf : ContinuousOn (fun a : ℝ × ℝ × ℝ × ℝ => (a.1, a.2.2.2)) (bodyLevels ×ˢ univ) :=
    (continuous_fst.prodMk continuous_snd.snd.snd).continuousOn
  have hm : MapsTo (fun a : ℝ × ℝ × ℝ × ℝ => (a.1, a.2.2.2)) (bodyLevels ×ˢ univ)
      (Ioo 0 1 ×ˢ univ) := fun a ha => ⟨bodyLevels_subset (mem_prod.1 ha).1, mem_univ _⟩
  constructor
  · have h := continuousOn_bodyRise.comp hf hm
    simp only [Function.comp_def] at h
    exact h
  · have h := continuousOn_bodyHeight.comp hf hm
    simp only [Function.comp_def] at h
    exact h

/-- The coordinates of a vertex body are continuous in level and point. -/
theorem continuousOn_bodyPoint :
    ContinuousOn (fun a : ℝ × ℝ × ℝ × ℝ => bodyPoint a.1 a.2) (bodyLevels ×ˢ univ) := by
  have hx : Continuous fun a : ℝ × ℝ × ℝ × ℝ => bodyAcross a.1 a.2.2.1 a.2.1 :=
    Continuous.comp (g := fun q : ℝ × ℝ × ℝ => bodyAcross q.1 q.2.1 q.2.2) continuous_bodyAcross
      (continuous_fst.prodMk (continuous_snd.snd.fst.prodMk continuous_snd.fst))
  have h₁ : Continuous fun a : ℝ × ℝ × ℝ × ℝ => max (3 * a.2.2.1 - 1) 0 / 2 :=
    ((continuous_const.mul continuous_snd.snd.fst).sub continuous_const).max
      continuous_const |>.div_const 2
  have h₂ : Continuous fun a : ℝ × ℝ × ℝ × ℝ =>
      max (1 - 3 * a.2.2.1) 0 * (3 / 4 + bodyMargin a.1) :=
    ((continuous_const.sub (continuous_const.mul continuous_snd.snd.fst)).max
      continuous_const).mul (continuous_const.add (continuous_fst.sub continuous_const))
  unfold bodyPoint bodyAlong
  exact hx.continuousOn.prodMk (((h₁.continuousOn.mul continuousOn_levelRise.1).sub
    h₂.continuousOn).prodMk continuousOn_levelRise.2)

/-- The coordinates of an edge body are continuous in level and point. -/
theorem continuousOn_bandPoint :
    ContinuousOn (fun a : ℝ × ℝ × ℝ × ℝ => bandPoint a.1 a.2) (bodyLevels ×ˢ univ) := by
  have hu : Continuous fun a : ℝ × ℝ × ℝ × ℝ =>
      a.2.2.1 - 4 * bodyMargin a.1 * legTent (-a.2.2.1 / 4) :=
    continuous_snd.snd.fst.sub ((continuous_const.mul (continuous_fst.sub continuous_const)).mul
      (Continuous.comp (g := legTent) (by unfold legTent; fun_prop)
        (continuous_snd.snd.fst.neg.div_const 4)))
  have hτ : ContinuousOn (fun a : ℝ × ℝ × ℝ × ℝ => (bodyRise a.1 a.2.2.2 - 1) / 4)
      (bodyLevels ×ˢ univ) :=
    (continuousOn_levelRise.1.sub continuousOn_const).div_const 4
  have ht : Continuous fun a : ℝ × ℝ × ℝ × ℝ => a.2.1 := continuous_snd.fst
  unfold bandPoint
  exact (((continuous_const.sub ht).continuousOn.mul hτ).add
    (ht.continuousOn.mul (continuousOn_const.sub hτ))).prodMk
      (hu.continuousOn.prodMk continuousOn_levelRise.2)

/-- The box of the coordinates of a vertex body. -/
def bodyBox : Set (ℝ × ℝ × ℝ) :=
  Icc (-(15 / 8)) (15 / 8) ×ˢ Icc 0 1 ×ˢ Icc (-1) 1

/-- The open box of the coordinates of a vertex body. -/
def bodyBoxOpen : Set (ℝ × ℝ × ℝ) :=
  Ioo (-(15 / 8)) (15 / 8) ×ˢ Ioo 0 1 ×ˢ Ioo (-1) 1

/-- The box of the coordinates of an edge body. -/
def bandBox : Set (ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-(7 / 8)) (7 / 8) ×ˢ Icc (-1) 1

/-- The open box of the coordinates of an edge body. -/
def bandBoxOpen : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo (-(7 / 8)) (7 / 8) ×ˢ Ioo (-1) 1

/-- The body of a vertex at level `h`. -/
def bodySet (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| ≤ 15 / 8 + bodyMargin h ∧ -(3 / 4 + bodyMargin h) ≤ p.2.1 ∧ |p.2.2| ≤ h ∧
    p.2.1 ≤ bodyTop h p.2.2}

/-- The open body of a vertex at level `h`. -/
def bodySetOpen (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < 15 / 8 + bodyMargin h ∧ -(3 / 4 + bodyMargin h) < p.2.1 ∧ |p.2.2| < h ∧
    p.2.1 < bodyTop h p.2.2}

/-- The body of an edge at level `h`, between the bodies of its ends. -/
def bandSet (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | |q.2.1| ≤ 7 / 8 + bodyMargin h ∧ |q.2.2| ≤ h ∧ (bodyTop h q.2.2 - 1) / 4 ≤ q.1 ∧
    q.1 ≤ 1 - (bodyTop h q.2.2 - 1) / 4}

/-- The open body of an edge at level `h`. -/
def bandSetOpen (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | |q.2.1| < 7 / 8 + bodyMargin h ∧ |q.2.2| < h ∧ (bodyTop h q.2.2 - 1) / 4 < q.1 ∧
    q.1 < 1 - (bodyTop h q.2.2 - 1) / 4}

/-- The open slab along an edge at level `h`, which reaches into the bodies of its ends. -/
def bandSlab (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo (-(7 / 8 + bodyMargin h)) (7 / 8 + bodyMargin h) ×ˢ Ioo (-h) h

/-- A continuous strictly increasing function maps closed intervals onto closed ones and open
intervals onto open ones. -/
private theorem image_Icc_Ioo_of_strictMono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f)
    (hm : StrictMono f) :
    f '' Icc a b = Icc (f a) (f b) ∧ f '' Ioo a b = Ioo (f a) (f b) :=
  ⟨hf.continuousOn.image_Icc_of_monotoneOn hab (hm.monotone.monotoneOn _),
    Subset.antisymm (image_subset_iff.2 fun _ h => ⟨hm h.1, hm h.2⟩)
      (intermediate_value_Ioo hab hf.continuousOn)⟩

/-- The intervals of the coordinates across and along a vertex body. -/
theorem image_body_coordinates {h T : ℝ} (hh : h ∈ bodyLevels) (hT : 0 < T) :
    (∀ v, bodyAcross h v '' Icc (-(15 / 8)) (15 / 8) =
        Icc (-(15 / 8 + bodyMargin h)) (15 / 8 + bodyMargin h)) ∧
      (∀ v, bodyAcross h v '' Ioo (-(15 / 8)) (15 / 8) =
        Ioo (-(15 / 8 + bodyMargin h)) (15 / 8 + bodyMargin h)) ∧
      bodyAlong h T '' Icc 0 1 = Icc (-(3 / 4 + bodyMargin h)) T ∧
      bodyAlong h T '' Ioo 0 1 = Ioo (-(3 / 4 + bodyMargin h)) T := by
  have h₁ := fun v => image_Icc_Ioo_of_strictMono (show -(15 / 8 : ℝ) ≤ 15 / 8 by norm_num)
    (f := bodyAcross h v) (by unfold bodyAcross legShift sideShift legTent; fun_prop)
    (strictMono_bodyAcross hh v)
  have h₂ := image_Icc_Ioo_of_strictMono zero_le_one
    (by unfold bodyAlong; fun_prop) (strictMono_bodyAlong hh hT)
  simp only [bodyAcross_side, bodyAlong_ends] at h₁ h₂
  exact ⟨fun v => (h₁ v).1, fun v => (h₁ v).2, h₂.1, h₂.2⟩

/-- The images of the boxes of a vertex body. -/
theorem image_bodyPoint {h : ℝ} (hh : h ∈ bodyLevels) :
    bodyPoint h '' bodyBox = bodySet h ∧ bodyPoint h '' bodyBoxOpen = bodySetOpen h := by
  have hh' := bodyLevels_subset hh
  obtain ⟨hH, hH'⟩ := image_bodyHeight hh'
  have hT : ∀ ζ ∈ Icc (-1 : ℝ) 1, 0 < bodyRise h ζ := fun ζ hζ =>
    by linarith [(bodyRise_mem hh' hζ).1]
  constructor <;> ext ⟨x, y, z⟩ <;> constructor
  · rintro ⟨⟨a, b, ζ⟩, ⟨ha, hb, hζ⟩, he⟩
    simp only [bodyPoint, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨i₁, -, i₂, -⟩ := image_body_coordinates hh (hT ζ hζ)
    exact ⟨abs_le.2 ((i₁ b).subset (mem_image_of_mem _ ha)), (i₂.subset (mem_image_of_mem _ hb)).1,
      abs_le.2 (hH.subset (mem_image_of_mem _ hζ)),
      by rw [bodyTop_bodyHeight hh' hζ]; exact (i₂.subset (mem_image_of_mem _ hb)).2⟩
  · rintro ⟨hx, hy, hz, hy'⟩
    obtain ⟨ζ, hζ, rfl⟩ : z ∈ bodyHeight h '' Icc (-1) 1 := hH.symm.subset (abs_le.1 hz)
    rw [bodyTop_bodyHeight hh' hζ] at hy'
    obtain ⟨i₁, -, i₂, -⟩ := image_body_coordinates hh (hT ζ hζ)
    obtain ⟨b, hb, rfl⟩ : y ∈ bodyAlong h (bodyRise h ζ) '' _ := i₂.symm.subset ⟨hy, hy'⟩
    obtain ⟨a, ha, rfl⟩ : x ∈ bodyAcross h b '' _ := (i₁ b).symm.subset (abs_le.1 hx)
    exact ⟨(a, b, ζ), ⟨ha, hb, hζ⟩, rfl⟩
  · rintro ⟨⟨a, b, ζ⟩, ⟨ha, hb, hζ⟩, he⟩
    simp only [bodyPoint, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hζ' := Ioo_subset_Icc_self hζ
    obtain ⟨-, i₁, -, i₂⟩ := image_body_coordinates hh (hT ζ hζ')
    exact ⟨abs_lt.2 ((i₁ b).subset (mem_image_of_mem _ ha)), (i₂.subset (mem_image_of_mem _ hb)).1,
      abs_lt.2 (hH'.subset (mem_image_of_mem _ hζ)),
      by rw [bodyTop_bodyHeight hh' hζ']; exact (i₂.subset (mem_image_of_mem _ hb)).2⟩
  · rintro ⟨hx, hy, hz, hy'⟩
    obtain ⟨ζ, hζ, rfl⟩ : z ∈ bodyHeight h '' Ioo (-1) 1 := hH'.symm.subset (abs_lt.1 hz)
    have hζ' := Ioo_subset_Icc_self hζ
    rw [bodyTop_bodyHeight hh' hζ'] at hy'
    obtain ⟨-, i₁, -, i₂⟩ := image_body_coordinates hh (hT ζ hζ')
    obtain ⟨b, hb, rfl⟩ : y ∈ bodyAlong h (bodyRise h ζ) '' _ := i₂.symm.subset ⟨hy, hy'⟩
    obtain ⟨a, ha, rfl⟩ : x ∈ bodyAcross h b '' _ := (i₁ b).symm.subset (abs_lt.1 hx)
    exact ⟨(a, b, ζ), ⟨ha, hb, hζ⟩, rfl⟩

/-- The coordinates of a vertex body tell points of the box apart. -/
theorem injOn_bodyPoint {h : ℝ} (hh : h ∈ bodyLevels) : InjOn (bodyPoint h) bodyBox := by
  rintro ⟨a, b, ζ⟩ ⟨-, -, hζ⟩ ⟨a', b', ζ'⟩ ⟨-, -, hζ'⟩ he
  simp only [bodyPoint, Prod.mk.injEq] at he
  obtain ⟨h₁, h₂, h₃⟩ := he
  obtain rfl := (strictMonoOn_bodyHeight (bodyLevels_subset hh)).injOn hζ hζ' h₃
  obtain rfl := (strictMono_bodyAlong hh
    (by linarith [(bodyRise_mem (bodyLevels_subset hh) hζ).1])).injective h₂
  obtain rfl := (strictMono_bodyAcross hh _).injective h₁
  rfl

/-- The coordinate across an edge increases strictly, from side to side. -/
theorem image_band_across {h : ℝ} (hh : h ∈ bodyLevels) :
    let f := fun u : ℝ => u - 4 * bodyMargin h * legTent (-u / 4)
    StrictMono f ∧
      f '' Icc (-(7 / 8)) (7 / 8) = Icc (-(7 / 8 + bodyMargin h)) (7 / 8 + bodyMargin h) ∧
      f '' Ioo (-(7 / 8)) (7 / 8) = Ioo (-(7 / 8 + bodyMargin h)) (7 / 8 + bodyMargin h) := by
  intro f
  obtain ⟨h₀, h₁⟩ := bodyMargin_mem hh
  have hm : StrictMono f := fun a b hab => by
    have := mul_le_mul_of_nonneg_left
      (monotone_legTent_add (show -b / 4 ≤ -a / 4 by linarith)) h₀
    simp only [f]
    nlinarith
  obtain ⟨i₁, i₂⟩ := image_Icc_Ioo_of_strictMono (show -(7 / 8 : ℝ) ≤ 7 / 8 by norm_num)
    (show Continuous f by simp only [f, legTent]; fun_prop) hm
  have e₁ : f (7 / 8) = 7 / 8 + bodyMargin h := by norm_num [f, legTent]; ring
  have e₂ : f (-(7 / 8)) = -(7 / 8 + bodyMargin h) := by norm_num [f, legTent]; ring
  rw [e₁, e₂] at i₁ i₂
  exact ⟨hm, i₁, i₂⟩

/-- The intervals along an edge body. -/
theorem image_band_along {a : ℝ} (ha : a < 1 / 2) :
    let f := fun τ : ℝ => (1 - τ) * a + τ * (1 - a)
    StrictMono f ∧ f '' Icc 0 1 = Icc a (1 - a) ∧ f '' Ioo 0 1 = Ioo a (1 - a) := by
  intro f
  have hm : StrictMono f := fun s t hst => by simp only [f]; nlinarith
  obtain ⟨i₁, i₂⟩ := image_Icc_Ioo_of_strictMono zero_le_one
    (show Continuous f by simp only [f]; fun_prop) hm
  simp only [f, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add] at i₁ i₂
  exact ⟨hm, i₁, i₂⟩

/-- The images of the boxes of an edge body. -/
theorem image_bandPoint {h : ℝ} (hh : h ∈ bodyLevels) :
    bandPoint h '' bandBox = bandSet h ∧ bandPoint h '' bandBoxOpen = bandSetOpen h := by
  have hh' := bodyLevels_subset hh
  obtain ⟨hH, hH'⟩ := image_bodyHeight hh'
  obtain ⟨-, hU, hU'⟩ := image_band_across hh
  have hA : ∀ ζ ∈ Icc (-1 : ℝ) 1, (bodyRise h ζ - 1) / 4 < 1 / 2 := fun ζ hζ =>
    by linarith [(bodyRise_mem hh' hζ).2]
  constructor <;> ext ⟨t, u, z⟩ <;> constructor
  · rintro ⟨⟨a, b, ζ⟩, ⟨ha, hb, hζ⟩, he⟩
    simp only [bandPoint, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have := (image_band_along (hA ζ hζ)).2.1.subset (mem_image_of_mem _ ha)
    refine ⟨abs_le.2 (hU.subset (mem_image_of_mem _ hb)),
      abs_le.2 (hH.subset (mem_image_of_mem _ hζ)), ?_⟩
    rw [bodyTop_bodyHeight hh' hζ]
    exact this
  · rintro ⟨hu, hz, ht⟩
    obtain ⟨ζ, hζ, rfl⟩ : z ∈ bodyHeight h '' Icc (-1) 1 := hH.symm.subset (abs_le.1 hz)
    simp only [bodyTop_bodyHeight hh' hζ] at ht
    obtain ⟨b, hb, rfl⟩ := hU.symm.subset (abs_le.1 hu)
    obtain ⟨a, ha, rfl⟩ := (image_band_along (hA ζ hζ)).2.1.symm.subset ht
    exact ⟨(a, b, ζ), ⟨ha, hb, hζ⟩, rfl⟩
  · rintro ⟨⟨a, b, ζ⟩, ⟨ha, hb, hζ⟩, he⟩
    simp only [bandPoint, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hζ' := Ioo_subset_Icc_self hζ
    have := (image_band_along (hA ζ hζ')).2.2.subset (mem_image_of_mem _ ha)
    refine ⟨abs_lt.2 (hU'.subset (mem_image_of_mem _ hb)),
      abs_lt.2 (hH'.subset (mem_image_of_mem _ hζ)), ?_⟩
    rw [bodyTop_bodyHeight hh' hζ']
    exact this
  · rintro ⟨hu, hz, ht⟩
    obtain ⟨ζ, hζ, rfl⟩ : z ∈ bodyHeight h '' Ioo (-1) 1 := hH'.symm.subset (abs_lt.1 hz)
    have hζ' := Ioo_subset_Icc_self hζ
    simp only [bodyTop_bodyHeight hh' hζ'] at ht
    obtain ⟨b, hb, rfl⟩ := hU'.symm.subset (abs_lt.1 hu)
    obtain ⟨a, ha, rfl⟩ := (image_band_along (hA ζ hζ')).2.2.symm.subset ht
    exact ⟨(a, b, ζ), ⟨ha, hb, hζ⟩, rfl⟩

/-- The coordinates of an edge body tell points of the box apart. -/
theorem injOn_bandPoint {h : ℝ} (hh : h ∈ bodyLevels) : InjOn (bandPoint h) bandBox := by
  rintro ⟨a, b, ζ⟩ ⟨-, -, hζ⟩ ⟨a', b', ζ'⟩ ⟨-, -, hζ'⟩ he
  simp only [bandPoint, Prod.mk.injEq] at he
  obtain ⟨h₁, h₂, h₃⟩ := he
  obtain rfl := (strictMonoOn_bodyHeight (bodyLevels_subset hh)).injOn hζ hζ' h₃
  obtain rfl := (image_band_across hh).1.injective h₂
  obtain rfl := (image_band_along (a := (bodyRise h ζ - 1) / 4)
    (by linarith [(bodyRise_mem (bodyLevels_subset hh) hζ).2])).1.injective h₁
  rfl

/-- The body of a vertex lies in the domain of its chart. -/
theorem bodySet_subset_vertexDom {h : ℝ} (hh : h ∈ bodyLevels) : bodySet h ⊆ vertexDom := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hy'⟩
  have hh' := bodyLevels_subset hh
  obtain ⟨m₀, m₁⟩ := bodyMargin_mem hh
  obtain ⟨a, b⟩ := abs_le.1 hx
  obtain ⟨c, d⟩ := abs_le.1 hz
  have := (bodyTop_mem hh' (abs_le.1 hz)).2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith [hh'.2], by linarith [hh'.2]⟩⟩

/-- The slab along an edge lies in the domain of its chart. -/
theorem bandSlab_subset_bandDom {h : ℝ} (hh : h ∈ bodyLevels) : bandSlab h ⊆ bandDom :=
  prod_mono Subset.rfl (prod_mono
    (Ioo_subset_Ioo (by linarith [(bodyMargin_mem hh).2]) (by linarith [(bodyMargin_mem hh).2]))
    (Ioo_subset_Ioo (by linarith [(bodyLevels_subset hh).2]) (bodyLevels_subset hh).2.le))

/-- The body of an edge lies in the domain of its chart. -/
theorem bandSet_subset_bandDom {h : ℝ} (hh : h ∈ bodyLevels) : bandSet h ⊆ bandDom := by
  rintro ⟨t, u, z⟩ ⟨hu, hz, ht, ht'⟩
  have hh' := bodyLevels_subset hh
  obtain ⟨-, m₁⟩ := bodyMargin_mem hh
  obtain ⟨a, b⟩ := abs_le.1 hu
  obtain ⟨c, d⟩ := abs_le.1 hz
  have := (bodyTop_mem hh' (abs_le.1 hz)).1
  dsimp only at ht ht' ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith [hh'.2], by linarith [hh'.2]⟩⟩

namespace ThickGraph

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ)

/-- The place of a leg is one of three. -/
theorem legPosition_mem_three (base : V → D) (d : D) :
    legPosition Γ base d ∈ ({-1, 0, 1} : Set ℝ) := by
  rcases legPosition_cases (Γ := Γ) base d with e | e | e <;> simp [e]

/-- The edge body starts at the mouth of its tail, with the same coordinates. -/
theorem bandMap_bandPoint_tail {h u ζ : ℝ} (hh : h ∈ bodyLevels) (hu : u ∈ Icc (-(7 / 8)) (7 / 8))
    (hζ : ζ ∈ Icc (-1 : ℝ) 1) (e : E) :
    G.bandMap e (bandPoint h (0, u, ζ)) = G.vertexMap (Γ.vert (G.tail e))
      (bodyPoint h (legPosition Γ G.base (G.tail e) - u / 4, 1, ζ)) := by
  have hmem := bandSet_subset_bandDom hh ((image_bandPoint hh).1.subset
    (mem_image_of_mem _ (show (0, u, ζ) ∈ bandBox from ⟨left_mem_Icc.2 zero_le_one, hu, hζ⟩)))
  have hT := bodyRise_mem (bodyLevels_subset hh) hζ
  rw [G.bandMap_start e _ hmem (by simp only [bandPoint]; linarith [hT.2])]
  congr 1
  simp only [bodyPoint, bandPoint, bodyAlong_ends, Prod.mk.injEq, and_true]
  refine ⟨?_, by ring⟩
  rw [show legPosition Γ G.base (G.tail e) - u / 4 =
      legPosition Γ G.base (G.tail e) + -u / 4 by ring,
    bodyAcross_mouth _ (legPosition_mem_three _ _)
      (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)]
  ring

/-- The edge body ends at the mouth of its head, with the coordinate across turned round. -/
theorem bandMap_bandPoint_head {h u ζ : ℝ} (hh : h ∈ bodyLevels) (hu : u ∈ Icc (-(7 / 8)) (7 / 8))
    (hζ : ζ ∈ Icc (-1 : ℝ) 1) (e : E) :
    G.bandMap e (bandPoint h (1, u, ζ)) = G.vertexMap (Γ.vert (Γ.flip (G.tail e)))
      (bodyPoint h (legPosition Γ G.base (Γ.flip (G.tail e)) + u / 4, 1, ζ)) := by
  have hmem := bandSet_subset_bandDom hh ((image_bandPoint hh).1.subset
    (mem_image_of_mem _ (show (1, u, ζ) ∈ bandBox from ⟨right_mem_Icc.2 zero_le_one, hu, hζ⟩)))
  have hT := bodyRise_mem (bodyLevels_subset hh) hζ
  rw [G.bandMap_end e _ hmem (by simp only [bandPoint]; linarith [hT.2])]
  congr 1
  simp only [bodyPoint, bandPoint, bodyAlong_ends, Prod.mk.injEq, and_true]
  refine ⟨?_, by ring⟩
  rw [bodyAcross_mouth _ (legPosition_mem_three _ _)
      (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩),
    show legTent (-u / 4) = -legTent (u / 4) by
      simp only [legTent]
      rw [show |-u / 4 - 7 / 32| = |u / 4 + 7 / 32| by rw [← abs_neg]; ring_nf,
        show |-u / 4 + 7 / 32| = |u / 4 - 7 / 32| by rw [← abs_neg]; ring_nf, neg_sub]]
  ring

end ThickGraph

end LatticeConjectures.Skein
