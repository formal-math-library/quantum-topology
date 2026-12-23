/-
The pillow body: its quotient map and the rescaling and twisting of it.
-/
import Canon.Lemmas.TwoBridgeCover.PillowBall
import Mathlib.Topology.Maps.Basic

/-!
# Homeomorphisms of the pillow body

The pillow body is the quotient of the solid torus by the flip.  We describe three homeomorphisms
of it: the exchange of the first two coordinates, the rescaling in the first coordinate that moves
one curve of breaks to another, and the twist induced by turning the disc as the circle coordinate
goes round, with a correction that vanishes on the boundary torus.

## Main definitions

* `Knot.PretzelCover.body`, `Knot.PretzelCover.bodyProj`, `Knot.PretzelCover.descend`.
* `Knot.PretzelCover.bodySwap`, `Knot.PretzelCover.bodyRescale`, `Knot.PretzelCover.bodyTwist`.
-/

open Real Set Metric Filter Topology
open Knot.TwoBridgeCover (bodyMap bodyMap_mem exists_bodyMap_eq continuous_bodyMap bodyMap_eq_iff
  boundary bodyMap_boundary pillowVec vec vec_apply_zero vec_apply_one vec_apply_two
  eq_vec continuous_vec circle_re_sq_add_im_sq)
open scoped ComplexConjugate

noncomputable section

namespace Knot.PretzelCover

/-- The pillow body. -/
def body : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 ≤ 1 ∧ x 1 ^ 2 ≤ 1 ∧ x 2 ^ 2 ≤ (1 - x 0 ^ 2) * (1 - x 1 ^ 2)}

/-- The map of the solid torus onto the pillow body. -/
def bodyProj (x : closedBall (0 : ℂ) 1 × Circle) : body := ⟨bodyMap x, bodyMap_mem x⟩

theorem surjective_bodyProj : Function.Surjective bodyProj := fun p => by
  obtain ⟨x, hx⟩ := exists_bodyMap_eq p.2.1 p.2.2.1 p.2.2.2
  exact ⟨x, Subtype.ext hx⟩

theorem continuous_bodyProj : Continuous bodyProj := continuous_bodyMap.subtype_mk _

theorem bodyProj_eq_iff (x y : closedBall (0 : ℂ) 1 × Circle) :
    bodyProj x = bodyProj y ↔ y = x ∨ y = TwoBridgeCover.flip x :=
  Subtype.ext_iff.trans (bodyMap_eq_iff x y)

theorem isQuotientMap_bodyProj : IsQuotientMap bodyProj :=
  continuous_bodyProj.isClosedMap.isQuotientMap continuous_bodyProj surjective_bodyProj

/-- The map of the body induced by a map of the solid torus. -/
def descend {α : Type*} (f : closedBall (0 : ℂ) 1 × Circle → α) (p : body) : α :=
  f (Function.surjInv surjective_bodyProj p)

theorem descend_bodyProj {α : Type*} {f : closedBall (0 : ℂ) 1 × Circle → α}
    (hf : ∀ x, f (TwoBridgeCover.flip x) = f x) (x : closedBall (0 : ℂ) 1 × Circle) :
    descend f (bodyProj x) = f x := by
  rcases (bodyProj_eq_iff x _).1 (Function.surjInv_eq surjective_bodyProj (bodyProj x)).symm
    with h | h <;> rw [descend, h]
  exact hf x

theorem continuous_descend {α : Type*} [TopologicalSpace α]
    {f : closedBall (0 : ℂ) 1 × Circle → α} (hf : ∀ x, f (TwoBridgeCover.flip x) = f x)
    (hc : Continuous f) : Continuous (descend f) := by
  rw [isQuotientMap_bodyProj.continuous_iff,
    show descend f ∘ bodyProj = f from funext (descend_bodyProj hf)]
  exact hc

/-! ### The exchange of the first two coordinates -/

/-- The exchange of the first two coordinates of the body. -/
def swapMap (p : body) : body :=
  ⟨vec (p.1 1) (p.1 0) (p.1 2), by
    obtain ⟨h0, h1, h2⟩ := p.2
    exact ⟨by simpa using h1, by simpa using h0, by simpa [mul_comm] using h2⟩⟩

/-- The exchange of the first two coordinates, as a homeomorphism of the body. -/
def bodySwap : body ≃ₜ body where
  toFun := swapMap
  invFun := swapMap
  left_inv p := Subtype.ext (by simpa [swapMap] using (eq_vec p.1).symm)
  right_inv p := Subtype.ext (by simpa [swapMap] using (eq_vec p.1).symm)
  continuous_toFun := by unfold swapMap; fun_prop
  continuous_invFun := by unfold swapMap; fun_prop

theorem coe_bodySwap (p : body) :
    (bodySwap p : EuclideanSpace ℝ (Fin 3)) = vec (p.1 1) (p.1 0) (p.1 2) := rfl

/-! ### The rescaling -/

/-- A number cut off at `± c`. -/
def clampAbs (c x : ℝ) : ℝ := max (-c) (min c x)

theorem clampAbs_of_abs_le {c x : ℝ} (h : |x| ≤ c) : clampAbs c x = x := by
  rw [clampAbs, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem clampAbs_of_le {c x : ℝ} (hc : 0 ≤ c) (h : c ≤ x) : clampAbs c x = c := by
  rw [clampAbs, min_eq_left h, max_eq_right (by linarith)]

theorem clampAbs_neg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : clampAbs c (-x) = -clampAbs c x := by
  unfold clampAbs
  rcases le_total x c with h | h <;> rcases le_total x (-c) with h' | h' <;>
    simp [min_def, max_def] <;> split_ifs <;> linarith

theorem clampAbs_zero (x : ℝ) : clampAbs 0 x = 0 := by
  simp [clampAbs]

/-- Of `[-W, W]`, the piecewise linear map with the breaks `± k W`, sent to `± l W`. -/
def rescale (k l W u : ℝ) : ℝ :=
  l / k * clampAbs (k * W) u + (1 - l) / (1 - k) * (u - clampAbs (k * W) u)

/-- Two numbers that may serve as a break and its value. -/
def IsBreakPair (k l : ℝ) : Prop := 0 < k ∧ k ≤ 1 ∧ 0 < l ∧ l ≤ 1 ∧ (k = 1 ↔ l = 1)

theorem IsBreakPair.symm {k l : ℝ} (h : IsBreakPair k l) : IsBreakPair l k :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩

section rescale

variable {k l W u : ℝ}

theorem rescale_neg (hk : 0 ≤ k * W) : rescale k l W (-u) = -rescale k l W u := by
  rw [rescale, rescale, clampAbs_neg hk]
  ring

theorem rescale_of_le (hu : 0 ≤ u) (h : u ≤ k * W) : rescale k l W u = l / k * u := by
  rw [rescale, clampAbs_of_abs_le (by rwa [abs_of_nonneg hu]), sub_self, mul_zero, add_zero]

theorem rescale_of_ge (hk : k ≠ 0) (hW : 0 ≤ k * W) (h : k * W ≤ u) :
    rescale k l W u = l * W + (1 - l) / (1 - k) * (u - k * W) := by
  rw [rescale, clampAbs_of_le hW h]
  field_simp

theorem rescale_spec_of_nonneg (h : IsBreakPair k l) (hu : 0 ≤ u) (huW : u ≤ W) :
    0 ≤ rescale k l W u ∧ rescale k l W u ≤ W ∧ rescale l k W (rescale k l W u) = u ∧
      |rescale k l W u - u| ≤ |l - k| * W := by
  obtain ⟨hk0, hk1, hl0, hl1, hiff⟩ := h
  have hW : 0 ≤ W := hu.trans huW
  have hkW : 0 ≤ k * W := mul_nonneg hk0.le hW
  rcases le_or_gt u (k * W) with hle | hgt
  · rw [rescale_of_le hu hle]
    have h0 : 0 ≤ l / k * u := by positivity
    have hy : l / k * u ≤ l * W := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hl0.le
    refine ⟨h0, hy.trans (mul_le_of_le_one_left hW hl1), ?_, ?_⟩
    · rw [rescale_of_le h0 hy]
      field_simp
    · rw [show l / k * u - u = (l - k) * (u / k) by field_simp, abs_mul,
        abs_of_nonneg (show 0 ≤ u / k by positivity)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hk0).2 (by linarith)) (abs_nonneg _)
  · have hklt : k < 1 := lt_of_le_of_ne hk1 fun h1 => by
      rw [h1, one_mul] at hgt
      linarith
    have hllt : l < 1 := lt_of_le_of_ne hl1 fun h1 => hklt.ne (hiff.2 h1)
    rw [rescale_of_ge hk0.ne' hkW hgt.le]
    set c := (1 - l) / (1 - k) with hc
    have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
    have hpos : 0 ≤ c * (u - k * W) := mul_nonneg hc0 (by linarith)
    have hlW : 0 ≤ l * W := mul_nonneg hl0.le hW
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · calc l * W + c * (u - k * W) ≤ l * W + c * ((1 - k) * W) := by
            gcongr
            linarith
        _ = W := by rw [hc]; field_simp [(sub_pos.2 hklt).ne']; ring
    · rw [rescale_of_ge hl0.ne' hlW (by linarith), hc]
      field_simp [(sub_pos.2 hklt).ne', (sub_pos.2 hllt).ne']
      ring
    · rw [show l * W + c * (u - k * W) - u = (l - k) * ((W - u) / (1 - k)) by
        rw [hc]; field_simp [(sub_pos.2 hklt).ne']; ring, abs_mul,
        abs_of_nonneg (show 0 ≤ (W - u) / (1 - k) from div_nonneg (by linarith) (by linarith))]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by linarith)) (abs_nonneg _)

theorem rescale_spec (h : IsBreakPair k l) (huW : |u| ≤ W) :
    |rescale k l W u| ≤ W ∧ rescale l k W (rescale k l W u) = u ∧
      |rescale k l W u - u| ≤ |l - k| * W := by
  have hW : 0 ≤ W := (abs_nonneg u).trans huW
  rcases le_total 0 u with hu | hu
  · obtain ⟨h0, h1, h2, h3⟩ := rescale_spec_of_nonneg h hu ((le_abs_self u).trans huW)
    exact ⟨by rwa [abs_of_nonneg h0], h2, h3⟩
  · obtain ⟨h0, h1, h2, h3⟩ :=
      rescale_spec_of_nonneg h (neg_nonneg.2 hu) ((neg_le_abs u).trans huW)
    rw [rescale_neg (mul_nonneg h.1.le hW)] at h0 h1 h2 h3
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, by rwa [neg_sub_neg, abs_sub_comm] at h3⟩
    rw [rescale_neg (mul_nonneg h.2.2.1.le hW)] at h2
    exact neg_inj.1 h2

/-- The two ends stay. -/
theorem rescale_self (h : IsBreakPair k l) (hu : |u| = W) : rescale k l W u = u := by
  obtain ⟨hk0, hk1, hl0, hl1, hiff⟩ := h
  have key : ∀ x : ℝ, x = W → rescale k l W x = x := fun x hx => by
    subst hx
    have hx0 : 0 ≤ x := hu ▸ abs_nonneg u
    rcases hk1.lt_or_eq with hlt | rfl
    · rw [rescale_of_ge hk0.ne' (mul_nonneg hk0.le hx0) (mul_le_of_le_one_left hx0 hlt.le)]
      field_simp [(sub_pos.2 hlt).ne']
      ring
    · rw [rescale_of_le hx0 (one_mul x).ge, hiff.1 rfl, div_one, one_mul]
  rcases le_total 0 u with h0 | h0
  · exact key u ((abs_of_nonneg h0).symm.trans hu)
  · have h1 := key (-u) ((abs_of_nonpos h0).symm.trans hu)
    rw [rescale_neg (mul_nonneg hk0.le (hu ▸ abs_nonneg u))] at h1
    exact neg_inj.1 h1

/-- A break goes to its value. -/
theorem rescale_break (hk : 0 < k) (hW : 0 ≤ W) :
    rescale k l W (k * W) = l * W := by
  rw [rescale_of_le (mul_nonneg hk.le hW) le_rfl]
  field_simp

end rescale

/-- Half the width of the body at the height `v` and the depth `m`. -/
def width (v m : ℝ) : ℝ := √(1 - m ^ 2 / (1 - v ^ 2))

theorem width_le_one {v : ℝ} (m : ℝ) (hv : v ^ 2 ≤ 1) : width v m ≤ 1 := by
  rw [width, sqrt_le_one]
  have : 0 ≤ m ^ 2 / (1 - v ^ 2) := div_nonneg (sq_nonneg m) (by linarith)
  linarith

theorem abs_le_width {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ body) :
    |p 0| ≤ width (p 1) (p 2) := by
  obtain ⟨h0, h1, h2⟩ := hp
  refine abs_le_sqrt ?_
  rcases h1.lt_or_eq with hlt | heq
  · have : p 2 ^ 2 / (1 - p 1 ^ 2) ≤ 1 - p 0 ^ 2 := (div_le_iff₀ (by linarith)).2 h2
    linarith
  · rw [heq, sub_self, div_zero, sub_zero]
    exact h0

/-- A point moved horizontally within the width stays in the body. -/
theorem vec_mem_body {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ body) {x : ℝ}
    (hx : |x| ≤ width (p 1) (p 2)) : vec x (p 1) (p 2) ∈ body := by
  obtain ⟨h0, h1, h2⟩ := hp
  have hw1 : x ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).2 (hx.trans (width_le_one _ h1))
  refine ⟨by simpa using hw1, by simpa using h1, ?_⟩
  simp only [vec_apply_zero, vec_apply_one, vec_apply_two]
  rcases h1.lt_or_eq with hlt | heq
  · have hW0 : 0 ≤ 1 - p 2 ^ 2 / (1 - p 1 ^ 2) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      calc p 2 ^ 2 ≤ (1 - p 0 ^ 2) * (1 - p 1 ^ 2) := h2
        _ ≤ 1 * (1 - p 1 ^ 2) := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (p 0)])
            (by linarith)
        _ = 1 - p 1 ^ 2 := one_mul _
    have hsq : x ^ 2 ≤ 1 - p 2 ^ 2 / (1 - p 1 ^ 2) := by
      rw [← sq_abs, ← sq_sqrt hW0]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [← div_le_iff₀ (by linarith)]
    linarith
  · rw [heq, sub_self, mul_zero] at h2 ⊢
    exact h2

/-- A curve of breaks, in the interior except at the two ends. -/
structure IsBreakCurve (k : ℝ → ℝ) : Prop where
  continuous : Continuous k
  pos : ∀ v, 0 < k v
  le_one : ∀ v : ℝ, v ^ 2 ≤ 1 → k v ≤ 1
  eq_one_iff : ∀ v : ℝ, v ^ 2 ≤ 1 → (k v = 1 ↔ v ^ 2 = 1)

theorem IsBreakCurve.pair {k l : ℝ → ℝ} (hk : IsBreakCurve k) (hl : IsBreakCurve l) {v : ℝ}
    (hv : v ^ 2 ≤ 1) : IsBreakPair (k v) (l v) :=
  ⟨hk.pos v, hk.le_one v hv, hl.pos v, hl.le_one v hv,
    (hk.eq_one_iff v hv).trans (hl.eq_one_iff v hv).symm⟩

variable {k l : ℝ → ℝ}

/-- The rescaling that moves one curve of breaks to another. -/
def rescaleMap (hk : IsBreakCurve k) (hl : IsBreakCurve l) (p : body) : body :=
  ⟨vec (rescale (k (p.1 1)) (l (p.1 1)) (width (p.1 1) (p.1 2)) (p.1 0)) (p.1 1) (p.1 2),
    vec_mem_body p.2 (rescale_spec (hk.pair hl p.2.2.1) (abs_le_width p.2)).1⟩

theorem continuous_rescaleMap (hk : IsBreakCurve k) (hl : IsBreakCurve l) :
    Continuous (rescaleMap hk hl) := by
  refine Continuous.subtype_mk (continuous_vec ?_ (by fun_prop) (by fun_prop)) _
  rw [continuous_iff_continuousAt]
  intro p
  have hkc := hk.continuous
  have hlc := hl.continuous
  rcases p.2.2.1.lt_or_eq with hlt | heq
  · have hk1 : k (p.1 1) ≠ 1 := fun h => hlt.ne ((hk.eq_one_iff _ p.2.2.1).1 h)
    have hm : ContinuousAt (fun q : body => width (q.1 1) (q.1 2)) p := by
      unfold width
      exact (continuousAt_const.sub (ContinuousAt.div (by fun_prop) (by fun_prop)
        (by linarith))).sqrt
    have hK : ContinuousAt (fun q : body => k (q.1 1)) p := by fun_prop
    have hL : ContinuousAt (fun q : body => l (q.1 1)) p := by fun_prop
    have hu : ContinuousAt (fun q : body => q.1 0) p := by fun_prop
    have hC : ContinuousAt (fun q : body =>
        clampAbs (k (q.1 1) * width (q.1 1) (q.1 2)) (q.1 0)) p :=
      (hK.mul hm).neg.max ((hK.mul hm).min hu)
    exact ((hL.div hK (hk.pos _).ne').mul hC).add
      (((continuousAt_const.sub hL).div (continuousAt_const.sub hK) (sub_ne_zero.2 hk1.symm)).mul
        (hu.sub hC))
  · have hp1 : k (p.1 1) = 1 := (hk.eq_one_iff _ p.2.2.1).2 heq
    have hp2 : l (p.1 1) = 1 := (hl.eq_one_iff _ p.2.2.1).2 heq
    have hb := rescale_spec (hk.pair hl p.2.2.1) (abs_le_width p.2)
    have hval : rescale (k (p.1 1)) (l (p.1 1)) (width (p.1 1) (p.1 2)) (p.1 0) = p.1 0 := by
      have := hb.2.2
      rw [hp1, hp2, sub_self, abs_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at this
      rwa [hp1, hp2]
    rw [ContinuousAt, hval, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun q : body => |l (q.1 1) - k (q.1 1)| + |q.1 0 - p.1 0|)
      (fun q => norm_nonneg _) (fun q => ?_) ?_
    · rw [Real.norm_eq_abs]
      refine (abs_sub_le _ (q.1 0) _).trans (add_le_add ?_ le_rfl)
      exact (rescale_spec (hk.pair hl q.2.2.1) (abs_le_width q.2)).2.2.trans
        (mul_le_of_le_one_right (abs_nonneg _) (width_le_one _ q.2.2.1))
    · have hg : Continuous fun q : body => |l (q.1 1) - k (q.1 1)| + |q.1 0 - p.1 0| := by fun_prop
      simpa [hp1, hp2] using hg.tendsto p

theorem rescaleMap_rescaleMap (hk : IsBreakCurve k) (hl : IsBreakCurve l) (p : body) :
    rescaleMap hl hk (rescaleMap hk hl p) = p := by
  refine Subtype.ext ?_
  conv_rhs => rw [eq_vec p.1]
  simp only [rescaleMap, vec_apply_zero, vec_apply_one, vec_apply_two]
  rw [(rescale_spec (hk.pair hl p.2.2.1) (abs_le_width p.2)).2.1]

/-- The rescaling as a homeomorphism of the body. -/
def bodyRescale (hk : IsBreakCurve k) (hl : IsBreakCurve l) : body ≃ₜ body where
  toFun := rescaleMap hk hl
  invFun := rescaleMap hl hk
  left_inv := rescaleMap_rescaleMap hk hl
  right_inv := rescaleMap_rescaleMap hl hk
  continuous_toFun := continuous_rescaleMap hk hl
  continuous_invFun := continuous_rescaleMap hl hk

theorem coe_bodyRescale (hk : IsBreakCurve k) (hl : IsBreakCurve l) (p : body) :
    (bodyRescale hk hl p : EuclideanSpace ℝ (Fin 3)) =
      vec (rescale (k (p.1 1)) (l (p.1 1)) (width (p.1 1) (p.1 2)) (p.1 0)) (p.1 1) (p.1 2) :=
  rfl

/-! ### The twist -/

variable {δ : Circle → ℝ}

/-- The angle of the twist: the lag, cut off so as to vanish on the boundary torus. -/
def twistAngle (δ : Circle → ℝ) (x : closedBall (0 : ℂ) 1 × Circle) : ℝ :=
  clampAbs (4 * π * (1 - ‖(x.1 : ℂ)‖)) (δ x.2)

/-- The turn of the disc over a point of the circle. -/
def turn (δ : Circle → ℝ) (n : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) : Circle :=
  x.2 ^ n * Circle.exp (n * twistAngle δ x)

/-- The twist of the solid torus. -/
def twist (δ : Circle → ℝ) (n : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) :
    closedBall (0 : ℂ) 1 × Circle :=
  (⟨x.1 * (turn δ n x : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one]
    exact mem_closedBall_zero_iff.1 x.1.2⟩, x.2)

theorem continuous_twist (hδ : Continuous δ) (n : ℤ) : Continuous (twist δ n) := by
  have h : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => x.2 ^ n := continuous_snd.zpow n
  have ht : Continuous (twistAngle δ) := by
    unfold twistAngle clampAbs
    fun_prop
  exact (((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
    (h.mul (Circle.exp.continuous.comp (continuous_const.mul ht))))).subtype_mk _).prodMk
    continuous_snd

theorem norm_fst_twist (δ : Circle → ℝ) (n : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) :
    ‖((twist δ n x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖ := by
  simp [twist, Circle.norm_coe]

theorem twist_twist (δ : Circle → ℝ) (n : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) :
    twist δ (-n) (twist δ n x) = x := by
  have h : twistAngle δ (twist δ n x) = twistAngle δ x := by
    simp only [twistAngle, norm_fst_twist]
    rfl
  refine Prod.ext (Subtype.ext ?_) rfl
  show (x.1 : ℂ) * (turn δ n x : ℂ) * (turn δ (-n) (twist δ n x) : ℂ) = x.1
  rw [mul_assoc, ← Circle.coe_mul, turn, turn, h, show (twist δ n x).2 = x.2 from rfl,
    zpow_neg, Int.cast_neg, neg_mul, Circle.exp_neg, ← mul_inv, mul_inv_cancel, Circle.coe_one,
    mul_one]

theorem twistAngle_flip (hδ : ∀ u, δ u⁻¹ = -δ u) (x : closedBall (0 : ℂ) 1 × Circle) :
    twistAngle δ (TwoBridgeCover.flip x) = -twistAngle δ x := by
  have hc : 0 ≤ 4 * π * (1 - ‖(x.1 : ℂ)‖) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (mem_closedBall_zero_iff.1 x.1.2))
  simp [twistAngle, hδ, clampAbs_neg hc]

theorem twist_flip (hδ : ∀ u, δ u⁻¹ = -δ u) (n : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) :
    twist δ n (TwoBridgeCover.flip x) = TwoBridgeCover.flip (twist δ n x) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show conj (x.1 : ℂ) * (turn δ n (TwoBridgeCover.flip x) : ℂ) = conj ((x.1 : ℂ) * _)
  rw [map_mul, ← Circle.coe_inv_eq_conj, turn, turn, twistAngle_flip hδ,
    TwoBridgeCover.flip_snd, inv_zpow, mul_neg, Circle.exp_neg, mul_inv]

theorem descend_twist_flip (hδ : ∀ u, δ u⁻¹ = -δ u) (n : ℤ)
    (x : closedBall (0 : ℂ) 1 × Circle) :
    bodyProj (twist δ n (TwoBridgeCover.flip x)) = bodyProj (twist δ n x) := by
  rw [twist_flip hδ, eq_comm, bodyProj_eq_iff]
  exact Or.inr rfl

/-- The twist as a homeomorphism of the body. -/
def bodyTwist (hc : Continuous δ) (hδ : ∀ u, δ u⁻¹ = -δ u) (n : ℤ) : body ≃ₜ body where
  toFun := descend (bodyProj ∘ twist δ n)
  invFun := descend (bodyProj ∘ twist δ (-n))
  left_inv p := by
    obtain ⟨x, rfl⟩ := surjective_bodyProj p
    rw [descend_bodyProj (descend_twist_flip hδ n), Function.comp_apply,
      descend_bodyProj (descend_twist_flip hδ (-n)), Function.comp_apply, twist_twist]
  right_inv p := by
    obtain ⟨x, rfl⟩ := surjective_bodyProj p
    rw [descend_bodyProj (descend_twist_flip hδ (-n)), Function.comp_apply,
      descend_bodyProj (descend_twist_flip hδ n), Function.comp_apply]
    nth_rw 1 [← neg_neg n]
    rw [twist_twist]
  continuous_toFun :=
    continuous_descend (descend_twist_flip hδ n) (continuous_bodyProj.comp (continuous_twist hc n))
  continuous_invFun :=
    continuous_descend (descend_twist_flip hδ (-n))
      (continuous_bodyProj.comp (continuous_twist hc (-n)))

theorem bodyTwist_bodyProj (hc : Continuous δ) (hδ : ∀ u, δ u⁻¹ = -δ u) (n : ℤ)
    (x : closedBall (0 : ℂ) 1 × Circle) :
    bodyTwist hc hδ n (bodyProj x) = bodyProj (twist δ n x) :=
  descend_bodyProj (f := bodyProj ∘ twist δ n) (descend_twist_flip hδ n) x

/-- On the boundary torus the twist turns the disc by the power of the circle coordinate. -/
theorem turn_boundary (δ : Circle → ℝ) (n : ℤ) (a b : Circle) :
    turn δ n (boundary a b) = b ^ n := by
  simp [turn, twistAngle, boundary, clampAbs_zero, Circle.norm_coe]

/-- Where the lag is small the twist turns by its full amount. -/
theorem turn_of_abs_le (δ : Circle → ℝ) (n : ℤ) {x : closedBall (0 : ℂ) 1 × Circle}
    (h : |δ x.2| ≤ 4 * π * (1 - ‖(x.1 : ℂ)‖)) :
    turn δ n x = x.2 ^ n * Circle.exp (n * δ x.2) := by
  rw [turn, twistAngle, clampAbs_of_abs_le h]

end Knot.PretzelCover
