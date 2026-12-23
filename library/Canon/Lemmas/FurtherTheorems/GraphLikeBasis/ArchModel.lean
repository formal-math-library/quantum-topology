/-
A strip round a hole and a disc between it and a line.
-/
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A strip round a hole

In the plane, the lower half of a round annulus about `(3, 0)` is a strip.  It ends at a disc, which
lies above it and reaches to the line `y = 4`.  The two together are the part between this line and
the graph of a function, less a round disc.

## Main definitions and results

* `FurtherTheorems.GraphLikeBasis.archStrip`, `FurtherTheorems.GraphLikeBasis.archDisc`: the strip and the
  disc.
* `FurtherTheorems.GraphLikeBasis.nonempty_archDisc_homeomorph`: the disc is a disc.
* `FurtherTheorems.GraphLikeBasis.archDisc_union`: their union.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The radius of a line of the strip. -/
def archRadius (t : ℝ) : ℝ := 21 / 16 + t / 16

/-- The strip round the hole. -/
def archStrip (p : ℝ × ℝ) : ℝ × ℝ :=
  (3 + archRadius p.2 * cos (π * p.1), -(archRadius p.2 * sin (π * p.1)))

/-- The disc between the strip and the line `y = 4`. -/
def archDisc : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc 0 4 ∧ |p.1 - 3| ≤ 11 / 8 + p.2 / 32 ∧ 25 / 16 ≤ (p.1 - 3) ^ 2 + p.2 ^ 2}

theorem archRadius_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    archRadius t ∈ Icc (5 / 4 : ℝ) (11 / 8) := by
  constructor <;> simp only [archRadius] <;> linarith [ht.1, ht.2]

theorem sq_archStrip (p : ℝ × ℝ) :
    ((archStrip p).1 - 3) ^ 2 + (archStrip p).2 ^ 2 = archRadius p.2 ^ 2 := by
  simp only [archStrip]
  linear_combination archRadius p.2 ^ 2 * sin_sq_add_cos_sq (π * p.1)

theorem contDiff_archStrip : ContDiff ℝ ∞ archStrip := by
  unfold archStrip archRadius
  fun_prop

/-- The strip is immersed. -/
theorem injective_fderiv_archStrip {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    Function.Injective (fderiv ℝ archStrip p) := by
  obtain ⟨s, t⟩ := p
  have hR : HasFDerivAt (fun p : ℝ × ℝ => archRadius p.2) _ (s, t) :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t))).mul_const (16 : ℝ)⁻¹).const_add (21 / 16)
  have hA : HasFDerivAt (fun p : ℝ × ℝ => π * p.1) _ (s, t) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, t))).const_mul π
  have h : HasFDerivAt archStrip _ (s, t) :=
    ((hR.mul hA.cos).const_add 3).prodMk (hR.mul hA.sin).neg
  rw [h.fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hv
  have h1 : archRadius t * (-sin (π * s) * (π * a)) + cos (π * s) * (16⁻¹ * b) = 0 :=
    congrArg Prod.fst hv
  have h2 : -(archRadius t * (cos (π * s) * (π * a)) + sin (π * s) * (16⁻¹ * b)) = 0 :=
    congrArg Prod.snd hv
  have h3 := sin_sq_add_cos_sq (π * s)
  have h4 : archRadius t * π * a = 0 := by
    linear_combination -sin (π * s) * h1 - cos (π * s) * h2 - archRadius t * π * a * h3
  have h5 : b = 0 := by linear_combination 16 * cos (π * s) * h1 - 16 * sin (π * s) * h2 - b * h3
  have h6 := (archRadius_mem hp).1
  rw [(mul_eq_zero.1 h4).resolve_left (by have := pi_pos; positivity), h5]
  rfl

/-- The strip is embedded. -/
theorem injOn_archStrip : InjOn archStrip (Icc 0 1 ×ˢ Icc (-1) 1) := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ h
  have h1 := sq_archStrip (s, t)
  rw [h, sq_archStrip] at h1
  have h2 := archRadius_mem ht
  have h3 := archRadius_mem ht'
  have h4 : archRadius t' = archRadius t :=
    (pow_left_inj₀ (by linarith [h3.1]) (by linarith [h2.1]) two_ne_zero).1 h1
  have h5 : t' = t := by simpa [archRadius] using h4
  subst h5
  have h6 : cos (π * s) = cos (π * s') := by
    have := congrArg Prod.fst h
    simp only [archStrip, add_right_inj] at this
    exact mul_left_cancel₀ (by linarith [h2.1]) this
  have h7 := injOn_cos ⟨by have := pi_pos; nlinarith [hs.1], by have := pi_pos; nlinarith [hs.2]⟩
    ⟨by have := pi_pos; nlinarith [hs'.1], by have := pi_pos; nlinarith [hs'.2]⟩ h6
  rw [mul_left_cancel₀ pi_ne_zero h7]

theorem archStrip_snd_nonpos {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    (archStrip p).2 ≤ 0 := by
  have hπ := pi_pos
  exact neg_nonpos.2 (mul_nonneg (by linarith [(archRadius_mem hp.2).1])
    (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hp.1.1]) (by nlinarith [hp.1.2])))

/-- The strip meets the disc in its ends. -/
theorem archStrip_mem_archDisc_iff {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    archStrip p ∈ archDisc ↔ ∃ b : Bool, p.1 = if b then 1 else 0 := by
  obtain ⟨s, t⟩ := p
  have hR := archRadius_mem hp.2
  have hπ := pi_pos
  constructor
  · intro h
    have h1 : archRadius t * sin (π * s) = 0 :=
      neg_eq_zero.1 (le_antisymm (archStrip_snd_nonpos hp) h.1.1)
    have h2 := (mul_eq_zero.1 h1).resolve_left (by linarith [hR.1])
    by_contra hne
    push Not at hne
    have h3 := hne false
    have h4 := hne true
    refine (sin_pos_of_pos_of_lt_pi (mul_pos hπ (lt_of_le_of_ne hp.1.1 (Ne.symm h3))) ?_).ne' h2
    exact (mul_lt_iff_lt_one_right hπ).2 (lt_of_le_of_ne hp.1.2 h4)
  · have key : ∀ c : ℝ, |c| = 1 → (3 + archRadius t * c, (0 : ℝ)) ∈ archDisc := fun c hc => by
      refine ⟨by simp, ?_, ?_⟩
      · show |3 + archRadius t * c - 3| ≤ 11 / 8 + 0 / 32
        rw [add_sub_cancel_left, abs_mul, hc, mul_one, abs_of_pos (by linarith [hR.1])]
        linarith [hR.2]
      · show 25 / 16 ≤ (3 + archRadius t * c - 3) ^ 2 + 0 ^ 2
        rw [add_sub_cancel_left, mul_pow, ← sq_abs c, hc]
        nlinarith [hR.1]
    rintro ⟨b, rfl : s = _⟩
    cases b
    · simpa [archStrip] using key 1 (by simp)
    · simpa [archStrip] using key (-1) (by simp)

/-- The strip is the lower half of the annulus. -/
theorem image_archStrip : archStrip '' (Icc 0 1 ×ˢ Icc (-1) 1) =
    {p | p.2 ≤ 0 ∧ (p.1 - 3) ^ 2 + p.2 ^ 2 ∈ Icc (25 / 16 : ℝ) (121 / 64)} := by
  ext p
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have h1 := archRadius_mem ht
    refine ⟨archStrip_snd_nonpos ⟨hs, ht⟩, ?_⟩
    rw [sq_archStrip]
    constructor <;> nlinarith [h1.1, h1.2]
  · obtain ⟨x, y⟩ := p
    rintro ⟨hy : y ≤ 0, h : (x - 3) ^ 2 + y ^ 2 ∈ Icc (25 / 16 : ℝ) (121 / 64)⟩
    set R := √((x - 3) ^ 2 + y ^ 2) with hR
    have hR2 : R ^ 2 = (x - 3) ^ 2 + y ^ 2 := sq_sqrt (by positivity)
    have h1 : 5 / 4 ≤ R := le_sqrt_of_sq_le (by linarith [h.1])
    have h2 : R ≤ 11 / 8 := sqrt_le_iff.2 ⟨by norm_num, by linarith [h.2]⟩
    have hR0 : 0 < R := by linarith
    have h3 : |(x - 3) / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hR0, div_le_one hR0]
      exact abs_le_of_sq_le_sq (by rw [hR2]; nlinarith) hR0.le
    have h4 : √(1 - ((x - 3) / R) ^ 2) = -y / R := by
      rw [sqrt_eq_iff_mul_self_eq (by linarith [(sq_le_one_iff_abs_le_one _).2 h3])
        (div_nonneg (by linarith) hR0.le)]
      field_simp
      linarith
    have hπ : π * (arccos ((x - 3) / R) / π) = arccos ((x - 3) / R) := by
      field_simp
    refine ⟨(arccos ((x - 3) / R) / π, 16 * R - 21), ⟨⟨div_nonneg (arccos_nonneg _) pi_pos.le,
      (div_le_one pi_pos).2 (arccos_le_pi _)⟩, by constructor <;> linarith⟩, ?_⟩
    have h5 : archRadius (16 * R - 21) = R := by simp only [archRadius]; ring
    simp only [archStrip, hπ, h5, cos_arccos (abs_le.1 h3).1 (abs_le.1 h3).2, sin_arccos, h4]
    ext
    · simp only
      field_simp
      ring
    · simp only
      field_simp

/-- The height of the hole over a point of the line `y = 0`. -/
def holeHeight (x : ℝ) : ℝ := √(25 / 16 - (x - 3) ^ 2)

theorem holeHeight_mem (x : ℝ) : holeHeight x ∈ Icc (0 : ℝ) (5 / 4) :=
  ⟨sqrt_nonneg _, sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (x - 3)]⟩⟩

theorem holeHeight_le {x y : ℝ} (hy : 0 ≤ y) (h : 25 / 16 ≤ (x - 3) ^ 2 + y ^ 2) :
    holeHeight x ≤ y :=
  sqrt_le_iff.2 ⟨hy, by linarith⟩

theorem le_sq_holeHeight (x : ℝ) : 25 / 16 ≤ (x - 3) ^ 2 + holeHeight x ^ 2 := by
  rcases le_total (25 / 16 - (x - 3) ^ 2) 0 with h | h
  · linarith [sq_nonneg (holeHeight x)]
  · rw [holeHeight, sq_sqrt h]
    linarith

theorem continuous_holeHeight : Continuous holeHeight := by
  unfold holeHeight
  fun_prop

/-- A vertical map which carries a trapezium to the disc. -/
def archLift : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, holeHeight p.1 + p.2 * (1 - holeHeight p.1 / 4))
  invFun p := (p.1, (p.2 - holeHeight p.1) / (1 - holeHeight p.1 / 4))
  left_inv p := Prod.ext rfl (by
    have := (holeHeight_mem p.1).2
    show (holeHeight p.1 + p.2 * (1 - holeHeight p.1 / 4) - holeHeight p.1) / _ = p.2
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (by linarith)])
  right_inv p := Prod.ext rfl (by
    have := (holeHeight_mem p.1).2
    show holeHeight p.1 + (p.2 - holeHeight p.1) / _ * (1 - holeHeight p.1 / 4) = p.2
    rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel])
  continuous_toFun := by
    have := continuous_holeHeight
    fun_prop
  continuous_invFun := by
    have := continuous_holeHeight
    fun_prop (disch := exact fun p => by have := (holeHeight_mem p.1).2; linarith)

/-- The disc is a disc. -/
theorem nonempty_archDisc_homeomorph :
    Nonempty (archDisc ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  set T : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 4 ∧ |p.1 - 3| ≤ 11 / 8 + p.2 / 32} with hT
  have hc : Convex ℝ T := by
    rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h1', h2'⟩ a b ha hb hab
    simp only [mem_Icc, abs_le] at h1 h2 h1' h2'
    obtain rfl : b = 1 - a := by linarith
    refine ⟨⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> nlinarith
  have hcl : IsClosed T := (isClosed_Icc.preimage continuous_snd).inter
    (isClosed_le (f := fun p : ℝ × ℝ => |p.1 - 3|) (g := fun p => 11 / 8 + p.2 / 32)
      (by fun_prop) (by fun_prop))
  have hcomp : IsCompact T :=
    (isCompact_Icc (a := ((3 / 2, 0) : ℝ × ℝ)) (b := (9 / 2, 4))).of_isClosed_subset hcl
      fun p ⟨h1, h2⟩ => by
        have := abs_le.1 h2
        exact ⟨⟨by linarith [h1.2], h1.1⟩, ⟨by linarith [h1.2], h1.2⟩⟩
  have hi : (interior T).Nonempty := by
    refine ⟨(3, 2), mem_interior_iff_mem_nhds.2 (mem_of_superset (prod_mem_nhds
      (Icc_mem_nhds (show (2 : ℝ) < 3 by norm_num) (show (3 : ℝ) < 4 by norm_num))
      (Icc_mem_nhds (show (1 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 3 by norm_num)))
      fun p ⟨h1, h2⟩ => ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, abs_le.2 ⟨?_, ?_⟩⟩)⟩ <;>
    linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨e, -⟩ := hc.exists_homeomorph_of_finrank_eq (by simp) hcomp hi
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (isCompact_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0, by simp⟩)
  have h : archLift '' T = archDisc := by
    refine Subset.antisymm ?_ fun p hp => ⟨archLift.symm p, ?_, archLift.apply_symm_apply p⟩
    · rintro _ ⟨⟨x, y⟩, ⟨h1 : y ∈ Icc (0 : ℝ) 4, h2 : |x - 3| ≤ 11 / 8 + y / 32⟩, rfl⟩
      have ha := holeHeight_mem x
      have h3 := le_sq_holeHeight x
      have h4 : holeHeight x ≤ holeHeight x + y * (1 - holeHeight x / 4) := by
        nlinarith [h1.1, ha.2]
      have h5 : y ≤ holeHeight x + y * (1 - holeHeight x / 4) := by nlinarith [h1.2, ha.1]
      refine ⟨⟨h1.1.trans h5, ?_⟩, ?_, ?_⟩
      · show holeHeight x + y * (1 - holeHeight x / 4) ≤ 4
        nlinarith [h1.2, ha.2]
      · show |x - 3| ≤ 11 / 8 + (holeHeight x + y * (1 - holeHeight x / 4)) / 32
        linarith
      · show 25 / 16 ≤ (x - 3) ^ 2 + (holeHeight x + y * (1 - holeHeight x / 4)) ^ 2
        nlinarith [ha.1]
    · obtain ⟨x, y⟩ := p
      obtain ⟨h1 : y ∈ Icc (0 : ℝ) 4, h2 : |x - 3| ≤ 11 / 8 + y / 32,
        h3 : 25 / 16 ≤ (x - 3) ^ 2 + y ^ 2⟩ := hp
      have ha := holeHeight_mem x
      have h4 := holeHeight_le h1.1 h3
      have h5 : 0 < 1 - holeHeight x / 4 := by linarith [ha.2]
      refine ⟨⟨div_nonneg (sub_nonneg.2 h4) h5.le, ?_⟩, ?_⟩
      · show (y - holeHeight x) / (1 - holeHeight x / 4) ≤ 4
        rw [div_le_iff₀ h5]
        linarith [h1.2]
      · show |x - 3| ≤ 11 / 8 + (y - holeHeight x) / (1 - holeHeight x / 4) / 32
        rcases le_or_gt |x - 3| (11 / 8) with h6 | h6
        · have : 0 ≤ (y - holeHeight x) / (1 - holeHeight x / 4) :=
            div_nonneg (sub_nonneg.2 h4) h5.le
          linarith
        · have h7 : holeHeight x = 0 := by
            refine sqrt_eq_zero_of_nonpos ?_
            rw [← sq_abs]
            nlinarith
          rw [h7]
          simpa using h2
  exact ⟨((archLift.image T).trans (Homeomorph.setCongr h)).symm.trans e⟩

/-- The round disc inside the strip. -/
def holeDisc : Set (ℝ × ℝ) := {p | (p.1 - 3) ^ 2 + p.2 ^ 2 ≤ 25 / 16}

/-- The function whose graph is the lower boundary of the strip and the disc. -/
def archBase (x : ℝ) : ℝ := 32 * max 0 (|x - 3| - 11 / 8) - √(121 / 64 - (x - 3) ^ 2)

theorem continuous_archBase : Continuous archBase := by
  unfold archBase
  fun_prop

/-- The part between the line `y = 4` and the lower boundary of the strip and the disc. -/
def archBody : Set (ℝ × ℝ) := {p | archBase p.1 ≤ p.2 ∧ p.2 ≤ 4}

theorem archBase_mem (x : ℝ) : archBase x ∈ Ici (-(11 / 8) : ℝ) := by
  have h1 : √(121 / 64 - (x - 3) ^ 2) ≤ 11 / 8 :=
    sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (x - 3)]⟩
  have h2 : 0 ≤ max 0 (|x - 3| - 11 / 8) := le_max_left _ _
  show -(11 / 8) ≤ archBase x
  rw [archBase]
  linarith

theorem abs_le_of_archBase_le {x : ℝ} (hx : archBase x ≤ 4) : |x - 3| ≤ 3 / 2 := by
  by_contra h
  push Not at h
  have h1 : √(121 / 64 - (x - 3) ^ 2) = 0 := sqrt_eq_zero_of_nonpos (by
    rw [← sq_abs]
    nlinarith)
  rw [archBase, h1, max_eq_right (by linarith)] at hx
  linarith

theorem isCompact_archBody : IsCompact archBody := by
  have h := continuous_archBase
  refine (isCompact_Icc (a := ((3 / 2, -(11 / 8)) : ℝ × ℝ)) (b := (9 / 2, 4))).of_isClosed_subset
    ((isClosed_le (h.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)) fun p hp => ?_
  have h1 := abs_le.1 (abs_le_of_archBase_le (hp.1.trans hp.2))
  exact ⟨⟨by linarith [h1.1], (archBase_mem p.1).trans hp.1⟩, ⟨by linarith [h1.2], hp.2⟩⟩

/-- The strip, the disc and the disc inside the strip fill the part between a graph and a line. -/
theorem archDisc_union : archDisc ∪ archStrip '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ holeDisc =
    archBody := by
  rw [image_archStrip]
  ext ⟨x, y⟩
  have h0 : (x - 3) ^ 2 + y ^ 2 ≤ 121 / 64 → archBase x ≤ y := fun h => by
    have h1 : |x - 3| ≤ 11 / 8 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    have h2 := abs_le_sqrt (show y ^ 2 ≤ 121 / 64 - (x - 3) ^ 2 by linarith)
    rw [archBase, max_eq_left (by linarith)]
    linarith [neg_abs_le y]
  constructor
  · rintro ((⟨h1 : y ∈ Icc (0 : ℝ) 4, h2 : |x - 3| ≤ 11 / 8 + y / 32, -⟩ |
      ⟨h1 : y ≤ 0, h2 : (x - 3) ^ 2 + y ^ 2 ∈ Icc (25 / 16 : ℝ) (121 / 64)⟩) |
      (h1 : (x - 3) ^ 2 + y ^ 2 ≤ 25 / 16))
    · refine ⟨?_, h1.2⟩
      have h3 : max 0 (|x - 3| - 11 / 8) ≤ y / 32 := max_le (by linarith [h1.1]) (by linarith)
      show archBase x ≤ y
      have := sqrt_nonneg (121 / 64 - (x - 3) ^ 2)
      rw [archBase]
      linarith
    · exact ⟨h0 h2.2, by show y ≤ 4; linarith⟩
    · exact ⟨h0 (by linarith), by show y ≤ 4; nlinarith [sq_nonneg (x - 3)]⟩
  · rintro ⟨h1 : archBase x ≤ y, h2 : y ≤ 4⟩
    rcases le_total ((x - 3) ^ 2 + y ^ 2) (25 / 16) with h3 | h3
    · exact Or.inr h3
    rw [archBase] at h1
    rcases le_or_gt |x - 3| (11 / 8) with h4 | h4
    · rw [max_eq_left (by linarith)] at h1
      rcases le_total 0 y with h5 | h5
      · exact Or.inl (Or.inl ⟨⟨h5, h2⟩, by show |x - 3| ≤ 11 / 8 + y / 32; linarith, h3⟩)
      · refine Or.inl (Or.inr ⟨h5, h3, ?_⟩)
        have h6 : 0 ≤ 121 / 64 - (x - 3) ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (x - 3)]
        have h7 := sq_sqrt h6
        show (x - 3) ^ 2 + y ^ 2 ≤ 121 / 64
        nlinarith
    · rw [max_eq_right (by linarith), sqrt_eq_zero_of_nonpos (by
        rw [← sq_abs]
        nlinarith)] at h1
      exact Or.inl (Or.inl ⟨⟨by linarith, h2⟩, by show |x - 3| ≤ 11 / 8 + y / 32; linarith, h3⟩)

theorem isCompact_archStrip : IsCompact (archStrip '' (Icc 0 1 ×ˢ Icc (-1) 1)) :=
  (isCompact_Icc.prod isCompact_Icc).image contDiff_archStrip.continuous

theorem isCompact_archDisc : IsCompact archDisc := by
  obtain ⟨e⟩ := nonempty_archDisc_homeomorph
  have := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

theorem isCompact_holeDisc : IsCompact holeDisc :=
  isCompact_archBody.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
    (subset_union_right.trans archDisc_union.subset)

/-- The strip and the disc meet the disc inside the strip in its boundary circle. -/
theorem archDisc_inter : (archDisc ∪ archStrip '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∩ holeDisc =
    {p | (p.1 - 3) ^ 2 + p.2 ^ 2 = 25 / 16} := by
  rw [image_archStrip]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨-, -, h⟩ | ⟨-, h, -⟩, h'⟩ <;> exact le_antisymm h' h
  · intro (h : (x - 3) ^ 2 + y ^ 2 = 25 / 16)
    refine ⟨?_, h.le⟩
    have h1 : |x - 3| ≤ 5 / 4 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    have h2 : |y| ≤ 5 / 4 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    rcases le_total 0 y with h3 | h3
    · exact Or.inl ⟨⟨h3, by linarith [le_abs_self y]⟩,
        by show |x - 3| ≤ 11 / 8 + y / 32; linarith, h.ge⟩
    · exact Or.inr ⟨h3, h.ge, h.le.trans (by norm_num)⟩

/-- A vertical map of the plane which carries the graph of `k` to the line `y = 4` where it lies
below it, and is the identity where it lies above and far from it. -/
def rimPush {k : ℝ → ℝ} (hk : Continuous k) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, max p.2 (4 + min (3 / 2 * (p.2 - k p.1)) (1 / 2 * (p.2 - k p.1))))
  invFun p := (p.1, min p.2 (k p.1 + max (2 / 3 * (p.2 - 4)) (2 * (p.2 - 4))))
  left_inv p := Prod.ext rfl (by
    obtain ⟨x, y⟩ := p
    show min (max y (4 + min (3 / 2 * (y - k x)) (1 / 2 * (y - k x)))) (k x +
      max (2 / 3 * (max y (4 + min (3 / 2 * (y - k x)) (1 / 2 * (y - k x))) - 4))
        (2 * (max y (4 + min (3 / 2 * (y - k x)) (1 / 2 * (y - k x))) - 4))) = y
    rcases le_total (y - k x) 0 with h | h
    · rw [min_eq_left (a := 3 / 2 * (y - k x)) (by linarith)]
      rcases le_total y (4 + 3 / 2 * (y - k x)) with h' | h'
      · rw [max_eq_right h', max_eq_left (by linarith), min_eq_right (by linarith)]
        ring
      · rw [max_eq_left h', min_eq_left]
        exact le_add_of_sub_left_le (le_max_of_le_left (by linarith))
    · rw [min_eq_right (a := 3 / 2 * (y - k x)) (by linarith)]
      rcases le_total y (4 + 1 / 2 * (y - k x)) with h' | h'
      · rw [max_eq_right h', max_eq_right (by linarith), min_eq_right (by linarith)]
        ring
      · rw [max_eq_left h', min_eq_left]
        exact le_add_of_sub_left_le (le_max_of_le_right (by linarith)))
  right_inv p := Prod.ext rfl (by
    obtain ⟨x, y⟩ := p
    show max (min y (k x + max (2 / 3 * (y - 4)) (2 * (y - 4)))) (4 +
      min (3 / 2 * (min y (k x + max (2 / 3 * (y - 4)) (2 * (y - 4))) - k x))
        (1 / 2 * (min y (k x + max (2 / 3 * (y - 4)) (2 * (y - 4))) - k x))) = y
    rcases le_total y 4 with h | h
    · rw [max_eq_left (a := 2 / 3 * (y - 4)) (by linarith)]
      rcases le_total y (k x + 2 / 3 * (y - 4)) with h' | h'
      · rw [min_eq_left h', max_eq_left]
        exact add_le_of_le_sub_left (min_le_of_left_le (by linarith))
      · rw [min_eq_right h', min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    · rw [max_eq_right (a := 2 / 3 * (y - 4)) (by linarith)]
      rcases le_total y (k x + 2 * (y - 4)) with h' | h'
      · rw [min_eq_left h', max_eq_left]
        exact add_le_of_le_sub_left (min_le_of_right_le (by linarith))
      · rw [min_eq_right h', min_eq_right (by linarith), max_eq_right (by linarith)]
        ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem four_le_rimPush_iff {k : ℝ → ℝ} (hk : Continuous k) (p : ℝ × ℝ) :
    4 ≤ (rimPush hk p).2 ↔ 4 ≤ p.2 ∨ k p.1 ≤ p.2 := by
  show 4 ≤ max p.2 (4 + min (3 / 2 * (p.2 - k p.1)) (1 / 2 * (p.2 - k p.1))) ↔ _
  rw [le_max_iff, le_add_iff_nonneg_right, le_min_iff]
  refine or_congr_right ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩

theorem four_lt_rimPush {k : ℝ → ℝ} (hk : Continuous k) {p : ℝ × ℝ} (hp : k p.1 < p.2) :
    4 < (rimPush hk p).2 :=
  lt_max_of_lt_right (lt_add_of_pos_right _ (lt_min (by linarith) (by linarith)))

theorem rimPush_eq {k : ℝ → ℝ} (hk : Continuous k) {p : ℝ × ℝ}
    (h : 4 ≤ k p.1 ∨ 8 - k p.1 ≤ p.2 ∨ p.2 ≤ 3 * k p.1 - 8) : rimPush hk p = p := by
  refine Prod.ext rfl (max_eq_left ?_)
  rcases le_total (p.2 - k p.1) 0 with h' | h'
  · rw [min_eq_left (by linarith)]
    rcases h with h | h | h <;> linarith
  · rw [min_eq_right (by linarith)]
    rcases h with h | h | h <;> linarith

/-- The radial push of the disc inside the strip, less its centre, to its boundary. -/
def holePush (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (3 + (1 - t + t * (5 / 4 / √((p.1 - 3) ^ 2 + p.2 ^ 2))) * (p.1 - 3),
    (1 - t + t * (5 / 4 / √((p.1 - 3) ^ 2 + p.2 ^ 2))) * p.2)

theorem sqrt_holeDisc_pos {p : ℝ × ℝ} (hp : p ≠ (3, 0)) : 0 < √((p.1 - 3) ^ 2 + p.2 ^ 2) := by
  refine sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun h => hp ?_)
  have h1 : (p.1 - 3) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - 3), sq_nonneg p.2]
  have h2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - 3), sq_nonneg p.2]
  exact Prod.ext (by simpa [sub_eq_zero] using h1) (by simpa using h2)

theorem sqrt_holePush {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ≠ (3, 0)) :
    √(((holePush t p).1 - 3) ^ 2 + (holePush t p).2 ^ 2) =
      (1 - t) * √((p.1 - 3) ^ 2 + p.2 ^ 2) + t * (5 / 4) := by
  have h := sqrt_holeDisc_pos hp
  set R := √((p.1 - 3) ^ 2 + p.2 ^ 2) with hR
  have h2 : R ^ 2 = (p.1 - 3) ^ 2 + p.2 ^ 2 := sq_sqrt (by positivity)
  have h3 : ((holePush t p).1 - 3) ^ 2 + (holePush t p).2 ^ 2 =
      ((1 - t + t * (5 / 4 / R)) * R) ^ 2 := by
    rw [mul_pow, h2]
    simp only [holePush, ← hR]
    ring
  have h4 : (1 - t + t * (5 / 4 / R)) * R = (1 - t) * R + t * (5 / 4) := by
    field_simp
  rw [h3, h4, sqrt_sq (add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) h.le) (by linarith [ht.1]))]

theorem mem_holeDisc_iff {p : ℝ × ℝ} : p ∈ holeDisc ↔ √((p.1 - 3) ^ 2 + p.2 ^ 2) ≤ 5 / 4 := by
  rw [sqrt_le_iff, and_iff_right (by norm_num)]
  norm_num [holeDisc]

theorem holePush_ne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ≠ (3, 0)) :
    holePush t p ≠ (3, 0) := fun h => by
  have h1 := sqrt_holePush ht hp
  have h2 := sqrt_holeDisc_pos hp
  rw [h] at h1
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sqrt_zero] at h1
  rcases ht.1.eq_or_lt with rfl | h3
  · linarith
  · linarith [mul_nonneg (sub_nonneg.2 ht.2) h2.le]

theorem holePush_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ≠ (3, 0))
    (h : p ∈ holeDisc) : holePush t p ∈ holeDisc := by
  rw [mem_holeDisc_iff] at h ⊢
  rw [sqrt_holePush ht hp]
  nlinarith [ht.2]

theorem holePush_zero (p : ℝ × ℝ) : holePush 0 p = p := by
  simp [holePush]

theorem holePush_one_mem {p : ℝ × ℝ} (hp : p ≠ (3, 0)) :
    ((holePush 1 p).1 - 3) ^ 2 + (holePush 1 p).2 ^ 2 = 25 / 16 := by
  have h := sqrt_holePush ⟨zero_le_one, le_rfl⟩ hp
  rw [sub_self, zero_mul, zero_add, one_mul] at h
  have h1 := sq_sqrt (show 0 ≤ ((holePush 1 p).1 - 3) ^ 2 + (holePush 1 p).2 ^ 2 by positivity)
  rw [h] at h1
  linarith

theorem holePush_eq (t : ℝ) {p : ℝ × ℝ} (h : (p.1 - 3) ^ 2 + p.2 ^ 2 = 25 / 16) :
    holePush t p = p := by
  have h1 : √((p.1 - 3) ^ 2 + p.2 ^ 2) = 5 / 4 := by
    rw [h, show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [holePush, h1, div_self (by norm_num), mul_one, sub_add_cancel, one_mul, one_mul,
    add_sub_cancel]

theorem continuousOn_holePush :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => holePush q.1 q.2) {q | q.2 ≠ (3, 0)} := by
  have h : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => 5 / 4 / √((q.2.1 - 3) ^ 2 + q.2.2 ^ 2))
      {q | q.2 ≠ (3, 0)} :=
    continuousOn_const.div (by fun_prop) fun q hq => (sqrt_holeDisc_pos hq).ne'
  unfold holePush
  fun_prop

end FurtherTheorems.GraphLikeBasis
