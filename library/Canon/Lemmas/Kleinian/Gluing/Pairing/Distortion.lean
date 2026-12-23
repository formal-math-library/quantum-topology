/-
Comparison of two Lorentz forms on a convex cone of future vectors.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Comparable forms on a cone

A linear map of a cone of future vectors is bilipschitz for the hyperbolic distance exactly when
the two forms on the cone and their Gram determinants are comparable; then the distance of two
null vectors over the cone changes by a bounded factor as well.  This holds for a cone whose
vectors are all timelike, by compactness, and for a cone with one null edge when both forms take
the same values against that edge, as they do when horocycles about it are preserved.

## Main results

* `Kleinian.Gluing.Pairing.Comparable`: the comparison.
* `Kleinian.Gluing.Pairing.Comparable.sub_le`: the inequality between null vectors.
* `Kleinian.Gluing.Pairing.comparable_of_isCompact`: cones of timelike vectors.
* `Kleinian.Gluing.Pairing.comparable_of_nullEdge`: cones with a null edge.
-/

open Set

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {E : Type*}

section Comparable

variable [AddCommGroup E] [Module ℝ E]

/-- The Gram determinant of two vectors, with the sign that makes it positive on future vectors. -/
def gram (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : E) : ℝ := B x y ^ 2 - B x x * B y y

/-- Two forms are comparable on a cone: both are positive there with nonnegative Gram
determinants, and their values and Gram determinants differ at most by the factor `L`. -/
structure Comparable (L : ℝ) (B B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K : Set E) : Prop where
  /-- The factor is at least one. -/
  one_le : 1 ≤ L
  /-- The first form is nonnegative. -/
  nonneg : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ B x y
  /-- The second form is nonnegative. -/
  nonneg' : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ B' x y
  /-- The Gram determinant of the first form is nonnegative. -/
  gram_nonneg : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ gram B x y
  /-- The Gram determinant of the second form is nonnegative. -/
  gram_nonneg' : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ gram B' x y
  /-- The second form is at most a multiple of the first. -/
  le : ∀ x ∈ K, ∀ y ∈ K, B' x y ≤ L * B x y
  /-- The first form is at most a multiple of the second. -/
  ge : ∀ x ∈ K, ∀ y ∈ K, B x y ≤ L * B' x y
  /-- The second Gram determinant is at most a multiple of the first. -/
  gram_le : ∀ x ∈ K, ∀ y ∈ K, gram B' x y ≤ L * gram B x y
  /-- The first Gram determinant is at most a multiple of the second. -/
  gram_ge : ∀ x ∈ K, ∀ y ∈ K, gram B x y ≤ L * gram B' x y

namespace Comparable

variable {L : ℝ} {B B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E}

/-- The comparison is symmetric. -/
theorem symm (h : Comparable L B B' K) : Comparable L B' B K where
  one_le := h.one_le
  nonneg := h.nonneg'
  nonneg' := h.nonneg
  gram_nonneg := h.gram_nonneg'
  gram_nonneg' := h.gram_nonneg
  le := h.ge
  ge := h.le
  gram_le := h.gram_ge
  gram_ge := h.gram_le

/-- The factor by which the normal part is scaled. -/
theorem sqrt_div_le (h : Comparable L B B' K) {x : E} (hx : x ∈ K) :
    √(B' x x / B x x) ≤ √L :=
  Real.sqrt_le_sqrt (div_le_of_le_mul₀ (h.nonneg x hx x hx) (by linarith [h.one_le])
    (h.le x hx x hx))

/-- **The inequality between null vectors.** With `c` the product of the normal parts of two null
vectors over `x` and `y`, the products of the null vectors and of their images differ at most by
a bounded factor. -/
theorem sub_le (h : Comparable L B B' K) {x y : E} (hx : x ∈ K) (hy : y ∈ K) {c : ℝ}
    (hc : c ≤ √(B x x * B y y)) :
    B' x y - √(B' x x / B x x) * √(B' y y / B y y) * c ≤ 3 * L ^ 2 * (B x y - c) := by
  have hL := h.one_le
  set b := B x y
  set b' := B' x y
  set r := √(B x x * B y y) with hr
  set r' := √(B' x x * B' y y) with hr'
  have hb : 0 ≤ b := h.nonneg x hx y hy
  have hb' : 0 ≤ b' := h.nonneg' x hx y hy
  have hpq : 0 ≤ B x x * B y y := mul_nonneg (h.nonneg x hx x hx) (h.nonneg y hy y hy)
  have hpq' : 0 ≤ B' x x * B' y y := mul_nonneg (h.nonneg' x hx x hx) (h.nonneg' y hy y hy)
  have hrb : r ≤ b := Real.sqrt_le_left hb |>.2 (sub_nonneg.1 (h.gram_nonneg x hx y hy))
  have hrb' : r' ≤ b' := Real.sqrt_le_left hb' |>.2 (sub_nonneg.1 (h.gram_nonneg' x hx y hy))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr0' : 0 ≤ r' := Real.sqrt_nonneg _
  set t := √(B' x x / B x x) * √(B' y y / B y y) with ht
  have ht0 : 0 ≤ t := by positivity
  have htL : t ≤ L := by
    refine (mul_le_mul (h.sqrt_div_le hx) (h.sqrt_div_le hy) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    exact Real.mul_self_sqrt (by linarith)
  have hzero : ∀ z ∈ K, B z z = 0 → B' z z = 0 := fun z hz hzz => by
    have := h.le z hz z hz
    rw [hzz, mul_zero] at this
    linarith [h.nonneg' z hz z hz]
  have htr : t * r = r' := by
    rw [ht, hr, hr', Real.sqrt_mul (h.nonneg x hx x hx), Real.sqrt_mul (h.nonneg' x hx x hx),
      mul_mul_mul_comm]
    have key : ∀ z ∈ K, √(B' z z / B z z) * √(B z z) = √(B' z z) := fun z hz => by
      rcases eq_or_ne (B z z) 0 with hzz | hzz
      · simp [hzz, hzero z hz hzz]
      · rw [← Real.sqrt_mul (div_nonneg (h.nonneg' z hz z hz) (h.nonneg z hz z hz)),
          div_mul_cancel₀ _ hzz]
    rw [key x hx, key y hy]
  have hgap : b' - r' ≤ 2 * L ^ 2 * (b - r) := by
    rcases eq_or_lt_of_le hb' with h0 | h0
    · have : 0 ≤ 2 * L ^ 2 * (b - r) := mul_nonneg (by positivity) (by linarith)
      linarith
    · refine le_of_mul_le_mul_right ?_ h0
      have e1 : (b' - r') * b' ≤ gram B' x y := by
        rw [gram, ← Real.sq_sqrt hpq', ← hr']
        nlinarith
      have e2 : gram B x y ≤ (b - r) * (2 * b) := by
        rw [gram, ← Real.sq_sqrt hpq, ← hr]
        nlinarith
      calc (b' - r') * b' ≤ L * gram B x y := e1.trans (h.gram_le x hx y hy)
        _ ≤ L * ((b - r) * (2 * b)) := by gcongr
        _ ≤ L * ((b - r) * (2 * (L * b'))) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.ge x hx y hy) zero_le_two)
              (sub_nonneg.2 hrb)) (zero_le_one.trans hL)
        _ = 2 * L ^ 2 * (b - r) * b' := by ring
  have hrest : r' - t * c ≤ L ^ 2 * (r - c) := by
    rw [← htr, ← mul_sub]
    exact mul_le_mul_of_nonneg_right (htL.trans (by nlinarith)) (sub_nonneg.2 hc)
  nlinarith [mul_le_mul_of_nonneg_left (show r - c ≤ b - c by linarith) (sq_nonneg L),
    mul_le_mul_of_nonneg_left (show b - r ≤ b - c by linarith) (sq_nonneg L)]

end Comparable

end Comparable

/-- Two expressions of the shape of a Gram determinant along a null edge, compared. -/
theorem nullEdge_gram_le {u r s c c' p p' τ τ' C a b M : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hc : (c' - c) ^ 2 ≤ a * τ) (hr : r ^ 2 ≤ C * p) (hp' : p' * τ' ≤ b * (p * τ))
    (h2 : 2 ≤ M) (hM : 2 * a * C + b ≤ M) :
    (u + r * s * c') ^ 2 + p' * s ^ 2 * τ' ≤ M * ((u + r * s * c) ^ 2 + p * s ^ 2 * τ) := by
  have h1 : (r * s * (c' - c)) ^ 2 ≤ a * C * (p * s ^ 2 * τ) := by
    calc (r * s * (c' - c)) ^ 2 = r ^ 2 * s ^ 2 * (c' - c) ^ 2 := by ring
      _ ≤ C * p * s ^ 2 * (a * τ) := by gcongr
      _ = a * C * (p * s ^ 2 * τ) := by ring
  have h3 : p' * s ^ 2 * τ' ≤ b * (p * s ^ 2 * τ) := by
    calc p' * s ^ 2 * τ' = s ^ 2 * (p' * τ') := by ring
      _ ≤ s ^ 2 * (b * (p * τ)) := mul_le_mul_of_nonneg_left hp' (sq_nonneg s)
      _ = b * (p * s ^ 2 * τ) := by ring
  have h4 : 0 ≤ p * s ^ 2 * τ := by positivity
  nlinarith [sq_nonneg (u + r * s * c - r * s * (c' - c)),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (u + r * s * c)),
    mul_le_mul_of_nonneg_right hM h4]

/-- Two expressions of the shape of a product along a null edge, compared. -/
theorem nullEdge_le {β γ r s q q' M : ℝ} (hM : 1 ≤ M) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hq : q' ≤ M * q) : β * s + γ * r + r * s * q' ≤ M * (β * s + γ * r + r * s * q) := by
  have h1 := mul_le_mul_of_nonneg_left hq (mul_nonneg hr hs)
  have h2 := mul_le_mul_of_nonneg_right hM (add_nonneg (mul_nonneg hβ hs) (mul_nonneg hγ hr))
  linear_combination h1 + h2

section Criteria

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (B B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

/-- A bilinear form on a finite-dimensional space is continuous. -/
theorem continuous_form : Continuous fun p : E × E => B p.1 p.2 :=
  ((LinearMap.toContinuousBilinearMap B).continuous.comp continuous_fst).clm_apply continuous_snd

/-- A positive continuous function dominates a multiple of any continuous one on a compact
set. -/
theorem exists_forall_le_mul {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {f g : X → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hpos : ∀ x ∈ S, 0 < g x) :
    ∃ C, 1 ≤ C ∧ ∀ x ∈ S, f x ≤ C * g x := by
  obtain ⟨M, hM⟩ := hS.bddAbove_image (hf.div hg fun x hx => (hpos x hx).ne')
  refine ⟨max 1 M, le_max_left _ _, fun x hx => ?_⟩
  rw [← div_le_iff₀ (hpos x hx)]
  exact (hM (mem_image_of_mem _ hx)).trans (le_max_right _ _)

/-- **Cones of timelike vectors.** On the cone over a compact subset of an affine hyperplane two
forms are comparable if both are positive and have positive Gram determinants with every
direction of the hyperplane. -/
theorem comparable_of_isCompact {S : Set E} (hS : IsCompact S) {W : Submodule ℝ E}
    (hW : ∀ a ∈ S, ∀ b ∈ S, b - a ∈ W) (hpos : ∀ a ∈ S, ∀ b ∈ S, 0 < B a b ∧ 0 < B' a b)
    (hgram : ∀ a ∈ S, ∀ d ∈ W, d ≠ 0 → 0 < gram B a d ∧ 0 < gram B' a d)
    (hsymm : ∀ x y, B x y = B y x) (hsymm' : ∀ x y, B' x y = B' y x) :
    ∃ L, Comparable L B B' {x | ∃ r : ℝ, 0 ≤ r ∧ ∃ a ∈ S, x = r • a} := by
  have hSS : IsCompact (S ×ˢ S) := hS.prod hS
  have hU : IsCompact (S ×ˢ ((W : Set E) ∩ Metric.sphere 0 1)) :=
    hS.prod ((isCompact_sphere 0 1).inter_left W.closed_of_finiteDimensional)
  have hcB := continuous_form B
  have hcB' := continuous_form B'
  have hcg : ∀ C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, Continuous fun p : E × E => gram C p.1 p.2 := fun C => by
    have hC := continuous_form C
    exact ((hC.pow 2).sub ((hC.comp (continuous_fst.prodMk continuous_fst)).mul
      (hC.comp (continuous_snd.prodMk continuous_snd))))
  have hne : ∀ p ∈ S ×ˢ ((W : Set E) ∩ Metric.sphere 0 1), 0 < gram B p.1 p.2 ∧
      0 < gram B' p.1 p.2 := fun p hp => hgram p.1 hp.1 p.2 hp.2.1 fun h => by
    have := hp.2.2
    simp [h] at this
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_le_mul hSS hcB'.continuousOn hcB.continuousOn
    fun p hp => (hpos p.1 hp.1 p.2 hp.2).1
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_le_mul hSS hcB.continuousOn hcB'.continuousOn
    fun p hp => (hpos p.1 hp.1 p.2 hp.2).2
  obtain ⟨C₃, hC₃, h₃⟩ := exists_forall_le_mul hU (hcg B').continuousOn (hcg B).continuousOn
    fun p hp => (hne p hp).1
  obtain ⟨C₄, hC₄, h₄⟩ := exists_forall_le_mul hU (hcg B).continuousOn (hcg B').continuousOn
    fun p hp => (hne p hp).2
  set L := max (max C₁ C₂) (max C₃ C₄)
  have hL₁ : C₁ ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hL₂ : C₂ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hL₃ : C₃ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL₄ : C₄ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hscale : ∀ (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ), (∀ x y, C x y = C y x) → ∀ (r s : ℝ) (a b : E),
      C (r • a) (s • b) = r * s * C a b ∧
      gram C (r • a) (s • b) = r ^ 2 * s ^ 2 * gram C a (b - a) := fun C hC r s a b => by
    simp only [gram, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hC b a]
    constructor <;> ring
  have hdir : ∀ (C D : E →ₗ[ℝ] E →ₗ[ℝ] ℝ), (∀ x y, C x y = C y x) → (∀ x y, D x y = D y x) →
      ∀ M, (∀ p ∈ S ×ˢ ((W : Set E) ∩ Metric.sphere 0 1), gram C p.1 p.2 ≤ M * gram D p.1 p.2) →
      ∀ a ∈ S, ∀ b ∈ S, gram C a (b - a) ≤ M * gram D a (b - a) := by
    intro C D hC hD M hM a ha b hb
    rcases eq_or_ne (b - a) 0 with h0 | h0
    · simp [gram, h0]
    · have hsc : ∀ F : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, gram F a (b - a) =
          ‖b - a‖ ^ 2 * gram F a (‖b - a‖⁻¹ • (b - a)) := fun F => by
        have := norm_ne_zero_iff.2 h0
        simp only [gram, map_smul, LinearMap.smul_apply, smul_eq_mul]
        field_simp
      rw [hsc C, hsc D, mul_left_comm M]
      exact mul_le_mul_of_nonneg_left (hM (a, _) ⟨ha, W.smul_mem _ (hW a ha b hb),
        by simp [norm_smul, norm_ne_zero_iff.2 h0]⟩) (sq_nonneg _)
  have hgn : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ gram B a (b - a) ∧ 0 ≤ gram B' a (b - a) := fun a ha b hb => by
    rcases eq_or_ne (b - a) 0 with h0 | h0
    · simp [gram, h0]
    · exact ⟨(hgram a ha _ (hW a ha b hb) h0).1.le, (hgram a ha _ (hW a ha b hb) h0).2.le⟩
  refine ⟨L, ⟨hC₁.trans hL₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    rintro x ⟨r, hr, a, ha, rfl⟩ y ⟨s, hs, b, hb, rfl⟩ <;>
    obtain ⟨e1, e2⟩ := hscale B hsymm r s a b <;>
    obtain ⟨e1', e2'⟩ := hscale B' hsymm' r s a b <;>
    simp only [e1, e2, e1', e2', mul_left_comm L]
  · exact mul_nonneg (mul_nonneg hr hs) (hpos a ha b hb).1.le
  · exact mul_nonneg (mul_nonneg hr hs) (hpos a ha b hb).2.le
  · exact mul_nonneg (by positivity) (hgn a ha b hb).1
  · exact mul_nonneg (by positivity) (hgn a ha b hb).2
  · exact mul_le_mul_of_nonneg_left ((h₁ (a, b) ⟨ha, hb⟩).trans
      (mul_le_mul_of_nonneg_right hL₁ (hpos a ha b hb).1.le)) (mul_nonneg hr hs)
  · exact mul_le_mul_of_nonneg_left ((h₂ (a, b) ⟨ha, hb⟩).trans
      (mul_le_mul_of_nonneg_right hL₂ (hpos a ha b hb).2.le)) (mul_nonneg hr hs)
  · exact mul_le_mul_of_nonneg_left ((hdir B' B hsymm' hsymm C₃ h₃ a ha b hb).trans
      (mul_le_mul_of_nonneg_right hL₃ (hgn a ha b hb).1)) (by positivity)
  · exact mul_le_mul_of_nonneg_left ((hdir B B' hsymm hsymm' C₄ h₄ a ha b hb).trans
      (mul_le_mul_of_nonneg_right hL₄ (hgn a ha b hb).2)) (by positivity)

/-- **Cones with a null edge.** On the cone spanned by a null vector `A` and a compact set `S` of
vectors whose products with `A` are one in both forms, the forms are comparable if both are
positive on `S` and negative definite on the differences of its vectors. -/
theorem comparable_of_nullEdge {A : E} {S : Set E} (hS : IsCompact S)
    (hA : B A A = 0 ∧ B' A A = 0) (hAS : ∀ a ∈ S, B A a = 1 ∧ B' A a = 1)
    (hpos : ∀ a ∈ S, ∀ b ∈ S, 0 < B a b ∧ 0 < B' a b) {ε : ℝ} (hε : 0 < ε)
    (hneg : ∀ a ∈ S, ∀ b ∈ S, B (b - a) (b - a) ≤ -(ε * ‖b - a‖ ^ 2) ∧
      B' (b - a) (b - a) ≤ -(ε * ‖b - a‖ ^ 2))
    (hsymm : ∀ x y, B x y = B y x) (hsymm' : ∀ x y, B' x y = B' y x) :
    ∃ L, Comparable L B B'
      {x | ∃ β r : ℝ, 0 ≤ β ∧ 0 ≤ r ∧ ∃ a ∈ S, x = β • A + r • a} := by
  have hSS : IsCompact (S ×ˢ S) := hS.prod hS
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_le_mul hSS (continuous_form B').continuousOn
    (continuous_form B).continuousOn fun p hp => (hpos p.1 hp.1 p.2 hp.2).1
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_le_mul hSS (continuous_form B).continuousOn
    (continuous_form B').continuousOn fun p hp => (hpos p.1 hp.1 p.2 hp.2).2
  obtain ⟨C₃, hC₃, h₃⟩ := exists_forall_le_mul hS (f := fun _ => (1 : ℝ)) continuousOn_const
    ((continuous_form B).comp (continuous_id.prodMk continuous_id)).continuousOn
    fun a ha => (hpos a ha a ha).1
  obtain ⟨C₄, hC₄, h₄⟩ := exists_forall_le_mul hS (f := fun _ => (1 : ℝ)) continuousOn_const
    ((continuous_form B').comp (continuous_id.prodMk continuous_id)).continuousOn
    fun a ha => (hpos a ha a ha).2
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  set N₁ := ‖LinearMap.toContinuousBilinearMap (B' - B)‖
  set N₂ := ‖LinearMap.toContinuousBilinearMap B‖ + ‖LinearMap.toContinuousBilinearMap B'‖
  have hbound : ∀ (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : E),
      |C x y| ≤ ‖LinearMap.toContinuousBilinearMap C‖ * ‖x‖ * ‖y‖ := fun C x y =>
    (LinearMap.toContinuousBilinearMap C).le_opNorm₂ x y
  set C₀ := max (max C₁ C₂) (max C₃ C₄)
  set L := 2 + C₀ * (2 * (N₁ * |R|) ^ 2 / ε + C₀ * N₂ / ε)
  have hC₁' : C₁ ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂' : C₂ ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₃' : C₃ ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₄' : C₄ ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hC₀ : 1 ≤ C₀ := hC₁.trans hC₁'
  have hN₁ : 0 ≤ N₁ := norm_nonneg (LinearMap.toContinuousBilinearMap (B' - B))
  have hN₂ : 0 ≤ N₂ := by positivity
  set M := max L C₀
  have hM2 : 2 ≤ M := by
    refine le_trans ?_ (le_max_left _ _)
    simp only [L, le_add_iff_nonneg_right]
    positivity
  have hMb : 2 * ((N₁ * |R|) ^ 2 / ε) * C₀ + C₀ * (N₂ / ε) ≤ M := by
    refine le_trans ?_ (le_max_left _ _)
    have h1 : C₀ * (N₂ / ε) ≤ C₀ * (C₀ * N₂ / ε) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hN₂ hC₀) hε.le) (zero_le_one.trans hC₀)
    simp only [L]
    linear_combination h1
  have hform : ∀ (F : E →ₗ[ℝ] E →ₗ[ℝ] ℝ), (∀ x y, F x y = F y x) → F A A = 0 →
      (∀ a ∈ S, F A a = 1) → ∀ (β r γ s : ℝ), ∀ a ∈ S, ∀ b ∈ S,
      F (β • A + r • a) (γ • A + s • b) = β * s + γ * r + r * s * F a b ∧
      gram F (β • A + r • a) (γ • A + s • b) = (γ * r - β * s + r * s * F a (b - a)) ^ 2 +
        (2 * β * r + r ^ 2 * F a a) * s ^ 2 * -F (b - a) (b - a) := by
    intro F hF hFA hFS β r γ s a ha b hb
    have ea : F a A = 1 := by rw [hF, hFS a ha]
    have eb : F b A = 1 := by rw [hF, hFS b hb]
    simp only [gram, map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul, hFA, hFS a ha, hFS b hb, ea, eb, hF b a]
    constructor <;> ring
  have hgram : ∀ (F F' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ), (∀ a ∈ S, ∀ b ∈ S, F' a b ≤ C₀ * F a b) →
      (∀ a ∈ S, 1 ≤ C₀ * F a a) → (∀ a ∈ S, ∀ b ∈ S, F (b - a) (b - a) ≤ -(ε * ‖b - a‖ ^ 2)) →
      (∀ a ∈ S, ∀ b ∈ S, F' (b - a) (b - a) ≤ 0) → (∀ a ∈ S, 0 ≤ F' a a) →
      (∀ d : E, -F' d d ≤ N₂ * ‖d‖ ^ 2) →
      (∀ x y : E, |F' x y - F x y| ≤ N₁ * ‖x‖ * ‖y‖) →
      ∀ (u β r s : ℝ), 0 ≤ β → 0 ≤ r → ∀ a ∈ S, ∀ b ∈ S,
      (u + r * s * F' a (b - a)) ^ 2 + (2 * β * r + r ^ 2 * F' a a) * s ^ 2 * -F' (b - a) (b - a) ≤
        M * ((u + r * s * F a (b - a)) ^ 2 +
          (2 * β * r + r ^ 2 * F a a) * s ^ 2 * -F (b - a) (b - a)) := by
    intro F F' hle hone hF hF' hF'a hN hdiff u β r s hβ hr a ha b hb
    set d := b - a
    set p := 2 * β * r + r ^ 2 * F a a
    set p' := 2 * β * r + r ^ 2 * F' a a
    have h1 := hone a ha
    have hβr : 0 ≤ β * r := mul_nonneg hβ hr
    have hFaa : 0 ≤ F a a := by nlinarith
    have hp : 0 ≤ p := by positivity
    have hrp : r ^ 2 ≤ C₀ * p := by nlinarith
    have hpp : p' ≤ C₀ * p := by
      nlinarith [mul_le_mul_of_nonneg_left (hle a ha a ha) (sq_nonneg r)]
    have hd : 0 ≤ -F d d := by nlinarith [hF a ha b hb, sq_nonneg ‖d‖]
    have hdd : ‖d‖ ^ 2 ≤ -F d d / ε := by rw [le_div_iff₀ hε]; linarith [hF a ha b hb]
    have h2 : (F' a d - F a d) ^ 2 ≤ (N₁ * |R|) ^ 2 * (-F d d / ε) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hdd (sq_nonneg _))
      rw [← sq_abs, ← mul_pow]
      gcongr
      exact (hdiff a d).trans (by gcongr; exact (hR a ha).trans (le_abs_self R))
    have h3 : p' * -F' d d ≤ C₀ * p * (N₂ * (-F d d / ε)) :=
      mul_le_mul hpp ((hN d).trans (mul_le_mul_of_nonneg_left hdd hN₂))
        (by linarith [hF' a ha b hb]) (by positivity)
    exact nullEdge_gram_le hd (zero_le_one.trans hC₀) hp
      (by rw [div_mul_eq_mul_div, ← mul_div_assoc] at *; linarith) hrp
      (b := C₀ * (N₂ / ε)) (by linear_combination h3) hM2 hMb
  have hneg' : ∀ a ∈ S, ∀ b ∈ S, B (b - a) (b - a) ≤ 0 ∧ B' (b - a) (b - a) ≤ 0 :=
    fun a ha b hb => by
      constructor <;> nlinarith [(hneg a ha b hb).1, (hneg a ha b hb).2, sq_nonneg ‖b - a‖]
  have hN : ∀ d : E, -B d d ≤ N₂ * ‖d‖ ^ 2 ∧ -B' d d ≤ N₂ * ‖d‖ ^ 2 := fun d => by
    constructor <;>
      nlinarith [neg_le_of_abs_le (hbound B d d), neg_le_of_abs_le (hbound B' d d),
        norm_nonneg (LinearMap.toContinuousBilinearMap B),
        norm_nonneg (LinearMap.toContinuousBilinearMap B'), sq_nonneg ‖d‖]
  have hdiff : ∀ x y : E, |B' x y - B x y| ≤ N₁ * ‖x‖ * ‖y‖ := fun x y => by
    simpa using hbound (B' - B) x y
  refine ⟨M, ⟨hC₀.trans (le_max_right _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    rintro x ⟨β, r, hβ, hr, a, ha, rfl⟩ y ⟨γ, s, hγ, hs, b, hb, rfl⟩ <;>
    obtain ⟨e1, e2⟩ := hform B hsymm hA.1 (fun a ha => (hAS a ha).1) β r γ s a ha b hb <;>
    obtain ⟨e1', e2'⟩ := hform B' hsymm' hA.2 (fun a ha => (hAS a ha).2) β r γ s a ha b hb <;>
    simp only [e1, e2, e1', e2']
  · have := mul_nonneg (mul_nonneg hr hs) (hpos a ha b hb).1.le
    positivity
  · have := mul_nonneg (mul_nonneg hr hs) (hpos a ha b hb).2.le
    positivity
  · have h1 := (hpos a ha a ha).1
    have h2 := neg_nonneg.2 (hneg' a ha b hb).1
    positivity
  · have h1 := (hpos a ha a ha).2
    have h2 := neg_nonneg.2 (hneg' a ha b hb).2
    positivity
  · have h := (h₁ (a, b) ⟨ha, hb⟩).trans
      (mul_le_mul_of_nonneg_right (hC₁'.trans (le_max_right L C₀)) (hpos a ha b hb).1.le)
    exact nullEdge_le (hC₀.trans (le_max_right _ _)) hβ hγ hr hs h
  · have h := (h₂ (a, b) ⟨ha, hb⟩).trans
      (mul_le_mul_of_nonneg_right (hC₂'.trans (le_max_right L C₀)) (hpos a ha b hb).2.le)
    exact nullEdge_le (hC₀.trans (le_max_right _ _)) hβ hγ hr hs h
  · exact hgram B B'
      (fun a ha b hb => (h₁ (a, b) ⟨ha, hb⟩).trans
        (mul_le_mul_of_nonneg_right hC₁' (hpos a ha b hb).1.le))
      (fun a ha => (h₃ a ha).trans (mul_le_mul_of_nonneg_right hC₃' (hpos a ha a ha).1.le))
      (fun a ha b hb => (hneg a ha b hb).1) (fun a ha b hb => (hneg' a ha b hb).2)
      (fun a ha => (hpos a ha a ha).2.le) (fun d => (hN d).2) hdiff _ β r s hβ hr a ha b hb
  · exact hgram B' B
      (fun a ha b hb => (h₂ (a, b) ⟨ha, hb⟩).trans
        (mul_le_mul_of_nonneg_right hC₂' (hpos a ha b hb).2.le))
      (fun a ha => (h₄ a ha).trans (mul_le_mul_of_nonneg_right hC₄' (hpos a ha a ha).2.le))
      (fun a ha b hb => (hneg a ha b hb).2) (fun a ha b hb => (hneg' a ha b hb).1)
      (fun a ha => (hpos a ha a ha).1.le) (fun d => (hN d).1)
      (fun x y => (abs_sub_comm _ _).le.trans (hdiff x y)) _ β r s hβ hr a ha b hb

end Criteria

end Kleinian.Gluing.Pairing
