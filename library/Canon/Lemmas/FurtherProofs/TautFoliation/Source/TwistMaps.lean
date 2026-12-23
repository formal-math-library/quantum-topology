/-
Two conjugate homeomorphisms of the line, one above the other.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Twist
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Two conjugate homeomorphisms

Let `g` be a homeomorphism of the line that moves points near its fixed point zero.  Near zero there
are two homeomorphisms, conjugate by `g`, one of which is nowhere above the other.

## Main definitions

* `FurtherProofs.TautFoliation.IsTwist g κ f k σ J`: the homeomorphisms are `f` and `k`.

## Main results

* `FurtherProofs.TautFoliation.exists_isTwist`: their existence.
-/

open Set Filter
open scoped Topology NNReal

namespace FurtherProofs.TautFoliation

/-- The homeomorphisms `f` and `k` of the line are conjugate by `g` and are the identity off the
small set `J`.  Their difference has the sign `σ`.  A set invariant under `g` that contains the
points at which they differ contains `J`. -/
structure IsTwist (g : ℝ ≃o ℝ) (κ : ℝ) (f k : ℝ ≃o ℝ) (σ : ℝ) (J : Set ℝ) : Prop where
  /-- The maps are conjugate. -/
  apply_apply : ∀ x, k (g x) = g (f x)
  /-- The maps and their inverses are Lipschitz. -/
  exists_lipschitzWith : ∃ L : ℝ≥0, LipschitzWith L f ∧ LipschitzWith L f.symm ∧
    LipschitzWith L k ∧ LipschitzWith L k.symm
  /-- The set is open. -/
  isOpen : IsOpen J
  /-- The set is small. -/
  subset : J ⊆ Ioo (-κ) κ
  /-- Off the set the maps are the identity. -/
  apply_eq : ∀ x ∉ J, f x = x ∧ k x = x
  /-- The sign is one or minus one. -/
  sign : σ = 1 ∨ σ = -1
  /-- The difference has this sign. -/
  nonneg : ∀ x, 0 ≤ σ * (k x - f x)
  /-- The images of the points at which the maps differ under the powers of `g` fill the set. -/
  subset_of : ∀ A : Set ℝ, (∀ x, 0 < σ * (k x - f x) → x ∈ A) →
    (∀ x ∈ J, g x ∈ J → (g x ∈ A ↔ x ∈ A)) → J ⊆ A

/-- Let a homeomorphism with the fixed point zero move points near zero.  Then there are two
conjugate maps near such points, one of them above the other. -/
theorem exists_isTwist {g : ℝ ≃o ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hg' : LipschitzWith L g.symm) (h0 : g 0 = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ l, |l| < δ → g l ≠ l → ∃ f k σ J, IsTwist g κ f k σ J ∧ l ∈ J := by
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  set δ := κ / (2 * (L + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδκ : 2 * δ * (L + 1) = κ := by
    rw [hδ]
    field_simp
  refine ⟨δ, hδ0, fun l hl hgl => ?_⟩
  -- the fixed point next to the moved point
  have hT : IsCompact {x ∈ uIcc 0 l | g x = x} := isCompact_uIcc.inter_right
    (isClosed_eq g.continuous continuous_id)
  obtain ⟨c, ⟨hc0, hc⟩, hmin⟩ := hT.exists_isMinOn ⟨0, left_mem_uIcc, h0⟩
    (continuous_id.dist continuous_const : Continuous fun x : ℝ => dist x l).continuousOn
  have hcl : c ≠ l := fun h => hgl (h ▸ hc)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_ne_fun g.continuous continuous_id : IsOpen {x | g x ≠ x}) l hgl
  -- a point beyond it
  obtain ⟨s, hs, hsl⟩ : ∃ s > 0, s * |l - c| < min ε δ := by
    have h1 : 0 < |l - c| := abs_pos.2 (sub_ne_zero.2 hcl.symm)
    have h2 : 0 < min ε δ := lt_min hε hδ0
    refine ⟨min ε δ / (2 * |l - c|), by positivity, ?_⟩
    have : min ε δ / (2 * |l - c|) * |l - c| = min ε δ / 2 := by field_simp
    rw [this]
    exact half_lt_self h2
  set m := l + s * (l - c) with hm
  have hml : |m - l| < min ε δ := by rwa [hm, add_sub_cancel_left, abs_mul, abs_of_pos hs]
  have hlI : l ∈ uIoo c m := by
    rcases lt_or_gt_of_ne hcl with h | h
    · have : 0 < s * (l - c) := mul_pos hs (sub_pos.2 h)
      rw [uIoo_of_le (by linarith)]
      exact ⟨h, by linarith⟩
    · have : s * (l - c) < 0 := mul_neg_of_pos_of_neg hs (sub_neg.2 h)
      rw [uIoo_of_ge (by linarith)]
      exact ⟨by linarith, h⟩
  have hcm : c ≠ m := fun h => by
    rw [← h, uIoo_self] at hlI
    exact hlI
  have hfix : ∀ x ∈ uIcc c m, g x = x → x = c := fun x hx hgx => by
    rcases uIcc_subset_uIcc_union_uIcc (b := l) hx with hx | hx
    · have h1 : dist c l ≤ dist x l := hmin ⟨uIcc_subset_uIcc_right hc0 hx, hgx⟩
      rw [Real.dist_eq, Real.dist_eq] at h1
      rcases mem_uIcc.1 hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h1
        linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
        linarith
    · exact (hball (Metric.mem_ball.2 ((abs_sub_left_of_mem_uIcc hx).trans_lt
        (hml.trans_le (min_le_left _ _)))) hgx).elim
  obtain ⟨f, L', hf, hf', hout, σ, hσ, a, b, hab, hlt, hA⟩ := exists_twist hg hg' hc hcm hfix
  have hI : ∀ x ∈ uIoo c m, |x| < 2 * δ := fun x hx => by
    have h1 := abs_sub_left_of_mem_uIcc hc0
    rw [sub_zero, sub_zero] at h1
    obtain ⟨h2, h3⟩ := abs_lt.1 (h1.trans_lt hl)
    obtain ⟨h4, h5⟩ := abs_lt.1 (hml.trans_le (min_le_right ε δ))
    obtain ⟨h6, h7⟩ := abs_lt.1 hl
    rw [abs_lt]
    rcases mem_uIcc.1 (uIoo_subset_uIcc_self hx) with ⟨h8, h9⟩ | ⟨h8, h9⟩ <;>
      constructor <;> linarith
  have hne : (Ioo a b).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hA
    exact hA ∅ subset_rfl (fun _ _ _ => Iff.rfl) hlI
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hne
    exact absurd (hlt x hx) (by simp)
  -- the sign alone
  obtain ⟨τ, hτ, t, ht, hστ⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∃ t > 0, σ = t * τ := by
    rcases lt_or_gt_of_ne hσ0 with h | h
    · exact ⟨-1, .inr rfl, -σ, neg_pos.2 h, by ring⟩
    · exact ⟨1, .inl rfl, σ, h, by ring⟩
  have hg2 : ∀ x ∈ uIoo c m, |g x| < κ := fun x hx => by
    have h1 := hg.dist_le_mul x 0
    rw [h0, dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    nlinarith [hI x hx, abs_nonneg x]
  have hk : ∀ x, ((g.symm.trans f).trans g) x = g (f (g.symm x)) := fun _ => rfl
  have hsgn : ∀ x, σ * (g (f (g.symm x)) - f x) = t * (τ * (g (f (g.symm x)) - f x)) := fun x => by
    rw [hστ, mul_assoc]
  refine ⟨f, (g.symm.trans f).trans g, τ, uIoo c m ∪ g '' uIoo c m, ⟨fun x => ?_,
    ⟨max L' (L * (L' * L)), hf.weaken (le_max_left _ _), hf'.weaken (le_max_left _ _),
      (hg.comp (hf.comp hg')).weaken (le_max_right _ _),
      (hg.comp (hf'.comp hg')).weaken (le_max_right _ _)⟩,
    isOpen_Ioo.union (g.toHomeomorph.isOpenMap _ isOpen_Ioo), ?_,
    fun x hx => ⟨hout x fun h => hx (.inl h), ?_⟩, hτ, fun x => ?_, fun A h1 h2 => ?_⟩, .inl hlI⟩
  · rw [hk, g.symm_apply_apply]
  · rintro x (hx | ⟨x, hx, rfl⟩)
    · exact abs_lt.1 ((hI x hx).trans_le (by nlinarith))
    · exact abs_lt.1 (hg2 x hx)
  · rw [hk, hout _ fun h => hx (.inr ⟨_, h, g.apply_symm_apply x⟩), g.apply_symm_apply]
  · have h1 := hσ (g.symm x)
    rw [g.apply_symm_apply, hsgn] at h1
    exact nonneg_of_mul_nonneg_right h1 ht
  · have h3 : uIoo c m ⊆ A := hA A (fun x hx => h1 x ((mul_pos_iff_of_pos_left ht).1
      ((hlt x hx).trans_eq (hsgn x)))) fun x hx hgx => h2 x (.inl hx) (.inl hgx)
    rintro x (hx | ⟨x, hx, rfl⟩)
    · exact h3 hx
    · exact (h2 x (.inl hx) (.inr ⟨x, hx, rfl⟩)).2 (h3 hx)

end FurtherProofs.TautFoliation
