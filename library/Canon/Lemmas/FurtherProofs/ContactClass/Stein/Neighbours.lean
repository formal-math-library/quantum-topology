/-
Terms of a combination of peak functions with a common neighbour.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Combination

/-!
# Neighbours of a peak function

Every term of a combination of peak functions has common neighbours with few others.

## Main definition

* `FurtherProofs.ContactClass.Stein.IsNear A R t q p`: the centre `p` is near to the centre `q`.

## Main result

* `FurtherProofs.ContactClass.Stein.exists_card_isNear_le`: few terms share a neighbour.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- If all points of a net with a property are near to one of them, there are few of them. -/
theorem IsNet.card_le_of_exists {R s : ℝ} {N : Finset (ℂ × ℂ)} (hN : IsNet R N) (hs : 1 ≤ s)
    {P : N → Prop} [DecidablePred P]
    (h : ∀ a, P a → ∃ b : ℂ × ℂ, ∀ a', P a' → ‖b - a'‖ ≤ s / R) :
    ((Finset.univ.filter P).card : ℝ) ≤ (8 * s) ^ 4 := by
  by_cases h₀ : ∃ a, P a
  · obtain ⟨a, ha⟩ := h₀
    obtain ⟨b, hb⟩ := h a ha
    refine le_trans ?_ (hN.card_le b s hs)
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn Subtype.val (fun a' ha' => ?_)
      Subtype.val_injective.injOn)
    exact Finset.mem_filter.2 ⟨a'.2, hb a' (Finset.mem_filter.1 ha').2⟩
  · rw [Finset.filter_false_of_mem fun a _ ha => h₀ ⟨a, ha⟩, Finset.card_empty, Nat.cast_zero]
    positivity

/-- The number of pairs with a property. -/
theorem card_filter_prod_le {n : ℕ} {ι : Type*} [Fintype ι] {P : Fin n × ι → Prop}
    [DecidablePred P] {K : ℝ}
    (h : ∀ j, ((Finset.univ.filter fun a => P (j, a)).card : ℝ) ≤ K) :
    ((Finset.univ.filter P).card : ℝ) ≤ n * K := by
  have h₁ : (Finset.univ.filter P).card = ∑ j, (Finset.univ.filter fun a => P (j, a)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [h₁, Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ K fun j _ => h j).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}

/-- The centre `p` is within `t / R` of a point of the ball of radius `1 / R` about the centre `q`,
in the chart of `p`. -/
def IsNear (A : PotentialAtlas ρ c) (R t : ℝ) {N : Finset (ℂ × ℂ)} (q p : Fin A.card × N) : Prop :=
  ∃ b ∈ closedBall (q.2 : ℂ × ℂ) (1 / R), (A.chart q.1).symm b ∈ (A.chart p.1).source ∧
    ‖A.chart p.1 ((A.chart q.1).symm b) - p.2‖ ≤ t / R

variable {A : PotentialAtlas ρ c} {R t : ℝ} {N : Finset (ℂ × ℂ)}

theorem norm_le_two_of_mem (hN : IsNet R N) (hR : 1 ≤ R) {a : N} {b : ℂ × ℂ}
    (hb : b ∈ closedBall (a : ℂ × ℂ) (1 / R)) : ‖b‖ ≤ 2 := by
  have h₁ := hN.norm_le a a.2
  have h₂ := norm_le_norm_add_norm_sub' b (a : ℂ × ℂ)
  have h₃ : 1 / R ≤ 1 := (div_le_one (zero_lt_one.trans_le hR)).2 hR
  linarith [mem_closedBall_iff_norm.1 hb]

theorem norm_le_three (hN : IsNet R N) (hR : 0 < R) (ht : t ≤ R) {a : N} {b : ℂ × ℂ}
    (hb : ‖b - a‖ ≤ t / R) : ‖b‖ ≤ 3 := by
  have h₁ := hN.norm_le a a.2
  have h₂ := norm_le_norm_add_norm_sub' b (a : ℂ × ℂ)
  have h₃ : t / R ≤ 1 := (div_le_one hR).2 ht
  linarith

open Classical in
/-- A centre is near to few others. -/
theorem card_isNear_le (hN : IsNet R N) (ht : 1 ≤ t) (hR : 2 * A.bound * t ≤ R)
    (q : Fin A.card × N) : ((Finset.univ.filter (IsNear A R t q)).card : ℝ) ≤
      A.card * (8 * ((1 + 2 * A.bound) * t)) ^ 4 := by
  have hB := A.one_le_bound
  have hR₁ : 2 * A.bound ≤ R := by nlinarith
  have hR₂ : t ≤ R := by nlinarith
  have hR₀ : 0 < R := (mul_pos zero_lt_two (zero_lt_one.trans_le hB)).trans_le hR₁
  refine card_filter_prod_le fun j => hN.card_le_of_exists (by nlinarith) fun a ⟨b, hb, hbj, h⟩ =>
    ⟨A.chart j ((A.chart q.1).symm b), fun a' ⟨b', hb', hbj', h'⟩ => ?_⟩
  have hb₂ := norm_le_two_of_mem hN (by linarith) hb
  have hb₃ := A.subset_target q.1 (mem_closedBall_zero_iff.2 (hb₂.trans (by norm_num)))
  have hbb : ‖b' - b‖ ≤ 2 / R := by
    rw [← dist_eq_norm]
    refine (dist_triangle_right b' b (q.2 : ℂ × ℂ)).trans ((add_le_add hb' hb).trans_eq ?_)
    ring
  have h₁ := (A.transition q.1 j _ ((A.chart q.1).map_target hb₃) hbj
    (by rw [(A.chart q.1).right_inv hb₃]; exact hb₂.trans (by norm_num))
        (norm_le_three hN hR₀ hR₂ h) b' (by
      rw [(A.chart q.1).right_inv hb₃, mem_closedBall_iff_norm]
      refine hbb.trans ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hR₀ (by linarith)]
      linarith)).2.1
  rw [(A.chart q.1).right_inv hb₃] at h₁
  have h₂ := dist_triangle_left (A.chart j ((A.chart q.1).symm b)) (a' : ℂ × ℂ)
    (A.chart j ((A.chart q.1).symm b'))
  simp only [dist_eq_norm] at h₂
  have h₃ : A.bound * ‖b' - b‖ ≤ A.bound * (2 / R) := mul_le_mul_of_nonneg_left hbb
      (zero_le_one.trans hB)
  refine (h₂.trans (add_le_add (h₁.trans h₃) h')).trans ?_
  rw [mul_div_assoc', ← add_div]
  gcongr
  nlinarith

open Classical in
/-- Few centres are near to a given one. -/
theorem card_isNear_le' (hN : IsNet R N) (ht : 1 ≤ t) (hR : 2 * A.bound * t ≤ R)
    (p : Fin A.card × N) : ((Finset.univ.filter fun q => IsNear A R t q p).card : ℝ) ≤
      A.card * (8 * ((1 + 2 * A.bound) * t)) ^ 4 := by
  have hB := A.one_le_bound
  have hR₁ : 2 * A.bound ≤ R := by nlinarith
  have hR₂ : t ≤ R := by nlinarith
  have hR₀ : 0 < R := (mul_pos zero_lt_two (zero_lt_one.trans_le hB)).trans_le hR₁
  refine card_filter_prod_le fun i => hN.card_le_of_exists (by nlinarith) fun a ⟨b, hb, hbj, h⟩ =>
    ⟨b, fun a' ⟨b', hb', hbj', h'⟩ => ?_⟩
  have hb₂ := norm_le_two_of_mem hN (by linarith) hb
  have hb₃ := A.subset_target i (mem_closedBall_zero_iff.2 (hb₂.trans (by norm_num)))
  have hb₂' := norm_le_two_of_mem hN (by linarith) hb'
  have hb₃' := A.subset_target i (mem_closedBall_zero_iff.2 (hb₂'.trans (by norm_num)))
  have hcc : ‖A.chart p.1 ((A.chart i).symm b') - A.chart p.1 ((A.chart i).symm b)‖ ≤
      2 * t / R := by
    have h₁ := dist_triangle_right (A.chart p.1 ((A.chart i).symm b'))
      (A.chart p.1 ((A.chart i).symm b)) (p.2 : ℂ × ℂ)
    simp only [dist_eq_norm] at h₁
    refine (h₁.trans (add_le_add h' h)).trans_eq ?_
    ring
  have h₁ := (A.transition p.1 i _ hbj ((A.chart i).map_target hb₃) (norm_le_three hN hR₀ hR₂ h)
    (by rw [(A.chart i).right_inv hb₃]; exact hb₂.trans (by norm_num)) _
        (mem_closedBall_iff_norm.2 (hcc.trans (by
      rw [inv_eq_one_div, div_le_div_iff₀ hR₀ (zero_lt_one.trans_le hB)]
      linarith)))).2.1
  rw [(A.chart p.1).left_inv hbj', (A.chart i).right_inv hb₃, (A.chart i).right_inv hb₃'] at h₁
  have h₂ := dist_triangle_left b (a' : ℂ × ℂ) b'
  simp only [dist_eq_norm] at h₂
  have h₃ := mul_le_mul_of_nonneg_left hcc (zero_le_one.trans hB : 0 ≤ A.bound)
  refine (h₂.trans (add_le_add (h₁.trans h₃) (mem_closedBall_iff_norm.1 hb'))).trans ?_
  rw [mul_div_assoc', ← add_div]
  gcongr
  nlinarith

open Classical in
/-- **Few terms share a neighbour.** -/
theorem exists_card_isNear_le (A : PotentialAtlas ρ c) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {R t : ℝ} {N : Finset (ℂ × ℂ)}, IsNet R N → 1 ≤ t → C * t ≤ R → ∀ q : Fin A.card × N,
      ((Finset.univ.filter fun r => ∃ p, IsNear A R t q p ∧ IsNear A R t r p).card : ℝ) ≤
        C * t ^ 8 := by
  have hB := A.one_le_bound
  refine ⟨A.card ^ 2 * (8 * (1 + 2 * A.bound)) ^ 8 + 2 * A.bound, ?_, ?_⟩
  · have : 0 ≤ A.card ^ 2 * (8 * (1 + 2 * A.bound)) ^ 8 := by positivity
    linarith
  intro R t N hN ht hR q
  have hR₁ : 2 * A.bound * t ≤ R := by
    have : 0 ≤ A.card ^ 2 * (8 * (1 + 2 * A.bound)) ^ 8 * t := by positivity
    linarith
  set K : ℝ := A.card * (8 * ((1 + 2 * A.bound) * t)) ^ 4 with hK
  have h₁ : (Finset.univ.filter fun r => ∃ p, IsNear A R t q p ∧ IsNear A R t r p) =
      (Finset.univ.filter (IsNear A R t q)).biUnion fun p =>
        Finset.univ.filter fun r => IsNear A R t r p := by
    ext r
    simp
  calc ((Finset.univ.filter fun r => ∃ p, IsNear A R t q p ∧ IsNear A R t r p).card : ℝ)
      ≤ ∑ p ∈ Finset.univ.filter (IsNear A R t q),
          ((Finset.univ.filter fun r => IsNear A R t r p).card : ℝ) := by
        rw [h₁, ← Nat.cast_sum]
        exact Nat.cast_le.2 Finset.card_biUnion_le
    _ ≤ (Finset.univ.filter (IsNear A R t q)).card * K := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun p _ => card_isNear_le' hN ht hR₁ p
    _ ≤ K * K := mul_le_mul_of_nonneg_right (card_isNear_le hN ht hR₁ q) (by positivity)
    _ = A.card ^ 2 * (8 * (1 + 2 * A.bound)) ^ 8 * t ^ 8 := by rw [hK]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (mul_nonneg zero_le_two (zero_le_one.trans hB))

end FurtherProofs.ContactClass.Stein
