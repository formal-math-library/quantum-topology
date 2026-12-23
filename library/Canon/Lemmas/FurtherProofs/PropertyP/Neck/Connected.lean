/-
Necks of genus two are connected.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Layer
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Necks of genus two are connected

The sheets of a neck are connected.  On the lower one every element of the group is a translation,
so the neck is connected.

## Main results

* `FurtherProofs.PropertyP.isPreconnected_sheet`
* `FurtherProofs.PropertyP.IsFramedNeck.preconnectedSpace`
-/

open scoped ContDiff Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The numbers far from the whole numbers are those in the middle of an interval. -/
theorem forall_lt_abs_sub_iff {r : ℝ} :
    (∀ m : ℤ, 1 / 8 < |r - m|) ↔ ∃ n : ℤ, r ∈ Ioo (n + 1 / 8 : ℝ) (n + 7 / 8) := by
  refine ⟨fun h => ⟨⌊r⌋, ?_⟩, ?_⟩
  · have h1 := h ⌊r⌋
    have h2 := h (⌊r⌋ + 1)
    have h3 := Int.floor_le r
    have h4 := Int.lt_floor_add_one r
    rw [abs_of_nonneg (by linarith)] at h1
    push_cast at h2
    rw [abs_of_neg (by linarith)] at h2
    constructor <;> linarith
  · rintro ⟨n, h1, h2⟩ m
    rcases le_or_gt m n with h | h
    · have h3 : (m : ℝ) ≤ n := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
    · have h3 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith

/-- **The sheets are connected.** -/
theorem isPreconnected_sheet : IsPreconnected sheet := by
  let S : (ℝ × ℂ →ₗ[ℝ] ℝ) → ℤ → Set (ℝ × ℂ) := fun f n =>
    {x | f x ∈ Ioo (n + 1 / 8 : ℝ) (n + 7 / 8)}
  have h1 : ∀ f n, IsPreconnected (S f n) := fun f n =>
    ((convex_Ioo _ _).linear_preimage f).isPreconnected
  let re : ℝ × ℂ →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.snd ℝ ℝ ℂ
  let im : ℝ × ℂ →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.snd ℝ ℝ ℂ
  have h2 : ∀ n, S re n ⊆ sheet := fun n x hx m k => Or.inl (forall_lt_abs_sub_iff.2 ⟨n, hx⟩ m)
  have h3 : ∀ n, S im n ⊆ sheet := fun n x hx m k => Or.inr (forall_lt_abs_sub_iff.2 ⟨n, hx⟩ k)
  have h4 : ∀ m n, ((0, ⟨m + 1 / 2, n + 1 / 2⟩) : ℝ × ℂ) ∈ S re m ∩ S im n := fun m n => by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [re, im] <;> norm_num
  refine isPreconnected_of_forall (0, ⟨(0 : ℤ) + 1 / 2, (0 : ℤ) + 1 / 2⟩) fun y hy => ?_
  by_cases h5 : ∀ m : ℤ, 1 / 8 < |y.2.re - m|
  · obtain ⟨n, hn⟩ := forall_lt_abs_sub_iff.1 h5
    exact ⟨S re n ∪ S im 0, union_subset (h2 n) (h3 0), Or.inr (h4 0 0).2, Or.inl hn,
      (h1 re n).union _ (h4 n 0).1 (h4 n 0).2 (h1 im 0)⟩
  · simp only [not_forall, not_lt] at h5
    obtain ⟨m, hm⟩ := h5
    obtain ⟨n, hn⟩ := forall_lt_abs_sub_iff.1 fun k => (hy m k).resolve_left hm.not_gt
    exact ⟨S re 0 ∪ S im n, union_subset (h2 0) (h3 n), Or.inl (h4 0 0).1, Or.inr hn,
      (h1 re 0).union _ (h4 0 n).1 (h4 0 n).2 (h1 im n)⟩

/-- Two elements which anticommute in the twist generate the group. -/
theorem eq_of_pairTwist_anticommute {g h : Fin 2 → ℤˣ}
    (hgh : pairTwist g * pairTwist h = -(pairTwist h * pairTwist g)) (k : Fin 2 → ℤˣ) :
    k = 1 ∨ k = g ∨ k = h ∨ k = g * h := by
  have h0 : ∀ x : ℍ[ℝ], x = -x → x = 0 := fun x hx => by
    have h : (2 : ℝ) • x = 0 := by rw [two_smul, ← sub_neg_eq_add, ← hx, sub_self]
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have h1 : pairTwist 1 = 1 := by simp [pairTwist]
  have h2 : ∀ g, pairTwist g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [norm_pairTwist])
  have h3 : g ≠ 1 := by
    rintro rfl
    rw [h1, one_mul, mul_one] at hgh
    exact h2 h (h0 _ hgh)
  have h4 : h ≠ 1 := by
    rintro rfl
    rw [h1, one_mul, mul_one] at hgh
    exact h2 g (h0 _ hgh)
  have h5 : g ≠ h := by
    rintro rfl
    exact mul_ne_zero (h2 g) (h2 g) (h0 _ hgh)
  have h6 : ∀ g h k : Fin 2 → ℤˣ, g ≠ 1 → h ≠ 1 → g ≠ h → k = 1 ∨ k = g ∨ k = h ∨ k = g * h := by
    decide
  exact h6 g h k h3 h4 h5

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x}

/-- **A neck of genus two is connected.** -/
theorem IsFramedNeck.preconnectedSpace (h : IsFramedNeck I e pairTwist d d' up low) :
    PreconnectedSpace N := by
  have hlow : ∀ g : Fin 2 → ℤˣ, ∀ x ∈ sheet, ∃ y ∈ sheet, low y = g • low x := fun g x hx => by
    have h1 : ∀ x ∈ sheet, ∃ y ∈ sheet, low y = d' 0 • low x := fun x hx =>
      ⟨_, add_time_mem_sheet.2 hx, h.isSheet_low.add_time x hx⟩
    have h2 : ∀ x ∈ sheet, ∃ y ∈ sheet, low y = d' 2 • low x := fun x hx =>
      ⟨_, add_I_mem_sheet.2 hx, h.isSheet_low.add_I x hx⟩
    rcases eq_of_pairTwist_anticommute h.anticommute g with rfl | rfl | rfl | rfl
    · exact ⟨x, hx, (one_smul _ _).symm⟩
    · exact h1 x hx
    · exact h2 x hx
    · obtain ⟨y, hy, hy'⟩ := h2 x hx
      obtain ⟨z, hz, hz'⟩ := h1 y hy
      exact ⟨z, hz, by rw [hz', hy', smul_smul]⟩
  have hup : IsPreconnected (up '' sheet) :=
    isPreconnected_sheet.image _ h.isSheet_up.contMDiffOn.continuousOn
  have hlow' : IsPreconnected (low '' sheet) :=
    isPreconnected_sheet.image _ h.isSheet_low.contMDiffOn.continuousOn
  have hz : (1 / 5 : ℂ) ∈ gluingRing := by
    constructor <;> norm_num [Complex.normSq_apply]
  have hz0 : ∀ z ∈ gluingRing, ((0, z) : ℝ × ℂ) ∈ sheet := fun z hz =>
    gluingRing_subset_holedPlane hz
  have hz' := hz0 _ (ringInversion_mem hz)
  refine ⟨isPreconnected_of_forall (low (0, ringInversion (1 / 5))) fun y _ => ?_⟩
  obtain ⟨g, x, hx, h1 | h1⟩ := h.exists_eq y
  · obtain ⟨w, hw, hw'⟩ := hlow g _ hz'
    refine ⟨low '' sheet ∪ (g • ·) '' (up '' sheet), subset_univ _, Or.inl ⟨_, hz', rfl⟩,
      Or.inr ⟨_, ⟨x, hx, rfl⟩, h1⟩, hlow'.union _ ⟨w, hw, rfl⟩ ⟨_, ⟨_, hz0 _ hz, rfl⟩, ?_⟩
        (hup.image _ (h.isTwist.contMDiff_smul g).continuous.continuousOn)⟩
    rw [hw', h.up_eq 0 _ hz]
  · obtain ⟨w, hw, hw'⟩ := hlow g x hx
    exact ⟨low '' sheet, subset_univ _, ⟨_, hz', rfl⟩, ⟨w, hw, hw'.trans h1⟩, hlow'⟩

end FurtherProofs.PropertyP
