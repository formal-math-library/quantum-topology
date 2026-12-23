/-
The annulus at an end of a surface is open and connected.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Annulus
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.EndComponents

/-!
# The annulus is open and connected

The half-disc of radius `160` about `0` without a disc about `9 i` is open and connected.

## Main results

* `FurtherNotions.CircleCapping.isPreconnected_annulus`
-/

open Set Manifold OpenClosedTFT StatementNotions.OpenModuli

noncomputable section

namespace FurtherNotions.CircleCapping

theorem isOpen_annulus (ρ : ℝ) : IsOpen (annulus ρ) :=
  (isOpen_lt continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
    (isOpen_lt continuous_subtype_val.norm continuous_const)

theorem norm_dilate (x : EuclideanHalfSpace 2) : ‖(dilate x).1‖ = 20 * ‖x.1‖ := by
  rw [coe_dilation, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- The half-turn and the dilation carry circles to circles. -/
theorem norm_dilate_halfTurn (z : EuclideanHalfSpace 2) :
    ‖(dilate (halfTurn z)).1‖ = 160 / ‖z.1‖ := by
  rw [norm_dilate, norm_halfTurn]
  ring

/-- The points of the half-disc far from `0` belong to the annulus. -/
theorem mem_annulus_of_norm {ρ : ℝ} (hρ : ρ < 11) {x : EuclideanHalfSpace 2} (h : 20 ≤ ‖x.1‖)
    (h' : ‖x.1‖ < 160) : x ∈ annulus ρ := by
  refine ⟨?_, h'⟩
  have h1 : ‖!₂[(9 : ℝ), 0]‖ = 9 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have h2 := norm_sub_norm_le x.1 !₂[9, 0]
  linarith

/-- The half-turn and the dilation carry the ends into the annuli. -/
theorem dilate_halfTurn_mem {ρ : ℝ} (hρ : ρ < 11) {z : EuclideanHalfSpace 2} (h : 1 < ‖z.1‖)
    (h' : ‖z.1‖ ≤ 8) : dilate (halfTurn z) ∈ annulus ρ := by
  refine mem_annulus_of_norm hρ ?_ ?_ <;> rw [norm_dilate_halfTurn]
  · exact (le_div_iff₀ (one_pos.trans h)).2 (by linarith)
  · exact div_lt_self (by norm_num) h

/-- **The annulus is connected.** -/
theorem isPreconnected_annulus {ρ : ℝ} (hρ : ρ < 11) : IsPreconnected (annulus ρ) := by
  -- the part far from `0`
  set A : Set (EuclideanHalfSpace 2) := dilate '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < 8} with hA
  have h1 : IsPreconnected A :=
    (isPreconnected_norm_mem 8).image dilate dilate.continuous.continuousOn
  have h2 : ∀ x : EuclideanHalfSpace 2, 20 < ‖x.1‖ → ‖x.1‖ < 160 → x ∈ A := fun x hx hx' => by
    rw [← dilate.apply_symm_apply x, norm_dilate] at hx hx'
    exact ⟨dilate.symm x, ⟨by linarith, by linarith⟩, dilate.apply_symm_apply x⟩
  have h3 : A ⊆ annulus ρ := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_annulus_of_norm hρ ?_ ?_ <;> rw [norm_dilate] <;> linarith [hz.1, hz.2]
  obtain ⟨z₀, hz₀⟩ : {z : EuclideanHalfSpace 2 | 1 < ‖z.1‖ ∧ ‖z.1‖ < 8}.Nonempty :=
    ⟨_, (middlePoint 0).2⟩
  refine isPreconnected_of_forall (dilate z₀) fun x hx => ?_
  by_cases hx' : 20 < ‖x.1‖
  · exact ⟨A, h3, ⟨z₀, hz₀, rfl⟩, h2 x hx' hx.2, h1⟩
  -- the other points are moved away horizontally
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 ≤ x.1 1 * σ := by
    rcases le_total 0 (x.1 1) with h | h
    exacts [⟨1, by norm_num, by linarith⟩, ⟨-1, by norm_num, by linarith⟩]
  let γ : ℝ → EuclideanHalfSpace 2 := fun t => ⟨x.1 + (t * σ) • !₂[0, 1], by simpa using x.2⟩
  have hγ : Continuous γ := by fun_prop
  have hγ0 : γ 0 = x := Subtype.ext (by simp [γ])
  have hn : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 : ∀ t, (γ t).1 0 = x.1 0 := fun t => by simp [γ]
  have h1' : ∀ t, (γ t).1 1 = x.1 1 + t * σ := fun t => by simp [γ]
  have hlt : ∀ t ∈ Icc (0 : ℝ) 30, ‖(γ t).1‖ < 160 := fun t ht => by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    have h4 := hn x.1
    have h5 : ‖x.1‖ ^ 2 ≤ 20 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hx') 2
    have h6 : (t * σ) ^ 2 = t ^ 2 := by rw [mul_pow, sq σ, hσ, mul_one]
    rw [hn, h0, h1']
    nlinarith [sq_nonneg (x.1 1 - t * σ), ht.1, ht.2, sq_nonneg (x.1 0)]
  refine ⟨A ∪ γ '' Icc 0 30, union_subset h3 ?_, .inl ⟨z₀, hz₀, rfl⟩,
    .inr ⟨0, ⟨le_rfl, by norm_num⟩, hγ0⟩, h1.union (γ 30) (h2 _ ?_ (hlt 30 (by norm_num)))
      ⟨30, by norm_num, rfl⟩ (isPreconnected_Icc.image γ hγ.continuousOn)⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨hx.1.trans_le (le_of_sq_le_sq ?_ (norm_nonneg _)), hlt t ht⟩
    rw [hn, hn]
    simp only [PiLp.sub_apply, h0, h1']
    simp
    nlinarith [mul_nonneg ht.1 hσ']
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [hn, h1']
    nlinarith [sq_nonneg ((γ 30).1 0), sq_nonneg (x.1 1)]

end FurtherNotions.CircleCapping
