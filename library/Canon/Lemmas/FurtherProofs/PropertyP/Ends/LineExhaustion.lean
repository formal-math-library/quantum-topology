/-
An exhaustion of the product of the line with a closed manifold, with translations of both ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ProductTerm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ProductCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.QuietHalf

/-!
# The exhaustion of the product of the line with a closed manifold

A smooth function which is `|τ| - 1` where the time `τ` is larger than one in absolute value is an
exhaustion of the product of the line with a closed manifold, and both ends have translations.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_isExhaustion_hasTranslations`
* `FurtherProofs.PropertyP.IsProductPart.isTwist`: the group acts as on the slice.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth function which is `|t| - 1` far out and not positive near zero. -/
theorem exists_contDiff_eq_abs_sub_one : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ t, 1 ≤ |t| → φ t = |t| - 1) ∧ ∀ t, |t| ≤ 1 → φ t ≤ 0 := by
  have h1 : ContDiff ℝ ∞ fun t => Real.smoothTransition ((t + 1) / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  refine ⟨fun t => t * (2 * Real.smoothTransition ((t + 1) / 2) - 1) - 1,
    (contDiff_id.mul ((contDiff_const.mul h1).sub contDiff_const)).sub contDiff_const,
    fun t ht => ?_, fun t ht => ?_⟩
  · show t * (2 * Real.smoothTransition ((t + 1) / 2) - 1) - 1 = |t| - 1
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht ⊢
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · rw [abs_of_nonpos h0] at ht ⊢
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
  · have h2 := Real.smoothTransition.nonneg ((t + 1) / 2)
    have h3 := Real.smoothTransition.le_one ((t + 1) / 2)
    have h4 : |2 * Real.smoothTransition ((t + 1) / 2) - 1| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h5 := (le_abs_self _).trans_eq (abs_mul t (2 * Real.smoothTransition ((t + 1) / 2) - 1))
    have h6 := mul_le_one₀ ht (abs_nonneg _) h4
    show t * (2 * Real.smoothTransition ((t + 1) / 2) - 1) - 1 ≤ 0
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f e univ τ R j)
include h

/-- The time is invariant. -/
theorem time_smul_line (g : G) (x : M) : τ (g • x) = τ x := by
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  rw [← hy, ← h.smul g _ y (mem_univ _), h.height _ (mem_univ _), h.height _ (mem_univ _)]

/-- The group acts on the product as on the slice. -/
theorem isTwist {q : G → ℍ[ℝ]} (ht : IsTwist f q) (hR : ∀ (g : G) y, R (g • y) = R y) :
    IsTwist e q := by
  have h1 : ∀ x, j (j.symm x) = x := fun x => j.right_inv (h.target_eq.superset (mem_univ _))
  have h2 : ∀ (g : G) p, g • j p = j (Prod.map id (g • ·) p) := fun g p =>
    (h.smul g p.1 p.2 (mem_univ _)).symm
  have h3 : ∀ p, ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ j p := fun p => h.contMDiffAt (mem_univ _)
  have h4 : ∀ g : G, ContMDiff I I ∞ fun x : M => g • x := fun g x => by
    have h5 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ j.symm x :=
      h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds (h.target_eq.superset (mem_univ _)))
    refine ((h3 _).comp x (((contMDiff_id.prodMap (ht.contMDiff_smul g)) _).comp x
      h5)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    exact (congrArg (g • ·) (h1 y).symm).trans (h2 g _)
  refine ⟨h4, fun g x hx => ?_, fun g i x => ?_, ht.norm_eq_one, ht.mul⟩
  · rw [← h1 x, h2] at hx
    exact ht.eq_one_of_smul_eq g _ (congrArg Prod.snd (j.injOn (h.mem_source (mem_univ _))
      (h.mem_source (mem_univ _)) hx))
  · obtain ⟨p, rfl⟩ : ∃ p, j p = x := ⟨_, h1 x⟩
    have h5 : mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (Prod.map id (g • ·)) p
        (turnedFrame f R i p) = turnedFrame f R i (Prod.map id (g • ·) p) := by
      simp only [turnedFrame, map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mfderiv_prodMap_cylinderFrame (hasDerivAt_id p.1)
        ((ht.contMDiff_smul g _).mdifferentiableAt (by simp)) (fun i => ht.mfderiv_smul g i p.2)]
      simp [hR]
    rw [← h.mfderiv_turnedFrame (mem_univ _), h2, ← h.mfderiv_turnedFrame (mem_univ _), ← h5]
    have h6 : (fun x : M => g • x) ∘ j = j ∘ Prod.map id (g • ·) := funext (h2 g)
    have h7 := mfderiv_comp p ((h4 g _).mdifferentiableAt (by simp))
      ((h3 p).mdifferentiableAt (by simp))
    have h8 := mfderiv_comp p ((h3 (Prod.map id (g • ·) p)).mdifferentiableAt (by simp))
      (((contMDiff_id.prodMap (ht.contMDiff_smul g)) p).mdifferentiableAt (by simp))
    rw [h6, h8] at h7
    exact (congrArg (fun L => L (turnedFrame f R i p)) h7).symm

/-- **Both ends have translations.** -/
theorem hasTranslations_abs [Nonempty N] : HasTranslations e fun x => |τ x| - 1 := by
  obtain ⟨j₁, h₁, -⟩ := h.exists_mono (isOpen_Ioi (a := (0 : ℝ))) (subset_univ _)
  obtain ⟨j', h', -⟩ := h.exists_neg
  obtain ⟨j₂, h₂, -⟩ := h'.exists_mono (isOpen_Ioi (a := (0 : ℝ))) (subset_univ _)
  have h3 : IsTimeUnion τ (fun x => -τ x) fun x => |τ x| :=
    { left := fun x hx => abs_of_pos hx
      right := fun x hx => abs_of_neg (neg_pos.1 hx)
      disjoint := fun x hx => (neg_neg_of_pos hx).le
      pos_or_pos := fun x hx => by
        rcases lt_trichotomy (τ x) 0 with h0 | h0 | h0
        · exact Or.inr (neg_pos.2 h0)
        · simp [h0] at hx
          linarith
        · exact Or.inl h0 }
  exact h3.hasTranslations h.contMDiff_time.continuous h.contMDiff_time.continuous.neg
    h₁.isProductEnd.hasTranslations h₂.isProductEnd.hasTranslations

/-- **The product has an exhaustion with translations.** -/
theorem exists_isExhaustion_hasTranslations [IsManifold I ∞ M] [CompactSpace N] [Nonempty N]
    (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ σ : M → ℝ, IsExhaustion e σ ∧ HasTranslations e σ ∧
      IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ ∧ ∀ (g : G) x, σ (g • x) = σ x := by
  obtain ⟨φ, hφ, h1, h2⟩ := exists_contDiff_eq_abs_sub_one
  have h3 : ∀ {t}, 0 < φ t → φ t = |t| - 1 := fun {t} ht =>
    h1 t (le_of_not_ge fun h3 => ht.not_ge (h2 t h3))
  have h4 : ∀ {t}, 0 < |t| - 1 → φ t = |t| - 1 := fun {t} ht => h1 t (by linarith)
  have hs : ContMDiff I 𝓘(ℝ) ∞ fun x => φ (τ x) := hφ.contMDiff.comp h.contMDiff_time
  refine ⟨fun x => φ (τ x), isExhaustion_of_abs_frameDeriv_le he hs (fun r => ?_) (r := 0)
    (D := 1) fun x i hx => ?_, fun s hs => ?_, ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩, fun g x => congrArg φ (h.time_smul_line g x)⟩
  · have h5 : IsCompact (j '' (Icc (-(|r| + 1)) (|r| + 1) ×ˢ (univ : Set N))) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (j.continuousOn.mono fun p _ => h.mem_source (mem_univ _))
    refine h5.of_isClosed_subset (isClosed_le hs.continuous continuous_const) fun x hx => ?_
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    refine ⟨(τ x, y), ⟨abs_le.1 (le_of_not_gt fun h6 => ?_), mem_univ _⟩, hy⟩
    have h7 : φ (τ x) ≤ r := hx
    rw [h1 _ (by linarith [abs_nonneg r])] at h7
    linarith [le_abs_self r]
  · obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    have h5 := entry_norm_bound_of_unitary
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 0 i
    have h6 : φ =ᶠ[𝓝 (τ x)] fun t => |t| - 1 := by
      filter_upwards [hφ.continuous.continuousAt.eventually (lt_mem_nhds hx)] with t ht
      exact h3 ht
    rw [← hy, h.frameDeriv_comp_time hφ, abs_mul, h6.deriv_eq, deriv_sub_const, deriv_abs]
    refine mul_le_one₀ ?_ (abs_nonneg _) h5
    cases SignType.sign (τ x) <;> simp
  · obtain ⟨ρ, hρ, h5, h6⟩ := h.hasTranslations_abs s hs
    beta_reduce at h5 h6
    refine ⟨ρ, hρ, fun x hx => ?_, fun x hx => ?_⟩ <;> beta_reduce at hx ⊢
    · have h7 := h3 hx
      obtain ⟨h8, h9⟩ := h5 x (by linarith)
      exact ⟨h8, by rw [h4 (by linarith), h7, h9]⟩
    · have h7 := h3 (hs.trans_lt hx)
      obtain ⟨z, hz, hzx⟩ := h6 x (by linarith)
      exact ⟨z, by rwa [h4 hz], hzx⟩
  · rw [h1 _ (le_abs.2 (Or.inl (by linarith))), abs_of_pos (by linarith)]
  · rw [h1 _ (le_abs.2 (Or.inr (by linarith))), abs_of_neg (by linarith)]
  · linarith
  · have h7 := h3 (one_pos.trans hx)
    rcases lt_abs.1 (show 1 < |τ x| by linarith) with h8 | h8
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

end IsProductPart

end FurtherProofs.PropertyP
