/-
An isotopy of foams is a chain of local moves.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Families
import Canon.Lemmas.FoamCategories.SpaceFoam.NearFoams

/-!
# An isotopy is a chain of local moves

Near every foam of an isotopy there are foams in general position, and all of them are joined by
local moves. So the foams in general position near the two ends of an isotopy are joined.

## Main results

* `FoamCat.SpaceFoam.IsIsotopy.joined`: the ends of an isotopy are joined by local moves.
-/

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {F : ℝ → SpaceFoam ι}

section Square

variable {r : ℝ} (hr : 0 < r) (hfix : ∀ s k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| →
  (F s).gap k z = (F 0).gap k z)

include hr hfix

/-- The derivatives of the gaps do not change outside the square. -/
theorem IsIsotopy.fderiv_eq (hF : IsIsotopy κ N F) (s : ℝ) (k : ℕ) {z : ℂ}
    (hz : r ≤ |z.re| ∨ r ≤ |z.im|) : fderiv ℝ ((F s).gap k) z = fderiv ℝ ((F 0).gap k) z := by
  have hs := fun s => (hF.isLeftDirected s).smooth k
  have h := fderiv_eq_zero_of_square ((hs s).sub (hs 0)) hr
    (fun w hw => sub_eq_zero.2 (hfix s k w hw)) hz
  rw [fderiv_fun_sub ((hs s).differentiable (by simp) _) ((hs 0).differentiable (by simp) _)] at h
  exact sub_eq_zero.1 h

/-- The foams at nearby times are near each other. -/
theorem IsIsotopy.eventually_isNear [Finite ι] (hF : IsIsotopy κ N F) (s : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s' in 𝓝 s, IsNear η (F s) (F s') := by
  have h1 : ∀ᶠ s' in 𝓝 s, ∀ k ∈ Finset.range N, ∀ z, dist ((F s').gap k z) ((F s).gap k z) < η ∧
      dist (fderiv ℝ ((F s').gap k) z) (fderiv ℝ ((F s).gap k) z) < η :=
    (Finset.range N).eventually_all.2 fun k _ => eventually_forall_close (hF.gap k) s hr
      (fun s' z hz => (hfix s' k z hz).trans (hfix s k z hz).symm) hη
  have h2 : ∀ᶠ s' in 𝓝 s, ∀ i, dist ((F s').dot i) ((F s).dot i) < η := eventually_all.2 fun i =>
    ((hF.dot i).continuous.tendsto s).eventually (ball_mem_nhds _ hη)
  filter_upwards [h1, h2] with s' h1 h2
  refine ⟨fun k z => ?_, h2⟩
  by_cases hk : k < N
  · exact h1 k (Finset.mem_range.2 hk) z
  · have h4 : ∀ s, (F s).gap k = fun _ => 1 := fun s =>
      funext ((hF.isLeftDirected s).outer k (.inr (not_lt.1 hk)))
    rw [h4, h4, dist_self, dist_self]
    exact ⟨hη, hη⟩

/-- Near every foam of the isotopy there is one in general position. -/
theorem IsIsotopy.exists_isGeneric_near [Finite ι] (hF : IsIsotopy κ N F) (hr1 : r ≤ 1)
    (h0 : (F 0).IsGeneric) (s : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ H : SpaceFoam ι, H.IsLeftDirected κ N ∧ H.IsGeneric ∧
      (∀ k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → H.gap k z = (F 0).gap k z) ∧ IsNear η (F s) H := by
  have hs := hF.isLeftDirected s
  obtain ⟨θ, hθ0, hθ, hθ1⟩ := (isOpen_square r).exists_contDiff_support_eq (n := ⊤)
  have hθz : ∀ z : ℂ, θ z = 0 ↔ r ≤ |z.re| ∨ r ≤ |z.im| := fun z => by
    rw [← Function.notMem_support, hθ0, mem_ofPred_eq, not_and_or, not_lt, not_lt]
  have hcpt : HasCompactSupport θ := .intro (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc (-r) r ×ℂ Icc (-r) r)) fun z hz => by
      by_contra h
      have h1 : z ∈ Function.support θ := h
      rw [hθ0] at h1
      exact hz ⟨abs_le.1 h1.1.le, abs_le.1 h1.2.le⟩
  obtain ⟨B, hB⟩ := hθ.continuous.bounded_above_of_compact_support hcpt
  obtain ⟨B', hB'⟩ := (hθ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcpt.fderiv ℝ)
  obtain ⟨ε, hdot, hε, hεη⟩ := (hs.eventually_dot.and (Ioo_mem_nhdsGT hη)).exists
  have hδ : 0 < ε / (|B| + |B'| + 1) := by positivity
  obtain ⟨c, hc, hcδ⟩ := (Measure.dense_of_ae (ae_isGenericAt_shift (N := N) hs.smooth hθ
    hs.outer)).exists_dist_lt 0 hδ
  rw [dist_zero_left, lt_div_iff₀ (by positivity)] at hcδ
  have hgs : ∀ k, ContDiff ℝ ∞ (shift c θ (F s).gap k) := fun k =>
    (hs.smooth k).sub (contDiff_const.mul hθ)
  have hder : ∀ k z, fderiv ℝ (shift c θ (F s).gap k) z =
      fderiv ℝ ((F s).gap k) z - coeff c k • fderiv ℝ θ z := fun k z =>
    (((hs.smooth k).differentiable (by simp) z).hasFDerivAt.sub
      ((hθ.differentiable (by simp) z).hasFDerivAt.const_mul (coeff c k))).fderiv
  have hval : ∀ k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → shift c θ (F s).gap k z = (F 0).gap k z :=
    fun k z hz => by rw [shift, (hθz z).2 hz, mul_zero, sub_zero, hfix s k z hz]
  have hgen : ∀ z, IsGenericAt (shift c θ (F s).gap) z := fun z => by
    by_cases hz : θ z = 0
    · have h1 : fderiv ℝ θ z = 0 := IsLocalMin.fderiv_eq_zero
        (.of_forall fun w => hz.le.trans (hθ1 (mem_range_self w)).1)
      exact ((hF.isLeftDirected 0).isGenericAt h0 z).congr (fun k => hval k z ((hθz z).1 hz))
        fun k => by rw [hder, h1, smul_zero, sub_zero, hF.fderiv_eq hr hfix s k ((hθz z).1 hz)]
    · exact hc z hz
  have hclose : IsClose ε (F s).gap (shift c θ (F s).gap) := fun k z => by
    have h1 := abs_coeff_le c k
    have h2 : ‖coeff c k‖ * (|B| + |B'|) < ε := by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg B, abs_nonneg B', norm_nonneg c]
    constructor
    · rw [dist_eq_norm, shift, sub_sub_cancel_left, norm_neg, norm_mul]
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_lt h2
      linarith [hB z, le_abs_self B, abs_nonneg B']
    · rw [dist_eq_norm, hder, sub_sub_cancel_left, norm_neg, norm_smul]
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_lt h2
      linarith [hB' z, le_abs_self B', abs_nonneg B]
  have hdense : Dense {z | ∀ k, shift c θ (F s).gap k z ≠ 0} :=
    (dense_iInter_of_isOpen (fun k => isOpen_ne_fun (hgs k).continuous continuous_const) fun k =>
      dense_ne_zero fun z => (hgen z).seam k).mono fun z hz k => mem_iInter.1 hz k
  obtain ⟨f, hf, hfD⟩ := exists_injective_near hdense finite_empty (F s).dot hε
  have hnear : IsNear ε (F s) ⟨shift c θ (F s).gap, f⟩ := ⟨hclose, fun i => (hfD i).2.2⟩
  have hout : ∀ k, k = 0 ∨ N ≤ k → ∀ z, shift c θ (F s).gap k z = 1 := fun k hk z => by
    rw [shift, coeff, dif_neg (by omega), zero_mul, sub_zero, hs.outer k hk]
  exact ⟨⟨shift c θ (F s).gap, f⟩, (hF.isLeftDirected 0).of_isGenericAt hgs hout hr hr1 hval hgen
    (hdot _ hout hnear), ⟨fun k l z => (hgen z).vertex k l, fun k l m z => (hgen z).corner k l m,
      fun i k => (hfD i).1 k, hf⟩, hval, hclose.mono hεη.le, fun i => (hfD i).2.2.trans hεη⟩

/-- **The ends of an isotopy are joined** by local moves, if they are in general position. -/
theorem IsIsotopy.joined [Finite ι] (hF : IsIsotopy κ N F) (hr1 : r < 1) (h0 : (F 0).IsGeneric)
    (h1 : (F 1).IsGeneric) : Joined κ N (F 0) (F 1) := by
  let P : ℝ → ℝ → Prop := fun s s' => ∃ η > 0, ∀ H H' : SpaceFoam ι, H.IsLeftDirected κ N →
    H.IsGeneric → (∀ k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → H.gap k z = (F 0).gap k z) →
    IsNear η (F s) H → H'.IsLeftDirected κ N → H'.IsGeneric →
    (∀ k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → H'.gap k z = (F 0).gap k z) → IsNear η (F s') H' →
      Joined κ N H H'
  have hP : P 0 1 := by
    refine isPreconnected_univ.induction₂ P (fun s _ => ?_) (fun s s' s'' _ _ _ h h' => ?_)
      (fun s s' _ _ ⟨η, hη, h⟩ => ⟨η, hη, fun H H' a1 a2 a3 a4 b1 b2 b3 b4 =>
        (h H' H b1 b2 b3 b4 a1 a2 a3 a4).symm⟩) (mem_univ 0) (mem_univ 1)
    · obtain ⟨η, hη, h⟩ := (hF.isLeftDirected s).exists_joined hr hr1
      rw [nhdsWithin_univ]
      filter_upwards [hF.eventually_isNear hr hfix s (half_pos hη)] with s' hs'
      refine ⟨η / 2, half_pos hη, fun H H' a1 a2 a3 a4 b1 b2 b3 b4 => h H H' a1 a2
        (fun k z hz => (a3 k z hz).trans (hfix s k z hz).symm) (a4.mono (half_le_self hη.le)) b1 b2
          (fun k z hz => (b3 k z hz).trans (hfix s k z hz).symm) ?_⟩
      have h2 := hs'.trans b4
      rwa [add_halves] at h2
    · obtain ⟨η, hη, h⟩ := h
      obtain ⟨η', hη', h'⟩ := h'
      obtain ⟨K, c1, c2, c3, c4⟩ := hF.exists_isGeneric_near hr hfix hr1.le h0 s' (lt_min hη hη')
      exact ⟨min η η', lt_min hη hη', fun H H' a1 a2 a3 a4 b1 b2 b3 b4 =>
        (h H K a1 a2 a3 (a4.mono (min_le_left _ _)) c1 c2 c3
          (c4.mono (min_le_left _ _))).trans _ _ _ (h' K H' c1 c2 c3 (c4.mono (min_le_right _ _)) b1
            b2 b3 (b4.mono (min_le_right _ _)))⟩
  obtain ⟨η, hη, h⟩ := hP
  have hself : ∀ s, IsNear η (F s) (F s) := fun s => ⟨fun k z => by simpa, fun i => by simpa⟩
  exact h _ _ (hF.isLeftDirected 0) h0 (fun _ _ _ => rfl) (hself 0) (hF.isLeftDirected 1) h1
    (hfix 1) (hself 1)

end Square

end FoamCat.SpaceFoam
